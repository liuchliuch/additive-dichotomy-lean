import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

/-! # Projective centralizer rigidity from the actual extraspecial operator basis -/

namespace AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis

noncomputable section
open Matrix FormConventionBridge Module

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (s : System P ι)

theorem coordinate_representative (p q : P) :
    (operatorBasis s).coord p (s.representative q : Mat ι) = if q = p then 1 else 0 := by
  rw [← operatorBasis_apply s q]
  exact (operatorBasis s).repr_self_apply q p

theorem coordinate_conjugation (g p : P) (A : Mat ι) :
    (operatorBasis s).coord p (conjugateLinear (s.representative g) A) =
      (s.pairing p g : ℂ) * (operatorBasis s).coord p A := by
  have hlin : ((operatorBasis s).coord p).comp (conjugateLinear (s.representative g)) =
      (s.pairing p g : ℂ) • (operatorBasis s).coord p := by
    apply (operatorBasis s).ext
    intro q
    simp only [LinearMap.comp_apply, operatorBasis_apply, conjugate_representative,
      map_smul, coordinate_representative, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst q
      rfl
    · simp
  exact congrArg (fun f : Mat ι →ₗ[ℂ] ℂ => f A) hlin

/-- A common eigenvector of the actual representative conjugations lies on
one representative ray.  Nondegeneracy separates all other basis coordinates. -/
theorem common_eigenvector_eq_representative (A : Mat ι) (hA : A ≠ 0)
    (heigen : ∀ g : P, ∃ c : ℂ,
      conjugateLinear (s.representative g) A = c • A) :
    ∃ p : P, ∃ c : ℂ, c ≠ 0 ∧ A = c • (s.representative p : Mat ι) := by
  classical
  have hex : ∃ p : P, (operatorBasis s).coord p A ≠ 0 := by
    by_contra! h
    apply hA
    apply (operatorBasis s).repr.injective
    ext p
    exact (h p).trans (by simp)
  obtain ⟨p, hp⟩ := hex
  have hzero : ∀ q : P, q ≠ p → (operatorBasis s).coord q A = 0 := by
    intro q hqp
    by_contra hq
    obtain ⟨g, hg⟩ := pairing_separates s hqp
    obtain ⟨c, hc⟩ := heigen g
    have he (r : P) : (s.pairing r g : ℂ) * (operatorBasis s).coord r A =
        c * (operatorBasis s).coord r A := by
      have h := congrArg ((operatorBasis s).coord r) hc
      simpa only [coordinate_conjugation, map_smul, smul_eq_mul] using h
    have hp' := (mul_right_cancel₀ hp) (he p)
    have hq' := (mul_right_cancel₀ hq) (he q)
    exact hg (Units.ext (hq'.trans hp'.symm))
  refine ⟨p, (operatorBasis s).coord p A, hp, ?_⟩
  calc
    A = ∑ q, (operatorBasis s).coord q A • (s.representative q : Mat ι) := by
      simpa only [Basis.coord_apply, operatorBasis_apply] using ((operatorBasis s).sum_repr A).symm
    _ = _ := by
      apply Finset.sum_eq_single p
      · intro q _ hqp
        rw [hzero q hqp, zero_smul]
      · simp

/-- The full scalar subgroup of actual invertible matrices. -/
def scalarSubgroup : Subgroup (MatUnit ι) := (scalarHom (ι := ι)).range

instance scalarSubgroup_normal : (scalarSubgroup (ι := ι)).Normal where
  conj_mem := by
    rintro U ⟨c, rfl⟩ W
    refine ⟨c, ?_⟩
    change scalarHom c = W * scalarHom c * W⁻¹
    change scalarMatrixUnit c = W * scalarMatrixUnit c * W⁻¹
    rw [← scalarMatrixUnit_commute c W]
    simp [mul_assoc]

abbrev ProjectiveMatrixGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  MatUnit ι ⧸ scalarSubgroup (ι := ι)

def project : MatUnit ι →* ProjectiveMatrixGroup ι :=
  QuotientGroup.mk' (scalarSubgroup (ι := ι))

@[simp] theorem project_scalar (c : ℂˣ) : project (scalarHom (ι := ι) c) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨c, rfl⟩

theorem project_eq_iff (U V : MatUnit ι) :
    project U = project V ↔ ∃ c : ℂˣ, U = scalarHom c * V := by
  change (QuotientGroup.mk U : ProjectiveMatrixGroup ι) = QuotientGroup.mk V ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc]
    simp
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    simp

/-- Projective commutation implies an actual scalar representative, with no
surjectivity assumption about the character dual. -/
theorem projective_centralizer_representative (U : MatUnit ι)
    (hcomm : ∀ g : P, project (s.representative g) * project U =
      project U * project (s.representative g)) :
    ∃ p : P, project U = project (s.representative p) := by
  have heigen : ∀ g : P, ∃ c : ℂ,
      conjugateLinear (s.representative g) (U : Mat ι) = c • (U : Mat ι) := by
    intro g
    have he : project (s.representative g * U * (s.representative g)⁻¹) = project U := by
      rw [map_mul, map_mul, map_inv, hcomm g]
      simp [mul_assoc]
    obtain ⟨c, hc⟩ := (project_eq_iff _ _).mp he
    refine ⟨c, ?_⟩
    have hv := congrArg (fun W : MatUnit ι => (W : Mat ι)) hc
    simpa only [conjugateLinear_apply, Units.val_mul, scalarHom_val,
      smul_mul_assoc, one_mul] using hv
  obtain ⟨p, c, hc, hU⟩ := common_eigenvector_eq_representative s
    (U : Mat ι) (Units.ne_zero U) heigen
  refine ⟨p, (project_eq_iff _ _).mpr ⟨Units.mk0 c hc, ?_⟩⟩
  apply Units.ext
  simpa only [Units.val_mul, scalarHom_val, Units.val_mk0,
    smul_mul_assoc, one_mul] using hU

/-- The actual projective subgroup generated by the given representatives. -/
def projectivePauli : Subgroup (ProjectiveMatrixGroup ι) :=
  Subgroup.closure (Set.range (fun p : P => project (s.representative p)))

theorem projective_representatives_commute (g p : P) :
    project (s.representative g) * project (s.representative p) =
      project (s.representative p) * project (s.representative g) := by
  have h := congrArg project (s.conjugation g p)
  simp only [map_mul, map_inv, project_scalar, one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- Equality in the actual ambient scalar quotient.  This proves the stronger
PGL statement, and hence applies to projective unitary centralizers as well. -/
theorem projectivePauli_centralizer :
    Subgroup.centralizer (projectivePauli s : Set (ProjectiveMatrixGroup ι)) =
      projectivePauli s := by
  rw [projectivePauli, Subgroup.centralizer_closure]
  apply le_antisymm
  · intro x hx
    obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := ι)) x
    obtain ⟨p, hp⟩ := projective_centralizer_representative s U
      (fun g => hx _ ⟨g, rfl⟩)
    change project U ∈ _
    rw [hp]
    exact Subgroup.subset_closure ⟨p, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p, rfl⟩ _ ⟨g, rfl⟩
    exact projective_representatives_commute s g p

/-- Its entire projective subgroup already consists of the representative classes. -/
theorem projectivePauli_eq_range :
    (projectivePauli s : Set (ProjectiveMatrixGroup ι)) =
      Set.range (fun p : P => project (s.representative p)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hc : x ∈ Subgroup.centralizer (projectivePauli s : Set _) := by
      rwa [projectivePauli_centralizer]
    obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup (ι := ι)) x
    obtain ⟨p, hp⟩ := projective_centralizer_representative s U
      (fun g => hc _ (Subgroup.subset_closure ⟨g, rfl⟩))
    exact ⟨p, hp.symm⟩
  · rintro _ ⟨p, rfl⟩
    exact Subgroup.subset_closure ⟨p, rfl⟩

/-- The literal conjugation map from the actual normalizer has precisely the
Pauli subgroup as its kernel. -/
theorem normalizer_action_kernel :
    (projectivePauli s).normalizerMonoidHom.ker =
      (projectivePauli s).subgroupOf (Subgroup.normalizer (projectivePauli s : Set _)) := by
  rw [Subgroup.normalizerMonoidHom_ker, projectivePauli_centralizer]

/-- The induced conjugation action of N(P)/P is faithful.  Its quotient is
written using the proved-equal kernel so that normality is canonical. -/
theorem normalizer_quotient_action_faithful :
    Function.Injective (QuotientGroup.kerLift (projectivePauli s).normalizerMonoidHom) :=
  QuotientGroup.kerLift_injective _

/-- In exponent two, the nontrivial commutator scalar is literally minus one. -/
theorem binary_conjugate_negative (h2 : ∀ p : P, p * p = 1) {p : P} (hp : p ≠ 1) :
    ∃ g : P, conjugateLinear (s.representative g) (s.representative p : Mat ι) =
      -(s.representative p : Mat ι) := by
  obtain ⟨g, hg⟩ := pairing_separates s hp
  have hc : (s.pairing p g : ℂ) ≠ 1 := by
    intro h
    apply hg
    apply Units.ext
    simpa using h
  have hs : (s.pairing p g : ℂ) * (s.pairing p g : ℂ) = 1 := by
    have h := congrArg (fun x : P => (s.pairing x g : ℂ)) (h2 p)
    simpa only [map_mul, MonoidHom.mul_apply, map_one, MonoidHom.one_apply,
      Units.val_mul, Units.val_one] using h
  have hn : (s.pairing p g : ℂ) = -1 := (mul_self_eq_one_iff.mp hs).resolve_left hc
  exact ⟨g, by rw [conjugate_representative, hn, neg_one_smul]⟩

/-- The labels are distinct in the actual projective quotient. -/
theorem projective_representatives_injective :
    Function.Injective (fun p : P => project (s.representative p)) := by
  intro p q h
  by_contra hpq
  obtain ⟨c, hc⟩ := (project_eq_iff _ _).mp h
  have hv := congrArg (fun U : MatUnit ι => (U : Mat ι)) hc
  have he := congrArg ((operatorBasis s).coord p) hv
  simp only [Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul, map_smul,
    coordinate_representative, ite_true, if_neg (Ne.symm hpq), smul_zero] at he
  exact one_ne_zero he

/-- The actual image of U(d) in the ambient full scalar quotient. -/
def projectiveUnitaryGroup : Subgroup (ProjectiveMatrixGroup ι) :=
  ((project (ι := ι)).comp Unitary.toUnits).range

theorem projectivePauli_le_unitary : projectivePauli s ≤ projectiveUnitaryGroup (ι := ι) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨p, rfl⟩
  let U : Matrix.unitaryGroup ι ℂ := ⟨(s.representative p : Mat ι), s.unitary p⟩
  refine ⟨U, ?_⟩
  apply congrArg project
  apply Units.ext
  rfl

/-- The requested centralizer equality inside the actual projective unitary group. -/
theorem projectiveUnitary_centralizer :
    Subgroup.centralizer
      ((projectivePauli s).subgroupOf (projectiveUnitaryGroup (ι := ι)) :
        Set (projectiveUnitaryGroup (ι := ι))) =
      (projectivePauli s).subgroupOf (projectiveUnitaryGroup (ι := ι)) := by
  ext x
  constructor
  · intro hx
    change x.val ∈ projectivePauli s
    rw [← projectivePauli_centralizer]
    intro y hy
    have hyU := projectivePauli_le_unitary s hy
    have h := hx ⟨y, hyU⟩ hy
    exact congrArg Subtype.val h
  · intro hx y hy
    apply Subtype.ext
    have hx' : x.val ∈ Subgroup.centralizer (projectivePauli s : Set _) := by
      rwa [projectivePauli_centralizer]
    exact hx' y.val hy

/-- Conjugation by any actual overgroup in the normalizer has the same kernel. -/
theorem subgroup_conjugation_kernel (L : Subgroup (ProjectiveMatrixGroup ι))
    (hL : L ≤ Subgroup.normalizer (projectivePauli s : Set _)) :
    ((projectivePauli s).normalizerMonoidHom.comp (Subgroup.inclusion hL)).ker =
      (projectivePauli s).subgroupOf L := by
  ext x
  change Subgroup.inclusion hL x ∈ (projectivePauli s).normalizerMonoidHom.ker ↔ _
  rw [normalizer_action_kernel]
  rfl

/-- This is the faithful quotient action for any such actual overgroup L. -/
theorem subgroup_quotient_action_faithful (L : Subgroup (ProjectiveMatrixGroup ι))
    (hL : L ≤ Subgroup.normalizer (projectivePauli s : Set _)) :
    Function.Injective (QuotientGroup.kerLift
      ((projectivePauli s).normalizerMonoidHom.comp (Subgroup.inclusion hL))) :=
  QuotientGroup.kerLift_injective _

end
end AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
