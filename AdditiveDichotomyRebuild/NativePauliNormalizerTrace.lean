import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameProjective

/-! The trace of a Pauli normalizer is determined by its fixed rays. This
uses the actual operator basis of the nondegenerate projective Pauli system.
The phases on fixed rays form a character, derived from multiplication of
the actual projective representatives. -/
namespace AdditiveDichotomyRebuild.NativePauliNormalizerTrace

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {P ι : Type*} [CommGroup P] [Fintype ι] [DecidableEq ι]

private theorem conjugateLinear_mul (U : MatUnit ι) (A B : Mat ι) :
    conjugateLinear U (A*B) = conjugateLinear U A * conjugateLinear U B := by
  change (U : Mat ι) * (A*B) * ↑U⁻¹ =
    ((U : Mat ι) * A * ↑U⁻¹) * ((U : Mat ι) * B * ↑U⁻¹)
  symm
  calc
    _ = (U : Mat ι) * A * ((↑U⁻¹ : Mat ι) * ↑U) * B * ↑U⁻¹ := by noncomm_ring
    _ = _ := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]; simp only [mul_one,mul_assoc]

private theorem stdBasis_repr_apply (A : Mat ι) (i j : ι) :
    (Matrix.stdBasis ℂ ι ι).repr A (i,j) = A i j := by
  let b := Matrix.stdBasis ℂ ι ι
  have h := congrArg (fun B : Mat ι => B i j) (b.sum_repr A)
  change (∑ k : ι × ι, b.repr A k • b k) i j = A i j at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  calc
    _ = b.repr A (i,j) * b (i,j) i j := by simp [b,Matrix.stdBasis_eq_single]
    _ = ∑ k : ι × ι, b.repr A k * b k i j := by
      symm
      refine Finset.sum_eq_single (i,j) ?_ (by simp)
      intro k _ hki
      rcases k with ⟨a,b'⟩
      have hzero : (Matrix.single a b' (1 : ℂ) : Mat ι) i j = 0 := by
        simp only [Matrix.single_apply]
        split_ifs with e
        · exact (hki (Prod.ext e.1 e.2)).elim
        · rfl
      change _ * Matrix.stdBasis ℂ ι ι (a,b') i j = 0
      rw [Matrix.stdBasis_eq_single,hzero,mul_zero]
    _ = _ := h

private theorem conjugateLinear_trace (U : MatUnit ι) :
    LinearMap.trace ℂ (Mat ι) (conjugateLinear U) =
      Matrix.trace (U : Mat ι) * Matrix.trace (↑U⁻¹ : Mat ι) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι ι)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [stdBasis_repr_apply,Matrix.stdBasis_eq_single]
  change (((U : Mat ι) * Matrix.single i j (1 : ℂ) * (↑U⁻¹ : Mat ι)) : Mat ι) i j = _
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem trace_adjoint_action (U : MatUnit ι)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι)) :
    LinearMap.trace ℂ (Mat ι) (conjugateLinear U) = ((‖Matrix.trace (U : Mat ι)‖^2 : ℝ) : ℂ) := by
  have hInv : (↑U⁻¹ : Mat ι) = (U : Mat ι)ᴴ := by
    calc
      _ = (↑U⁻¹ : Mat ι) * 1 := (mul_one _).symm
      _ = (↑U⁻¹ : Mat ι) * ((U : Mat ι) * (U : Mat ι)ᴴ) := by rw [hU.2]
      _ = _ := by rw [← mul_assoc]; simp
  rw [conjugateLinear_trace,hInv,Matrix.trace_conjTranspose,mul_comm]
  simpa only [Complex.ofReal_pow,Complex.star_def] using Complex.conj_mul' (Matrix.trace (U : Mat ι))

/-- Actual labels fixed by the induced automorphism of the projective
Pauli group. -/
def fixedLabels (σ : P ≃* P) : Subgroup P where
  carrier := {p | σ p = p}
  one_mem' := map_one σ
  mul_mem' {p q} hp hq := by
    change σ p = p at hp
    change σ q = q at hq
    change σ (p*q) = p*q
    rw [map_mul,hp,hq]
  inv_mem' {p} hp := by
    change σ p = p at hp
    change σ p⁻¹ = p⁻¹
    rw [map_inv,hp]

@[simp] theorem mem_fixedLabels {σ : P ≃* P} {p : P} :
    p ∈ fixedLabels σ ↔ σ p = p := Iff.rfl

instance fixedLabelsFintype [Fintype P] (σ : P ≃* P) : Fintype (fixedLabels σ) :=
  Fintype.ofFinite _

variable [Fintype P] [DecidableEq P] [Nonempty ι]
variable (s : System P ι) (U : MatUnit ι) (σ : P ≃* P)

/-- The premise is the equation of the actual projective action. All
representative scalars and all of their relations are proved below. -/
def RealizesAction : Prop :=
  ∀ p : P, project (U * s.representative p * U⁻¹) = project (s.representative (σ p))

variable (hσ : RealizesAction s U σ)

private def phase (p : P) : ℂˣ := Classical.choose ((project_eq_iff _ _).mp (hσ p))

private theorem conjugate_phase (p : P) :
    conjugateLinear U (s.representative p : Mat ι) =
      (phase s U σ hσ p : ℂ) • (s.representative (σ p) : Mat ι) := by
  have h := Classical.choose_spec ((project_eq_iff _ _).mp (hσ p))
  have hv := congrArg (fun V : MatUnit ι => (V : Mat ι)) h
  simpa only [phase,conjugateLinear_apply,Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul] using hv

private theorem representative_mul (p q : P) : ∃ a : ℂˣ,
    (s.representative p : Mat ι) * (s.representative q : Mat ι) =
      (a : ℂ) • (s.representative (p*q) : Mat ι) := by
  have h : project (s.representative p * s.representative q) =
      project (s.representative (p*q)) := by
    rw [map_mul,project_representative_mul]
  obtain ⟨a,ha⟩ := (project_eq_iff _ _).mp h
  refine ⟨a,?_⟩
  simpa only [Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul] using
    congrArg (fun V : MatUnit ι => (V : Mat ι)) ha

private theorem phase_mul (p q : fixedLabels σ) :
    (phase s U σ hσ (p*q).val : ℂ) =
      (phase s U σ hσ p.val : ℂ) * (phase s U σ hσ q.val : ℂ) := by
  obtain ⟨a,ha⟩ := representative_mul s p.val q.val
  let R (r : P) : Mat ι := s.representative r
  let c (r : P) : ℂ := phase s U σ hσ r
  have conjFixed (r : fixedLabels σ) : conjugateLinear U (R r.val) = c r.val • R r.val := by
    have hr := r.property
    change σ r.val = r.val at hr
    simpa only [hr] using conjugate_phase s U σ hσ r.val
  change R p.val * R q.val = (a : ℂ) • R (p*q).val at ha
  have he : ((a : ℂ)*c (p*q).val) • R (p*q).val =
      ((c p.val*c q.val)*(a : ℂ)) • R (p*q).val := by
    calc
      _ = conjugateLinear U (R p.val * R q.val) := by rw [ha,map_smul,conjFixed (p*q),smul_smul]
      _ = _ := by rw [conjugateLinear_mul,conjFixed p,conjFixed q,smul_mul_assoc,mul_smul_comm,
        smul_smul,ha,smul_smul]
  have h := smul_left_injective ℂ (Units.ne_zero (s.representative (p*q).val)) he
  change c (p*q).val = c p.val*c q.val
  exact mul_left_cancel₀ (Units.ne_zero a) (h.trans (mul_comm _ _))

private def fixedCharacter : fixedLabels σ →* ℂ where
  toFun p := phase s U σ hσ p.val
  map_one' := by
    have h := phase_mul s U σ hσ 1 1
    rw [one_mul] at h
    exact mul_right_cancel₀ (Units.ne_zero (phase s U σ hσ (1 : fixedLabels σ).val))
      (by simpa only [one_mul] using h.symm)
  map_mul' := phase_mul s U σ hσ

private theorem trace_eq_fixedCharacter_sum :
    LinearMap.trace ℂ (Mat ι) (conjugateLinear U) =
      ∑ p : fixedLabels σ, fixedCharacter s U σ hσ p := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (operatorBasis s)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  change (∑ p : P, (operatorBasis s).repr
    (conjugateLinear U ((operatorBasis s) p)) p) = _
  rw [show (∑ p : fixedLabels σ, fixedCharacter s U σ hσ p) =
      ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ fixedLabels σ), (phase s U σ hσ p : ℂ) by
      rw [show (Finset.univ : Finset (fixedLabels σ)) =
          (Finset.univ : Finset P).subtype (fun p => p ∈ fixedLabels σ) by
        ext p
        simp]
      exact Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset P)) (p := fun p => p ∈ fixedLabels σ)
        (fun p => (phase s U σ hσ p : ℂ))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  change (operatorBasis s).coord p (conjugateLinear U ((operatorBasis s) p)) = _
  rw [operatorBasis_apply,conjugate_phase s U σ hσ p,map_smul,coordinate_representative]
  by_cases hp : σ p = p <;> simp [hp]

private theorem sum_character_zero_or_card {K : Type*} [Group K] [Fintype K]
    (χ : K →* ℂ) : ∑ k, χ k = 0 ∨ ∑ k, χ k = (Fintype.card K : ℂ) := by
  classical
  by_cases h : ∀ k, χ k = 1
  · right
    simp [h]
  · left
    push Not at h
    obtain ⟨g,hg⟩ := h
    have he : χ g * ∑ k, χ k = ∑ k, χ k := by
      rw [Finset.mul_sum]
      have he := Equiv.sum_comp (Equiv.mulLeft g) (fun k => χ k)
      change (∑ k, χ (g*k)) = _ at he
      simpa only [← map_mul] using he
    exact (mul_eq_zero.mp (show (χ g-1)*(∑ k, χ k) = 0 by linear_combination he)).resolve_left
      (sub_ne_zero.mpr hg)

/-- The literal squared Hilbert trace is zero or the number of labels
fixed by the actual projective action. A caller only supplies that action
on the known Pauli group, not the phase character or its trace. -/
theorem norm_trace_sq_zero_or_fixedLabels
    (hact : RealizesAction s U σ)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι)) :
    ‖Matrix.trace (U : Mat ι)‖^2 = 0 ∨
      ‖Matrix.trace (U : Mat ι)‖^2 = (Nat.card (fixedLabels σ) : ℝ) := by
  rw [← Complex.ofReal_inj,← Complex.ofReal_inj]
  simp only [Complex.ofReal_zero,Complex.ofReal_natCast]
  rw [← trace_adjoint_action U hU,trace_eq_fixedCharacter_sum s U σ hact]
  simpa only [Nat.card_eq_fintype_card] using sum_character_zero_or_card (fixedCharacter s U σ hact)

omit [Nonempty ι] in
/-- Conjugation by a product is the composition of the two conjugations. -/
theorem conjugateLinear_comp_apply (A B : MatUnit ι) (X : Mat ι) :
    conjugateLinear A (conjugateLinear B X) = conjugateLinear (A*B) X := by
  change (A : Mat ι) * ((B : Mat ι) * X * ↑B⁻¹) * ↑A⁻¹ =
    (↑(A*B) : Mat ι) * X * ↑((A*B)⁻¹)
  rw [mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]

/-- A commuting fixed-point-free label automorphism forces every fixed
ray of the first lift to have phase one. In a finite abelian label group,
the map `p ↦ τ(p) p⁻¹` is a bijection on the first fixed-label group, so an
invariant character of that group is trivial. -/
theorem norm_trace_sq_fixedLabels_of_commuting_fixedFree
    (hact : RealizesAction s U σ)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (V : MatUnit ι) (τ : P ≃* P) (hτ : RealizesAction s V τ)
    (hcomm : Commute U V) (hlabel : Function.Commute σ τ)
    (hfree : ∀ p : P, τ p = p → p = 1) :
    ‖Matrix.trace (U : Mat ι)‖^2 = (Nat.card (fixedLabels σ) : ℝ) := by
  let τ₀ (p : fixedLabels σ) : fixedLabels σ :=
    ⟨τ p.val, (hlabel p.val).trans (congrArg τ p.property)⟩
  let χ := fixedCharacter s U σ hact
  have hfixed (p : fixedLabels σ) :
      conjugateLinear U (s.representative p.val : Mat ι) =
        χ p • (s.representative p.val : Mat ι) := by
    have hp : σ p.val = p.val := p.property
    change _ = (phase s U σ hact p.val : ℂ) • _
    simpa only [hp] using conjugate_phase s U σ hact p.val
  have hinvariant (p : fixedLabels σ) : χ (τ₀ p) = χ p := by
    let X : Mat ι := s.representative p.val
    let Y : Mat ι := s.representative (τ₀ p).val
    let c := phase s V τ hτ p.val
    have hp : conjugateLinear V X = (c : ℂ) • Y :=
      conjugate_phase s V τ hτ p.val
    have hh : conjugateLinear U (conjugateLinear V X) =
        conjugateLinear V (conjugateLinear U X) := by
      rw [conjugateLinear_comp_apply U V, conjugateLinear_comp_apply V U, hcomm.eq]
    have hp' : conjugateLinear U X = χ p • X := hfixed p
    have hY : conjugateLinear U Y = χ (τ₀ p) • Y := hfixed (τ₀ p)
    rw [hp, hp', map_smul, map_smul, hY, hp, smul_smul, smul_smul] at hh
    have he := smul_left_injective ℂ (Units.ne_zero (s.representative (τ₀ p).val)) hh
    exact mul_left_cancel₀ (Units.ne_zero c) (he.trans (mul_comm _ _))
  let d : fixedLabels σ →* fixedLabels σ := {
    toFun := fun p => τ₀ p * p⁻¹
    map_one' := by
      apply Subtype.ext (p := fun t => σ t = t)
      change τ 1 * 1⁻¹ = 1
      rw [map_one, inv_one, mul_one]
    map_mul' := fun p q => by
      apply Subtype.ext (p := fun t => σ t = t)
      change τ (p.val*q.val)*(p.val*q.val)⁻¹ =
        (τ p.val*p.val⁻¹)*(τ q.val*q.val⁻¹)
      rw [map_mul, mul_inv_rev]
      ac_rfl }
  have hinj : Function.Injective d := by
    apply (injective_iff_map_eq_one d).mpr
    intro p hp
    apply Subtype.ext
    have he : τ p.val * p.val⁻¹ = 1 := congrArg Subtype.val hp
    exact hfree _ (mul_inv_eq_one.mp he)
  have hχ (p : fixedLabels σ) : χ p = 1 := by
    obtain ⟨q, rfl⟩ := Finite.surjective_of_injective hinj p
    change χ (τ₀ q*q⁻¹) = 1
    rw [map_mul, hinvariant, ← map_mul, mul_inv_cancel, map_one]
  rw [← Complex.ofReal_inj, ← trace_adjoint_action U hU,
    trace_eq_fixedCharacter_sum s U σ hact]
  change (∑ p, χ p) = _
  simp [hχ, Nat.card_eq_fintype_card]

end
end AdditiveDichotomyRebuild.NativePauliNormalizerTrace
