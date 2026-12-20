import AdditiveDichotomyRebuild.NativePauliNormalizerTrace
import AdditiveDichotomyRebuild.FiniteMomentCommutant

/-! The fourth moment of the original unitary representation controls
its orbits on the actual Pauli labels. The orbit projections are literal
endomorphisms of the matrix basis constructed from Pauli representatives. -/
namespace AdditiveDichotomyRebuild.NativePauliMomentOrbits

open NativeExtraspecialOperatorBasis NativePauliNormalizerTrace
open FiniteMomentCommutant Module
open scoped BigOperators Matrix Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem conjugateLinear_mul_conjugateLinear (U V : MatUnit ι) :
    conjugateLinear (U * V) = (conjugateLinear U).comp (conjugateLinear V) := by
  apply LinearMap.ext
  intro A
  change ((U * V : MatUnit ι) : Mat ι) * A * (↑((U * V)⁻¹) : Mat ι) =
    (U : Mat ι) * ((V : Mat ι) * A * (↑V⁻¹ : Mat ι)) * (↑U⁻¹ : Mat ι)
  simp only [Units.val_mul, mul_inv_rev, mul_assoc]

/-- Conjugation of the entire original matrix space. -/
def conjugationRepresentation (ρ : G →* MatUnit ι) : Representation ℂ G (Mat ι) where
  toFun g := conjugateLinear (ρ g)
  map_one' := by
    rw [map_one]
    apply LinearMap.ext
    intro A
    change (1 : Mat ι) * A * 1 = A
    simp
  map_mul' g h := by rw [map_mul, conjugateLinear_mul_conjugateLinear]; rfl

theorem moment_eq_conjugation_commutant_finrank (ρ : G →* MatUnit ι)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (ρ g : Mat ι)) :
    FiniteMoment.fourthMoment (matrixValue ρ) =
      (Module.finrank ℂ (commutant (conjugationRepresentation ρ)) : ℝ) := by
  have hchar (g : G) : (conjugationRepresentation ρ).character g =
      ((‖Matrix.trace (ρ g : Mat ι)‖^2 : ℝ) : ℂ) :=
    trace_adjoint_action (ρ g) (hU g)
  have hweight (g : G) : (conjugation (conjugationRepresentation ρ)).character g =
      ((‖Matrix.trace (ρ g : Mat ι)‖^4 : ℝ) : ℂ) := by
    rw [conjugation, Representation.char_linHom,hchar,hchar]
    have hnorm : ‖Matrix.trace (ρ g⁻¹ : Mat ι)‖ = ‖Matrix.trace (ρ g : Mat ι)‖ := by
      change ‖Matrix.trace (matrixValue ρ g⁻¹)‖ = ‖Matrix.trace (matrixValue ρ g)‖
      rw [matrixValue_inv_eq_conjTranspose ρ (fun a => (hU a).1), Matrix.trace_conjTranspose, norm_star]
    rw [hnorm, ← Complex.ofReal_mul]
    congr 1
    ring
  have hmean := mean_character_eq_finrank (conjugation (conjugationRepresentation ρ))
  simp only [hweight] at hmean
  have he : (FiniteMoment.fourthMoment (matrixValue ρ) : ℂ) =
      (Module.finrank ℂ (commutant (conjugationRepresentation ρ)) : ℂ) := by
    refine Eq.trans ?_ hmean
    unfold FiniteMoment.fourthMoment FiniteMoment.finiteMean FiniteMoment.traceFourthWeight
    push_cast
    rw [div_eq_mul_inv,mul_comm]
    rfl
  exact_mod_cast he

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Nonempty ι]

private def sameOrbit (σ : G →* MulAut P) (p q : P) : Prop := ∃ g : G, σ g p = q

omit [Fintype G] [Fintype P] [DecidableEq P] in
private theorem sameOrbit_apply_iff (σ : G →* MulAut P) (p q : P) (g : G) :
    sameOrbit σ p (σ g q) ↔ sameOrbit σ p q := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨g⁻¹*z,?_⟩
    have hmul : σ (g⁻¹*z) p = σ g⁻¹ (σ z p) := by rw [map_mul]; rfl
    rw [hmul,hz]
    change (σ g⁻¹ * σ g) q = q
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  · rintro ⟨z,hz⟩
    refine ⟨g*z,?_⟩
    rw [map_mul]
    change σ g (σ z p) = σ g q
    rw [hz]

private theorem representative_conjugation (s : System P ι) (U : MatUnit ι) (σ : MulAut P)
    (hσ : RealizesAction s U σ) (q : P) :
    ∃ c : ℂ, conjugateLinear U (operatorBasis s q) = c • operatorBasis s (σ q) := by
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp (hσ q)
  refine ⟨(c : ℂ),?_⟩
  simpa only [operatorBasis_apply,conjugateLinear_apply,Units.val_mul,scalarHom_val,
    smul_mul_assoc,one_mul] using congrArg (fun U : MatUnit ι => (U : Mat ι)) hc

private def orbitMap (s : System P ι) (σ : G →* MulAut P) (p : P) : Module.End ℂ (Mat ι) :=
  (operatorBasis s).constr ℂ (fun q => if sameOrbit σ p q then operatorBasis s q else 0)

omit [Fintype G] in
private theorem orbitMap_apply_basis (s : System P ι) (σ : G →* MulAut P) (p q : P) :
    orbitMap s σ p (operatorBasis s q) = if sameOrbit σ p q then operatorBasis s q else 0 := by
  classical
  apply Basis.constr_basis

omit [Fintype G] in
private theorem orbitMap_mem (s : System P ι) (ρ : G →* MatUnit ι) (σ : G →* MulAut P)
    (hσ : ∀ g, RealizesAction s (ρ g) (σ g)) (p : P) :
    orbitMap s σ p ∈ commutant (conjugationRepresentation ρ) := by
  classical
  apply (mem_commutant_iff _ _).mpr
  intro g
  apply (operatorBasis s).ext
  intro q
  change orbitMap s σ p (conjugateLinear (ρ g) (operatorBasis s q)) =
    conjugateLinear (ρ g) (orbitMap s σ p (operatorBasis s q))
  obtain ⟨a,ha⟩ := representative_conjugation s (ρ g) (σ g) (hσ g) q
  rw [ha,map_smul,orbitMap_apply_basis,orbitMap_apply_basis,sameOrbit_apply_iff]
  split_ifs <;> simp only [ha, map_zero,smul_zero]

/-- Any selected family of distinct orbits has cardinality at most the fourth moment. -/
theorem card_orbit_representatives_le_moment {I : Type*} [Fintype I]
    (s : System P ι) (ρ : G →* MatUnit ι) (σ : G →* MulAut P)
    (hσ : ∀ g, RealizesAction s (ρ g) (σ g))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (ρ g : Mat ι))
    (r : I → P) (horb : ∀ i j, (∃ g : G, σ g (r i) = r j) → i = j) :
    (Fintype.card I : ℝ) ≤ FiniteMoment.fourthMoment (matrixValue ρ) := by
  classical
  let C := commutant (conjugationRepresentation ρ)
  let T (i : I) : C := ⟨orbitMap s σ (r i),orbitMap_mem s ρ σ hσ (r i)⟩
  have hli : LinearIndependent ℂ T := by
    apply LinearIndependent.of_comp C.subtype
    change LinearIndependent ℂ (fun j : I => orbitMap s σ (r j))
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let eval : Module.End ℂ (Mat ι) →ₗ[ℂ] ℂ := ((operatorBasis s).coord (r i)).comp
      (LinearMap.applyₗ (operatorBasis s (r i)))
    have he := congrArg eval hc
    rw [map_sum,map_zero] at he
    have hvalue (j : I) : eval (orbitMap s σ (r j)) = if j = i then 1 else 0 := by
      change (operatorBasis s).coord (r i) (orbitMap s σ (r j) (operatorBasis s (r i))) = _
      rw [orbitMap_apply_basis]
      by_cases h : j = i
      · subst j
        have hself : sameOrbit σ (r i) (r i) := ⟨1,by rw [map_one]; rfl⟩
        rw [ite_eq_left hself,ite_eq_left rfl]
        change (operatorBasis s).repr ((operatorBasis s) (r i)) (r i) = 1
        rw [Basis.repr_self_apply,ite_eq_left rfl]
      · have hne : ¬ sameOrbit σ (r j) (r i) := fun h' => h (horb j i h')
        simp only [ite_eq_right h,ite_eq_right hne,map_zero]
    simp only [map_smul, hvalue, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
    exact he
  rw [moment_eq_conjugation_commutant_finrank ρ hU]
  exact_mod_cast hli.fintype_card_le_finrank

/-- On the actual Pauli operator basis, fourth moment two forces a single
orbit of nonidentity labels. -/
theorem nonidentity_labels_transitive_of_moment_two
    (s : System P ι) (ρ : G →* MatUnit ι) (σ : G →* MulAut P)
    (hσ : ∀ g, RealizesAction s (ρ g) (σ g))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (ρ g : Mat ι))
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 2)
    (p q : P) (hp : p ≠ 1) (hq : q ≠ 1) : ∃ g : G, σ g p = q := by
  classical
  by_contra! hn
  let r : Fin 3 → P := ![1,p,q]
  have horb (i j : Fin 3) : sameOrbit σ (r i) (r j) ↔ i = j := by
    constructor
    · rintro ⟨g,hg⟩
      have hsymm (a b : P) (h : σ g a = b) : σ g⁻¹ b = a := by
        rw [← h]
        change (σ g⁻¹ * σ g) a = a
        rw [← map_mul,inv_mul_cancel,map_one]
        rfl
      fin_cases i <;> fin_cases j
      · rfl
      · change σ g 1 = p at hg
        rw [map_one] at hg
        exact (hp hg.symm).elim
      · change σ g 1 = q at hg
        rw [map_one] at hg
        exact (hq hg.symm).elim
      · change σ g p = 1 at hg
        have h := hsymm p 1 hg
        rw [map_one] at h
        exact (hp h.symm).elim
      · rfl
      · change σ g p = q at hg
        exact (hn g hg).elim
      · change σ g q = 1 at hg
        have h := hsymm q 1 hg
        rw [map_one] at h
        exact (hq h.symm).elim
      · change σ g q = p at hg
        exact (hn g⁻¹ (hsymm q p hg)).elim
      · rfl
    · rintro rfl
      exact ⟨1,by rw [map_one]; rfl⟩
  have hle := card_orbit_representatives_le_moment s ρ σ hσ hU r
    (fun i j h => (horb i j).mp h)
  norm_num [hm] at hle

/-- Fourth moment three forces transitivity within each nonidentity
level of an invariant label function, provided a second level occurs. -/
theorem nonidentity_labels_transitive_on_levels_of_moment_three {E : Type*}
    (s : System P ι) (ρ : G →* MatUnit ι) (σ : G →* MulAut P)
    (hσ : ∀ g, RealizesAction s (ρ g) (σ g))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (ρ g : Mat ι))
    (hm : FiniteMoment.fourthMoment (matrixValue ρ) = 3)
    (Q : P → E) (hQ : ∀ g x, Q (σ g x) = Q x)
    (p q w : P) (hp : p ≠ 1) (hq : q ≠ 1) (hw : w ≠ 1)
    (hpq : Q p = Q q) (hpw : Q p ≠ Q w) : ∃ g : G, σ g p = q := by
  classical
  by_contra! hn
  let r : Fin 4 → P := ![1,p,q,w]
  have hsymm (g : G) (a b : P) (h : σ g a = b) : σ g⁻¹ b = a := by
    rw [← h]
    change (σ g⁻¹ * σ g) a = a
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  have hfrom1 (g : G) (a : P) (ha : a ≠ 1) (h : σ g 1 = a) : False := by
    rw [map_one] at h
    exact ha h.symm
  have hto1 (g : G) (a : P) (ha : a ≠ 1) (h : σ g a = 1) : False :=
    hfrom1 g⁻¹ a ha (hsymm g a 1 h)
  have hcross (g : G) (a b : P) (hab : Q a ≠ Q b) (h : σ g a = b) : False :=
    hab ((hQ g a).symm.trans (congrArg Q h))
  have hqw : Q q ≠ Q w := hpq ▸ hpw
  have hinj (i j : Fin 4) (h : ∃ g : G, σ g (r i) = r j) : i = j := by
    obtain ⟨g, hg⟩ := h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hfrom1 g p hp hg).elim
    · exact (hfrom1 g q hq hg).elim
    · exact (hfrom1 g w hw hg).elim
    · exact (hto1 g p hp hg).elim
    · rfl
    · exact (hn g hg).elim
    · exact (hcross g p w hpw hg).elim
    · exact (hto1 g q hq hg).elim
    · exact (hn g⁻¹ (hsymm g q p hg)).elim
    · rfl
    · exact (hcross g q w hqw hg).elim
    · exact (hto1 g w hw hg).elim
    · exact (hcross g w p hpw.symm hg).elim
    · exact (hcross g w q hqw.symm hg).elim
    · rfl
  have h := card_orbit_representatives_le_moment s ρ σ hσ hU r hinj
  norm_num [hm] at h

end
end AdditiveDichotomyRebuild.NativePauliMomentOrbits
