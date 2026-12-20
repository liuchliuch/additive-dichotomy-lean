import AdditiveDichotomyRebuild.NativeCyclicBlockCenterCanonical
import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegreesFundamental
import AdditiveDichotomyRebuild.NativeCFSGModularSections

/-! A pure scalar central character detects every nontrivial low-dimensional
special unitary module, including modules which are not semisimple. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix Representation NativeCanonicalWeilOrbits NativeCanonicalWeilTypes
open NativeCFSGModularSections
open NativeCFSGUnitaryModularDegrees (HasNontrivialAction low_dimension_digit_classification
  isSimpleRep_of_irreducible naturalModelEquiv naturalModelEquiv_suRep dualModelEquiv dualModelEquiv_suRep)
open CFSG.ComponentClassification.BFailureOdd
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r : ℕ}

private theorem cubicScalar_mat (hF : Nat.card F = 4) (hr : 3 ∣ r) (ω : Fˣ) :
    SUExtras.mat (unitaryInvolution F 2 1) r (cubicScalarSU hF hr ω) =
      (ω : F) • (1 : Matrix (Fin r) (Fin r) F) := by
  rw [SUExtras.mat_apply]
  change (GeneralLinearGroup.scalar (Fin r) ω : Matrix (Fin r) (Fin r) F) = _
  ext i j
  by_cases hij : i = j <;> simp [GeneralLinearGroup.coe_scalar,Matrix.scalar,Matrix.diagonal,hij]

private theorem no_nonzero_fixed_by_smul {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {a : F} (ha : a ≠ 1) {v : V} (hv : a • v = v) : v = 0 := by
  have he : (a - 1) • v = 0 := by rw [sub_smul,hv,one_smul,sub_self]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha)

private theorem section_cubic_action_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ρ : Representation F (StandardSU F r) V}
    (S : IrreducibleSectionData ρ) (g : StandardSU F r) (hg : ρ g = 1) :
    S.action g = 1 := by
  apply LinearMap.ext
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (⟨ρ g x.val, S.upper_invariant g x.property⟩ : S.upper) =
      Submodule.Quotient.mk x
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact congrArg (fun A : Module.End F V => A x.val) hg

/-- A module on which the cubic scalar acts trivially must be trivial below
the second binomial coefficient. The irreducible section is selected from
the original module by perfectness. -/
theorem low_dimension_cubic_scalar_trivial {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hF : Nat.card F = 4) (hr : 5 ≤ r) (hr₃ : 3 ∣ r)
    (ω : Fˣ) (hω : ω ≠ 1) (ρ : Representation F (StandardSU F r) V)
    (hdim : Module.finrank F V < r.choose 2)
    (hρ : ρ (cubicScalarSU hF hr₃ ω) = 1) :
    ∀ g, ρ g = 1 := by
  classical
  let _ := standardSU_isPerfect hF (by omega : 4 ≤ r)
  by_contra! h
  have hnt : ¬ ρ.IsTrivial := by
    intro htr
    obtain ⟨g,hg⟩ := h
    exact hg (isTrivial_def ρ g)
  obtain ⟨S⟩ := perfect_nontrivial_action_has_irreducible_section ρ hnt
  let _ := S.irreducible
  let z := cubicScalarSU hF hr₃ ω
  have hz : S.action z = 1 := section_cubic_action_eq_one S z hρ
  have hw : HasNontrivialAction S.action := by
    unfold HasNontrivialAction
    by_contra! hnone
    exact S.nontrivial ⟨fun g => LinearMap.ext (hnone g)⟩
  have hwitness := hw
  obtain ⟨g,v,hgv⟩ := hwitness
  have hv : v ≠ 0 := by rintro rfl; simp at hgv
  have hω₀ : (ω : F) ≠ 1 := fun he => hω (Units.ext he)
  have hωinv : (ω : F)⁻¹ ≠ 1 := fun he => hω₀ (inv_eq_one.mp he)
  have hmat :
      (SUExtras.mat (unitaryInvolution F 2 1) r z).map (algebraMap F F) =
        (ω : F) • (1 : Matrix (Fin r) (Fin r) F) := by
    rw [cubicScalar_mat hF hr₃ ω]
    ext i j
    simp [Matrix.map_apply]
  have hmatInv : (((ω : F) • (1 : Matrix (Fin r) (Fin r) F))⁻¹)ᵀ = (ω : F)⁻¹ • 1 := by
    change (((ω : Fˣ) • (1 : Matrix (Fin r) (Fin r) F))⁻¹)ᵀ = (ω : F)⁻¹ • 1
    rw [Matrix.inv_smul' _ ω (by simp),inv_one,Matrix.transpose_smul,Matrix.transpose_one]
    simp [Units.smul_def]
  rcases low_dimension_digit_classification hF hr S.action
    (isSimpleRep_of_irreducible S.action) hw (S.dimension_le.trans_lt hdim) with hN | hD
  · obtain ⟨E,hE⟩ := hN
    let B := E.trans (naturalModelEquiv (k := F) (by omega : 2 ≤ r))
    have he := congrArg (naturalModelEquiv (k := F) (by omega : 2 ≤ r)) (hE z v)
    rw [naturalModelEquiv_suRep, hmat, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    rw [hz] at he
    have hb : (ω : F) • B v = B v := he.symm
    exact hv (B.injective ((no_nonzero_fixed_by_smul hω₀ hb).trans B.map_zero.symm))
  · obtain ⟨E,hE⟩ := hD
    let B := E.trans (dualModelEquiv (k := F) (by omega : 2 ≤ r))
    have he := congrArg (dualModelEquiv (k := F) (by omega : 2 ≤ r)) (hE z v)
    rw [dualModelEquiv_suRep, hmat, hmatInv, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    rw [hz] at he
    have hb : (ω : F)⁻¹ • B v = B v := he.symm
    exact hv (B.injective ((no_nonzero_fixed_by_smul hωinv hb).trans B.map_zero.symm))

/-- The actual fixed space of the cubic scalar is invariant under the
whole special unitary group. Its restricted action is trivial whenever
that fixed space has dimension below the low-degree cutoff. -/
theorem fixed_cubic_space_trivial {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hF : Nat.card F = 4) (hr : 5 ≤ r) (hr₃ : 3 ∣ r)
    (ω : Fˣ) (hω : ω ≠ 1) (ρ : Representation F (StandardSU F r) V)
    (hd : Module.finrank F (Module.End.eigenspace (ρ (cubicScalarSU hF hr₃ ω)) 1) < r.choose 2) :
    ∀ (g : StandardSU F r) (v : V),
      ρ (cubicScalarSU hF hr₃ ω) v = v → ρ g v = v := by
  let z := cubicScalarSU hF hr₃ ω
  let X := Module.End.eigenspace (ρ z) 1
  have hinv (g : StandardSU F r) : X ≤ X.comap (ρ g) := by
    intro x hx
    change ρ g x ∈ Module.End.eigenspace (ρ z) 1
    apply Module.End.mem_eigenspace_iff.mpr
    have hz := Module.End.mem_eigenspace_iff.mp hx
    have hcomm : g*z = z*g := Subgroup.mem_center_iff.mp (cubicScalarSU_central hF hr₃ ω) g
    calc
      ρ z (ρ g x) = ρ g (ρ z x) := by
        change (ρ z * ρ g) x = (ρ g * ρ z) x
        rw [← map_mul,← map_mul,hcomm]
      _ = _ := by rw [hz,map_smul]
  let σ := ρ.subrepresentation X hinv
  have hσ : σ z = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ z v.val = v.val
    simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp v.property
  have hs := low_dimension_cubic_scalar_trivial hF hr hr₃ ω hω σ hd hσ
  intro g v hv
  have hmem : v ∈ X := Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hv)
  exact congrArg Subtype.val (congrArg (fun A : Module.End F X => A ⟨v,hmem⟩) (hs g))

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
