import AdditiveDichotomyRebuild.NativeProductRayDihedralCharacters
import AdditiveDichotomyRebuild.NativeProductRayDeficit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The multiplicity of the actual odd scalar character of the binary
lift of the dihedral group on three letters. -/
namespace AdditiveDichotomyRebuild.NativeProductRayDihedral

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeDihedralSocleExtraction Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup U2} [Fintype L]

/-- The one-dimensional representation of a unit-valued character. -/
abbrev oddCharacterRepresentation (χ : L →* ℂˣ) : Representation ℂ L ℂ :=
  NativeProductRayDeficit.unaryCharacterRepresentation χ

@[simp] theorem oddCharacterRepresentation_character (χ : L →* ℂˣ) (a : L) :
    (oddCharacterRepresentation χ).character a = (χ a : ℂ) := by
  change LinearMap.trace ℂ ℂ ((χ a : ℂ) • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul,LinearMap.trace_one,Module.finrank_self] <;> simp [smul_eq_mul]

private theorem trace_eq_neg_scalar_cube (hdet : ∀ a : L, (matrix a.val).det = 1)
    (e : projectiveImage L ≃* D3Perm) {a : L} (ha : a ∈ rotations e)
    (hns : a ∉ scalarKernel L) :
    Matrix.trace (matrix a.val) = -scalarCoefficient (a^3) ∧ Matrix.trace (matrix a.val)^2 = 1 := by
  let A := matrix a.val
  let t := Matrix.trace A
  have ht : t^2 = 1 := by
    have hh := physical_character_of_projective_three hdet a (n := 2) (by decide)
      hns ((dihedral_q_pow_eq_one_iff e a 3).mp ha)
    rwa [physicalRepresentation_character] at hh
  have hchar : A^2 - t • A + 1 = 0 := by
    simpa only [Matrix.charpoly_fin_two,map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,one_smul,
      show A.det = 1 from hdet a,t] using Matrix.aeval_self_charpoly A
  have hsq : A^2 = t • A - 1 := by
    apply eq_sub_iff_add_eq.mpr
    calc
      A^2 + 1 = (A^2 - t • A + 1) + t • A := by abel
      _ = t • A := by rw [hchar,zero_add]
  have hcube : A^3 = -(t • (1 : UnaryMatrix)) := by
    calc
      A^3 = (t • A - 1) * A := by rw [pow_succ,hsq]
      _ = t • A^2 - A := by rw [sub_mul,one_mul,smul_mul_assoc,pow_two]
      _ = -(t • 1) := by rw [hsq,smul_sub,smul_smul,← pow_two,ht,one_smul]; abel
  have hpow (m : ℕ) : matrix (a^m).val = A^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,Subgroup.coe_mul,matrix_mul,ih,pow_succ]
  have h := congrArg (fun M : UnaryMatrix => M 0 0) ((hpow 3).trans hcube)
  have hc : scalarCoefficient (a^3) = -t := by simpa [scalarCoefficient] using h
  exact ⟨by rw [hc,neg_neg], ht⟩

/-- The scalar-compatible odd character has multiplicity `(2^n−2)/6`.
The public even-width formula for the standard dihedral type at width two
accounts for the rotation contribution, and the scalar correction supplies
precisely the changed weight on the identity fibre. -/
theorem odd_dihedral_character_multiplicity
    (e : projectiveImage L ≃* D3Perm) (hdet : ∀ a : L, (matrix a.val).det = 1)
    (χ : L →* ℂˣ)
    (hscalar : ∀ a : L, a ∈ scalarKernel L → (χ a : ℂ) = scalarCoefficient a)
    (hrot : ∀ a : L, a ∈ rotations e → (χ a : ℂ) = scalarCoefficient (a^3))
    {n : ℕ} (hn : Odd n) :
    (Module.finrank ℂ (multiplicitySpace (oddCharacterRepresentation χ) n) : ℂ) =
      ((2 : ℂ)^n - 2)/6 := by
  classical
  let τ := oddCharacterRepresentation χ
  let q := dihedralGaugeMap e
  let σ : Representation ℂ L
      (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
    dihedralStandard.comp q
  let delta (a : L) : ℂ := if a ∈ scalarKernel L then 1 else 0
  have hdeltaS (a : L) (ha : a ∈ scalarKernel L) : delta a = 1 := by
    change (if a ∈ scalarKernel L then (1:ℂ) else 0) = 1
    exact if_pos ha
  have hdeltaN (a : L) (ha : a ∉ scalarKernel L) : delta a = 0 := by
    change (if a ∈ scalarKernel L then (1:ℂ) else 0) = 0
    exact if_neg ha
  let c : ℂ := (2 : ℂ)^n - 8
  have hnpos : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
  have odd_pow (z : ℂ) (hz : z^2 = 1) : z^n = z := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,pow_succ,pow_mul,hz,one_pow,one_mul]
  have hχ (a : L) : (χ a⁻¹ : ℂ) * (χ a : ℂ) = 1 := by
    have h : χ a⁻¹ * χ a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    exact congrArg (fun u : ℂˣ => (u : ℂ)) h
  have hr1 (a : L) : σ.character a⁻¹ = dihedralStandard.character (q a)⁻¹ := by
    change dihedralStandard.character (q a⁻¹) = _
    rw [map_inv]
  have hpoint (a : L) :
      τ.character a⁻¹ * Matrix.trace (matrix a.val)^n =
        σ.character a⁻¹ * Matrix.trace (matrix a.val)^2 + c * delta a := by
    change (oddCharacterRepresentation χ).character a⁻¹ * _ = _
    rw [oddCharacterRepresentation_character,hr1]
    by_cases hs : a ∈ scalarKernel L
    · have hq : q a = 1 := (dihedral_q_eq_one_iff e a).mpr hs
      have htwo := scalar_coefficient_even_pow hdet hs (n := 2) (by decide)
      have ht : Matrix.trace (matrix a.val) = (2 : ℂ) * scalarCoefficient a := by
        rw [scalar_matrix hs]
        simp [Matrix.trace]
      rw [ht,mul_pow,mul_pow,odd_pow _ htwo,htwo,mul_one,← hscalar a hs,
        mul_left_comm _ ((2 : ℂ)^n),hχ,mul_one,hq,inv_one,Representation.char_one,
        dihedralStandard_finrank]
      simp only [c,hdeltaS a hs,mul_one]
      norm_num <;> ring
    · have hq : q a ≠ 1 := fun h => hs ((dihedral_q_eq_one_iff e a).mp h)
      by_cases hrot' : a ∈ rotations e
      · obtain ⟨ht,ht2⟩ := trace_eq_neg_scalar_cube hdet e hrot' hs
        have hchar := (dihedral_rotation_characters (q a) hq hrot').2
        rw [odd_pow _ ht2,ht2,ht,← hrot a hrot',mul_neg,hχ,hchar]
        simp only [hdeltaN a hs,mul_one,mul_zero,add_zero]
      · have hz := physical_character_of_projective_two hdet a (n := 1) (by decide) hs
          ((dihedral_q_pow_eq_one_iff e a 2).mp (perm_dihedral_reflection _ hrot'))
        rw [physicalRepresentation_character,pow_one] at hz
        simp only [hz,zero_pow hnpos.ne',zero_pow (by decide : (2:ℕ) ≠ 0),
          hdeltaN a hs,mul_zero,add_zero]
  have hBase : inverseCharacterAverage σ 2 = 1 := by
    rw [inverseCharacterAverage_eq_multiplicity]
    have h := dihedral_multiplicity_formula dihedralStandard e hdet (n := 2) (by decide)
      (by decide) (-1) (fun p hp h3 => (dihedral_rotation_characters p hp h3).2)
    norm_num [dihedralStandard_finrank] at h
    exact_mod_cast h
  have hcard : Nat.card (projectiveImage L) = 6 :=
    (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; decide)
  have hdelta : (Fintype.card L : ℂ)⁻¹ * ∑ a : L, delta a = 1/6 := by
    have h := weightedAverage_eq_leading_add_remainder delta 1 0
      (fun a ha => by simp only [hdeltaS a ha,pow_zero,mul_one,Nat.cast_one])
    have hzero : (∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
        delta a * Matrix.trace (matrix a.val) ^ 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hdeltaN a (Finset.mem_filter.mp ha).2,zero_mul]
    rw [hzero,hcard] at h
    simpa using h
  rw [← inverseCharacterAverage_eq_multiplicity]
  change inverseCharacterAverage τ n = _
  unfold inverseCharacterAverage
  simp_rw [hpoint,Finset.sum_add_distrib,← Finset.mul_sum, mul_add]
  change inverseCharacterAverage σ 2 + (Fintype.card L : ℂ)⁻¹ *
    (c * ∑ a : L, delta a) = _
  rw [hBase,mul_left_comm _ c,hdelta]
  unfold c
  ring

end
end AdditiveDichotomyRebuild.NativeProductRayDihedral
