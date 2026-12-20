import AdditiveDichotomyRebuild.NativeDihedralPhysicalCharacter
import TauCeti.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The cube of the actual cyclic projective lift defines one character.
It matches the stabilizer eigenphase at all selected widths and its exact
physical multiplicity follows from the actual trace sum. -/
namespace AdditiveDichotomyRebuild.NativeCyclicThreeCubeCharacter

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeUnaryBootstrapAssembly NativeDihedralSocleExtraction
open ProjectiveTower TensorSquareReduction TauCeti
open Module Representation
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {L : Subgroup FiniteCharacterAsymptotics.U2}

/-- Cubing any element of a projective lift of order three lands in
its literal scalar kernel. -/
theorem cube_mem_scalarKernel
    (hcard : Nat.card (projectiveImage L) = 3) (a : L) : a^3 ∈ scalarKernel L := by
  have h := pow_card_eq_one' (x := (projectiveMap L).rangeRestrict a)
  rw [hcard] at h
  change projectiveMap L (a^3) = 1
  rw [map_pow]
  exact congrArg Subtype.val h

private theorem lift_commute
    (hcard : Nat.card (projectiveImage L) = 3) (a b : L) : Commute a b := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : IsCyclic (projectiveImage L) := isCyclic_of_prime_card hcard
  let q := (projectiveMap L).rangeRestrict
  have hcen : q.ker ≤ Subgroup.center L := by
    intro z hz
    change z ∈ (projectiveMap L).rangeRestrict.ker at hz
    have hs : z ∈ scalarKernel L := by
      simpa only [MonoidHom.ker_rangeRestrict] using hz
    exact Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (scalar_commute ((mem_scalarKernel_iff L z).mp hs) x.val).symm
  exact (q.isMulCommutative_of_isCyclic_of_ker_le_center hcen).is_comm.comm a b

private theorem matrix_pow (a : FiniteCharacterAsymptotics.U2) (i : ℕ) :
    matrix (a^i) = matrix a ^ i := by
  induction i with
  | zero => simp only [pow_zero,matrix_one]
  | succ i hi => rw [pow_succ,matrix_mul,hi,pow_succ]

/-- The coefficient of the scalar cube is the character value. -/
def cubePhase (a : L) : ℂ := scalarCoefficient (a^3)

theorem cubePhase_matrix
    (hcard : Nat.card (projectiveImage L) = 3) (a : L) :
    matrix a.val ^ 3 = cubePhase a • (1 : UnaryMatrix) := by
  have h := scalar_matrix (cube_mem_scalarKernel hcard a)
  change matrix (a.val^3) = cubePhase a • (1 : UnaryMatrix) at h
  rwa [matrix_pow] at h

private theorem cubePhase_one : cubePhase (1 : L) = 1 := by
  simp [cubePhase,scalarCoefficient]

private theorem cubePhase_mul (hcard : Nat.card (projectiveImage L) = 3) (a b : L) :
    cubePhase (a*b) = cubePhase a * cubePhase b := by
  have hm := (lift_commute hcard a b).mul_pow 3
  unfold cubePhase
  rw [hm]
  change (matrix ((a^3).val * (b^3).val)) 0 0 =
    scalarCoefficient (a^3) * scalarCoefficient (b^3)
  rw [matrix_mul,scalar_matrix (cube_mem_scalarKernel hcard a),
    scalar_matrix (cube_mem_scalarKernel hcard b),smul_mul_smul_comm,one_mul]
  simp

private theorem cubePhase_ne_zero (hcard : Nat.card (projectiveImage L) = 3) (a : L) :
    cubePhase a ≠ 0 := by
  have h := cubePhase_mul hcard a a⁻¹
  rw [mul_inv_cancel,cubePhase_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact one_ne_zero h

/-- The scalar cubes form an actual group character with values in the
complex units. -/
def cubeCharacter (hcard : Nat.card (projectiveImage L) = 3) : L →* ℂˣ where
  toFun a := Units.mk0 (cubePhase a) (cubePhase_ne_zero hcard a)
  map_one' := by
    apply Units.ext
    exact cubePhase_one
  map_mul' a b := by
    apply Units.ext
    exact cubePhase_mul hcard a b

@[simp] theorem cubeCharacter_coe (hcard : Nat.card (projectiveImage L) = 3) (a : L) :
    (cubeCharacter hcard a : ℂ) = cubePhase a := rfl

/-- The literal one-dimensional representation defined by the scalar cube. -/
def cubeRepresentation (hcard : Nat.card (projectiveImage L) = 3) :
    Representation ℂ L ℂ where
  toFun a := cubePhase a • LinearMap.id
  map_one' := by
    rw [cubePhase_one,one_smul,Module.End.one_eq_id]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    change cubePhase (a*b) • x = cubePhase a • (cubePhase b • x)
    rw [cubePhase_mul hcard,smul_smul]

@[simp] theorem cubeRepresentation_character (hcard : Nat.card (projectiveImage L) = 3)
    (a : L) : (cubeRepresentation hcard).character a = cubePhase a := by
  change LinearMap.trace ℂ ℂ (cubePhase a • (LinearMap.id : Module.End ℂ ℂ)) = _
  simp only [map_smul,LinearMap.trace_id,Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

theorem cubeRepresentation_irreducible (hcard : Nat.card (projectiveImage L) = 3) :
    (cubeRepresentation hcard).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- A progression of positive odd widths on which every phase agrees
with its cube. The period records the order of the actual lift. -/
def selectedWidth (L : Subgroup FiniteCharacterAsymptotics.U2) [Fintype L] (k : ℕ) : ℕ :=
  3 + (2*Fintype.card L)*k

variable [Fintype L]

private theorem group_pow_selectedWidth (a : L) (k : ℕ) : a^(selectedWidth L k) = a^3 := by
  have hCard : a ^ Fintype.card L = 1 := pow_card_eq_one
  calc
    a^(selectedWidth L k) = a^3 * (a ^ Fintype.card L)^(2*k) := by
      unfold selectedWidth
      rw [pow_add,show (2 * Fintype.card L)*k = Fintype.card L*(2*k) by ring,pow_mul]
    _ = a^3 := by rw [hCard,one_pow,mul_one]

theorem selectedWidth_matrix (hcard : Nat.card (projectiveImage L) = 3)
    (a : L) (k : ℕ) :
    matrix a.val ^ (selectedWidth L k) = cubePhase a • (1 : UnaryMatrix) := by
  have he := congrArg (fun x : L => matrix x.val) (group_pow_selectedWidth a k)
  change matrix (a.val^(selectedWidth L k)) = matrix (a.val^3) at he
  rw [matrix_pow,matrix_pow] at he
  exact he.trans (cubePhase_matrix hcard a)

private theorem mulVec_matrix_pow_of_eigen (A : UnaryMatrix) (v : UnaryState) (z : ℂ)
    (he : A *ᵥ v = z • v) (n : ℕ) : A^n *ᵥ v = z^n • v := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,one_smul]
  | succ n ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,he,smul_smul,pow_succ]

/-- On every actual stabilized unary line, the represented character
equals the physical tensor eigenphase at the selected width. -/
theorem selectedWidth_character_of_eigenvector (hcard : Nat.card (projectiveImage L) = 3)
    (a : L) {v : UnaryState} (hv : v ≠ 0) {z : ℂ}
    (he : matrix a.val *ᵥ v = z • v) (k : ℕ) :
    (cubeRepresentation hcard).character a = z ^ (selectedWidth L k) := by
  rw [cubeRepresentation_character]
  have h := mulVec_matrix_pow_of_eigen (matrix a.val) v z he (selectedWidth L k)
  rw [selectedWidth_matrix hcard a k,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  exact smul_left_injective ℂ hv h

theorem cubeRepresentation_allowed (hcard : Nat.card (projectiveImage L) = 3) (k : ℕ) :
    AllowedAt (cubeRepresentation hcard) (selectedWidth L k) := by
  intro a ha
  have h := selectedWidth_matrix hcard a k
  rw [scalar_matrix ha,smul_pow,one_pow] at h
  have he := smul_left_injective ℂ (one_ne_zero : (1 : UnaryMatrix) ≠ 0) h
  change cubePhase a • (LinearMap.id : Module.End ℂ ℂ) =
    scalarCoefficient a ^ (selectedWidth L k) • LinearMap.id
  rw [he]

private theorem trace_cube_eq_neg_phase
    (hcard : Nat.card (projectiveImage L) = 3)
    (hdet : ∀ a : L, (matrix a.val).det = 1) (a : L) (ha : a ∉ scalarKernel L) :
    Matrix.trace (matrix a.val)^3 = -cubePhase a := by
  let A := matrix a.val
  let t := A.trace
  have ht₂ : t^2 = 1 := by
    change Matrix.trace (matrix a.val)^2 = 1
    rw [← physicalRepresentation_character L 2 a]
    apply physical_character_of_projective_three hdet a (by decide) ha
    rw [←map_pow]
    exact cube_mem_scalarKernel hcard a
  have hCH := Matrix.aeval_self_charpoly A
  have hDetA : A.det = 1 := hdet a
  simp only [Matrix.charpoly_fin_two,map_add,map_sub,map_pow,map_mul,
    Polynomial.aeval_X,Polynomial.aeval_C,hDetA] at hCH
  have hsq : A^2 = t • A - 1 := by
    have he : A^2 - t • A = -(1 : UnaryMatrix) := by
      have hh : A^2 - t • A + (1 : UnaryMatrix) = 0 := by
        simpa only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,one_smul,t] using hCH
      simpa using congrArg (fun M : UnaryMatrix => M - 1) hh
    calc
      A^2 = (A^2 - t • A) + t • A := (sub_add_cancel _ _).symm
      _ = t • A - 1 := by rw [he]; abel
  have hc : A^3 = -t • (1 : UnaryMatrix) := by
    calc
      A^3 = (t • A - 1) * A := by rw [pow_succ,hsq]
      _ = t • (A^2) - A := by rw [sub_mul,one_mul,smul_mul_assoc,pow_two]
      _ = (t^2-1) • A - t • (1 : UnaryMatrix) := by
        rw [hsq,smul_sub,sub_smul,smul_smul,one_smul,pow_two]
        abel
      _ = _ := by rw [ht₂,sub_self,zero_smul,zero_sub,neg_smul]
  have hPhase := smul_left_injective ℂ (one_ne_zero : (1 : UnaryMatrix) ≠ 0)
    ((cubePhase_matrix hcard a).symm.trans hc)
  change t^3 = -cubePhase a
  rw [pow_succ,ht₂,one_mul,hPhase,neg_neg]

private theorem weighted_nonscalar_summand
    (hcard : Nat.card (projectiveImage L) = 3)
    (hdet : ∀ a : L, (matrix a.val).det = 1) (a : L) (ha : a ∉ scalarKernel L) (k : ℕ) :
    (cubeRepresentation hcard).character a⁻¹ * Matrix.trace (matrix a.val)^(selectedWidth L k) = -1 := by
  have ht₂ : Matrix.trace (matrix a.val)^2 = 1 := by
    rw [← physicalRepresentation_character L 2 a]
    apply physical_character_of_projective_three hdet a (by decide) ha
    rw [←map_pow]
    exact cube_mem_scalarKernel hcard a
  have hc := cubePhase_mul hcard a⁻¹ a
  rw [inv_mul_cancel,cubePhase_one] at hc
  have hWidth : selectedWidth L k = 3+2*(Fintype.card L*k) := by unfold selectedWidth; ring
  rw [cubeRepresentation_character,hWidth,pow_add,pow_mul,ht₂,one_pow,mul_one,
    trace_cube_eq_neg_phase hcard hdet a ha,mul_neg,←hc]

/-- The actual full multiplicity is exactly the cyclic-filter value
on the selected progression. -/
theorem cubeRepresentation_full_multiplicity
    (hcard : Nat.card (projectiveImage L) = 3)
    (hdet : ∀ a : L, (matrix a.val).det = 1) (k : ℕ) :
    (Module.finrank ℂ (multiplicitySpace (cubeRepresentation hcard) (selectedWidth L k)) : ℂ) =
      ((2 : ℂ)^(selectedWidth L k)-2)/3 := by
  classical
  let n := selectedWidth L k
  let τ := cubeRepresentation hcard
  let Z := Nat.card (scalarKernel L)
  have hcount : Z*3 = Fintype.card L := by
    have hh := scalar_card_mul_projective_card L
    rwa [hcard,Nat.card_eq_fintype_card (α := L)] at hh
  have hZ : (Z : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := scalarKernel L)).ne'
  let S := (Finset.univ : Finset L).filter (fun a => a ∈ scalarKernel L)
  let T := (Finset.univ : Finset L).filter (fun a => a ∉ scalarKernel L)
  have hS : S.card = Z := by
    rw [show Z = Fintype.card (scalarKernel L) from Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun a : L => a ∈ scalarKernel L)).symm
  have hT : T.card = 2*Z := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
      (fun a : L => a ∈ scalarKernel L)
    change S.card+T.card = (Finset.univ : Finset L).card at hs
    rw [hS,Finset.card_univ,← hcount] at hs
    omega
  have hsum : (∑ a ∈ Finset.univ.filter (fun a : L => a ∉ scalarKernel L),
      τ.character a⁻¹ * Matrix.trace (matrix a.val)^n) = -(2*(Z : ℂ)) := by
    change (∑ a ∈ T, τ.character a⁻¹ * Matrix.trace (matrix a.val)^n) = _
    calc
      _ = ∑ _a ∈ T, (-1 : ℂ) := Finset.sum_congr rfl
        (fun a ha => weighted_nonscalar_summand hcard hdet a (Finset.mem_filter.mp ha).2 k)
      _ = _ := by simp [hT,nsmul_eq_mul]
  change (Module.finrank ℂ (multiplicitySpace τ n) : ℂ) = ((2 : ℂ)^n-2)/3
  rw [← inverseCharacterAverage_eq_multiplicity]
  unfold inverseCharacterAverage
  rw [weightedAverage_eq_leading_add_remainder (fun a : L => τ.character a⁻¹) 1 n (by
    intro a ha
    have hAllowed : AllowedAt τ n := cubeRepresentation_allowed hcard k
    rw [allowed_scalar_character_inv τ hAllowed ha]
    simpa only [Module.finrank_self] using scalar_character_summand τ hAllowed ha)]
  have hCountC : (Fintype.card L : ℂ) = (Z : ℂ)*3 := by exact_mod_cast hcount.symm
  rw [hsum,hcard,hCountC]
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  field_simp [hZ] <;> ring


theorem cubeRepresentation_full_multiplicity_real
    (hcard : Nat.card (projectiveImage L) = 3)
    (hdet : ∀ a : L, (matrix a.val).det = 1) (k : ℕ) :
    (Module.finrank ℂ (multiplicitySpace (cubeRepresentation hcard) (selectedWidth L k)) : ℝ) =
      ((2 : ℝ)^(selectedWidth L k)-2)/3 := by
  apply Complex.ofReal_injective
  push_cast
  exact cubeRepresentation_full_multiplicity hcard hdet k

/-- The character on the actual determinant-one lift of the residual
projective group of order three. The last conclusion gives the endpoint
phase for every actual stabilizer of every nonzero unary line. -/
theorem actual_cyclicThree_cube_character
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (h₃ : Nat.card (UnarySymmetryGroups.K G) = 3) :
    let L := characterLift G hf hm
    ∃ τ : Representation ℂ L ℂ, τ.IsIrreducible ∧
      ∀ k : ℕ, let n := selectedWidth L k
        AllowedAt τ n ∧
        (Module.finrank ℂ (multiplicitySpace τ n) : ℝ) = ((2 : ℝ)^n - 2)/3 ∧
        ∀ (a : L) {v : UnaryState}, v ≠ 0 → ∀ {z : ℂ},
          matrix a.val *ᵥ v = z • v → τ a = z^n • LinearMap.id := by
  let L := characterLift G hf hm
  have hP : Nat.card (projectiveImage L) = 3 :=
    (characterLift_projective_card G hf hm hexact).trans h₃
  have hdet (a : L) : (matrix a.val).det = 1 := a.property.1
  refine ⟨cubeRepresentation hP,cubeRepresentation_irreducible hP,?_⟩
  intro k
  refine ⟨cubeRepresentation_allowed hP k, ?_, ?_⟩
  · exact cubeRepresentation_full_multiplicity_real hP hdet k
  · intro a v hv z he
    have hz := selectedWidth_character_of_eigenvector hP a hv he k
    rw [cubeRepresentation_character] at hz
    change cubePhase a • (LinearMap.id : Module.End ℂ ℂ) =
      z^(selectedWidth L k) • LinearMap.id
    rw [hz]

end
end AdditiveDichotomyRebuild.NativeCyclicThreeCubeCharacter
