import AdditiveDichotomyRebuild.NativeFrameTowerTransport
import AdditiveDichotomyRebuild.LocalAdjointProductRigidity
import AdditiveDichotomyRebuild.SingularUnarySolutions
import AdditiveDichotomyRebuild.UnarySymmetryGroups
import AdditiveDichotomyRebuild.NativeUnaryBootstrapAssembly
import AdditiveDichotomyRebuild.OneAxisNormalizerMonomial

/-! A single algebraic change of unary frame retains the residual
hypotheses and reflects the recovered structural predicate. -/
namespace AdditiveDichotomyRebuild.NativeFrameSymmetryReflection

open GateSemantics ProjectiveTower TensorFrameReflection MonomialCircuitEstimator
open NativeFrameTowerTransport NativeUnaryBootstrapAssembly
open HomogeneousRayReflection SingularUnarySolutions UnarySymmetryGroups UnaryCharacterExactification
open TensorSquareReduction
open OneAxisNormalizerMonomial (inFrame_conjTranspose)
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def adjointFrame (V : UnaryFrame) : UnaryFrame :=
  ⟨V.matrix.conjTranspose, conjTranspose_isUnitary V.unitary⟩

private theorem unaryFrame_eq_of_matrix_eq {A B : UnaryFrame}
    (h : A.matrix = B.matrix) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem adjointFrame_algebraic {V : UnaryFrame} (hV : AlgebraicFrame V) :
    AlgebraicFrame (adjointFrame V) := fun i j => algebraic_star (hV j i)

private theorem inFrame_adjointFrame_inverse (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n) :
    inFrame (adjointFrame V) (inFrame V U) = U := by
  let F := tensorPower V.matrix n
  have hf : F * Fᴴ = 1 := (tensorPower_isUnitary V.unitary n).2
  change (tensorPower V.matrixᴴ n)ᴴ * (Fᴴ * U * F) * tensorPower V.matrixᴴ n = U
  rw [tensorPower_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (F * Fᴴ) * U * (F * Fᴴ) := by noncomm_ring
    _ = _ := by rw [hf, one_mul, mul_one]

private theorem inFrame_injective (V : UnaryFrame) (n : ℕ) :
    Function.Injective (inFrame V : QubitMatrix n → QubitMatrix n) :=
  fun _ _ h => by simpa only [inFrame_adjointFrame_inverse V] using congrArg (inFrame (adjointFrame V)) h

private def composeFrames (V W : UnaryFrame) : UnaryFrame :=
  ⟨V.matrix * W.matrix, V.unitary.mul W.unitary⟩

theorem inFrame_composeFrames (V W : UnaryFrame) {n : ℕ} (A : QubitMatrix n) :
    inFrame W (inFrame V A) = inFrame (composeFrames V W) A := by
  unfold inFrame composeFrames
  rw [tensorPower_mul, Matrix.conjTranspose_mul]
  noncomm_ring

private theorem preservesProducts_of_inFrame (V : UnaryFrame) {n : ℕ} (U : QubitMatrix n)
    (hU : PreservesPureProducts (inFrame V U)) : PreservesPureProducts U := by
  let F := tensorPower V.matrix n
  have hF : PreservesPureProducts F :=
    LocalAdjointProductRigidity.tensorFactors_preservesPureProducts (fun _ => V.matrix)
      (fun _ => V.unitary)
  have hFt : PreservesPureProducts Fᴴ := by
    rw [← tensorPower_conjTranspose]
    exact LocalAdjointProductRigidity.tensorFactors_preservesPureProducts (fun _ => V.matrixᴴ)
      (fun _ => conjTranspose_isUnitary V.unitary)
  have hf : F * Fᴴ = 1 := (tensorPower_isUnitary V.unitary n).2
  have h := (hF.mul hU).mul hFt
  have he : F * inFrame V U * Fᴴ = U := by
    change F * (Fᴴ * U * F) * Fᴴ = U
    calc
      _ = (F * Fᴴ) * U * (F * Fᴴ) := by noncomm_ring
      _ = _ := by rw [hf, one_mul, mul_one]
  rwa [he] at h

theorem product_of_frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (h : SatisfiesProductCondition (frameLibrary G V hV)) : SatisfiesProductCondition G :=
  fun g => preservesProducts_of_inFrame V (G.matrix g) (h g)

theorem monomial_of_frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (h : SatisfiesMonomialCondition (frameLibrary G V hV)) : SatisfiesMonomialCondition G := by
  obtain ⟨W, hW⟩ := h
  exact ⟨composeFrames V W, fun g => by rw [← inFrame_composeFrames]; exact hW g⟩

theorem clifford_of_frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (h : SatisfiesCliffordCondition (frameLibrary G V hV)) : SatisfiesCliffordCondition G := by
  obtain ⟨W, hW⟩ := h
  exact ⟨composeFrames V W, fun g => by rw [← inFrame_composeFrames]; exact hW g⟩

theorem structuralUnion_of_frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V)
    (h : InStructuralUnion (frameLibrary G V hV)) : InStructuralUnion G := by
  rcases h with hp | hm | hc
  · exact Or.inl (product_of_frameLibrary G V hV hp)
  · exact Or.inr (Or.inl (monomial_of_frameLibrary G V hV hm))
  · exact Or.inr (Or.inr (clifford_of_frameLibrary G V hV hc))

theorem homogeneousRaySet_frameLibrary_eq_empty (G : GateLibrary)
    (V : UnaryFrame) (hV : AlgebraicFrame V) (h : homogeneousRaySet G = ∅) :
    homogeneousRaySet (frameLibrary G V hV) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨v, hv, _⟩
  let w := V.matrix.mulVec v
  have hw : w ≠ 0 := by
    intro hn
    apply hv.1
    have he := congrArg (V.matrixᴴ.mulVec ·) hn
    simpa only [w, Matrix.mulVec_mulVec, V.unitary.1, Matrix.one_mulVec, Matrix.mulVec_zero] using he
  have heig : CommonHomogeneousEigenray G w := by
    refine ⟨hw, fun g => ?_⟩
    obtain ⟨z, hz, hzg⟩ := hv.2 g
    refine ⟨z, hz, ?_⟩
    let n := G.arity g
    let F := tensorPower V.matrix n
    have hh : F * inFrame V (G.matrix g) = G.matrix g * F := by
      change F * (Fᴴ * G.matrix g * F) = G.matrix g * F
      rw [← mul_assoc F, ← mul_assoc F, (tensorPower_isUnitary V.unitary n).2, one_mul]
    change applyMatrix (G.matrix g) (homogeneousState w n) = z • homogeneousState w n
    rw [← applyMatrix_tensorPower_homogeneousState V.matrix v n, ← applyMatrix_mul, ← hh,
      applyMatrix_mul]
    change applyMatrix (inFrame V (G.matrix g)) (homogeneousState v n) =
      z • homogeneousState v n at hzg
    rw [hzg, applyMatrix_smul_state]
  have hm : Submodule.span ℂ ({w} : Set UnaryState) ∈ homogeneousRaySet G := ⟨w, heig, rfl⟩
  rw [h] at hm
  exact hm

/-- The actual unary representative after conjugating the library. -/
def frameUnary (V A : UnaryFrame) : UnaryFrame :=
  ⟨V.matrixᴴ * A.matrix * V.matrix,
    ((conjTranspose_isUnitary V.unitary).mul A.unitary).mul V.unitary⟩

private theorem frameUnary_adjoint_inverse (V A : UnaryFrame) :
    frameUnary (adjointFrame V) (frameUnary V A) = A := by
  apply unaryFrame_eq_of_matrix_eq
  change (V.matrixᴴ)ᴴ * (V.matrixᴴ * A.matrix * V.matrix) * V.matrixᴴ = A.matrix
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (V.matrix * V.matrixᴴ) * A.matrix * (V.matrix * V.matrixᴴ) := by noncomm_ring
    _ = _ := by rw [V.unitary.2, one_mul, mul_one]

private theorem frameUnary_inverse_adjoint (V A : UnaryFrame) :
    frameUnary V (frameUnary (adjointFrame V) A) = A := by
  simpa [adjointFrame, Matrix.conjTranspose_conjTranspose] using frameUnary_adjoint_inverse (adjointFrame V) A

private theorem nativeCharacter_frameLibrary_iff (G : GateLibrary)
    (V A : UnaryFrame) (hV : AlgebraicFrame V) (g : Fin G.size) (z : ℂ) :
    NativeCharacter (frameUnary V A) ((frameLibrary G V hV).matrix g) z ↔
      NativeCharacter A (G.matrix g) z := by
  have hT : tensorPower (frameUnary V A).matrix (G.arity g) =
      inFrame V (tensorPower A.matrix (G.arity g)) := by
    simp only [frameUnary, inFrame, tensorPower_mul, tensorPower_conjTranspose]
  have hs {n : ℕ} (X : QubitMatrix n) : inFrame V (z • X) = z • inFrame V X := by
    unfold inFrame
    rw [Matrix.mul_smul, Matrix.smul_mul]
  change conjugate (inFrame V (G.matrix g))
    (tensorPower (frameUnary V A).matrix (G.arity g)) =
    z • tensorPower (frameUnary V A).matrix (G.arity g) ↔ _
  rw [hT, ← hs]
  unfold conjugate
  rw [← inFrame_conjTranspose, ← inFrame_mul, ← inFrame_mul]
  exact (inFrame_injective V _).eq_iff

theorem exactUnarySymmetry_frameLibrary_iff (G : GateLibrary)
    (V A : UnaryFrame) (hV : AlgebraicFrame V) :
    ExactUnarySymmetry (frameLibrary G V hV) (frameUnary V A) ↔ ExactUnarySymmetry G A :=
  forall_congr' (fun g => nativeCharacter_frameLibrary_iff G V A hV g 1)

theorem projectiveUnarySymmetry_frameLibrary_iff (G : GateLibrary)
    (V A : UnaryFrame) (hV : AlgebraicFrame V) :
    ProjectiveUnarySymmetry (frameLibrary G V hV) (frameUnary V A) ↔ ProjectiveUnarySymmetry G A :=
  forall_congr' (fun g => exists_congr (fun z => and_congr_right' (nativeCharacter_frameLibrary_iff G V A hV g z)))

theorem hasExactUnaryCharacters_frameLibrary (G : GateLibrary)
    (V : UnaryFrame) (hV : AlgebraicFrame V) (h : HasExactUnaryCharacters G) :
    HasExactUnaryCharacters (frameLibrary G V hV) := by
  intro A hA
  let B := frameUnary (adjointFrame V) A
  have hEq : frameUnary V B = A := frameUnary_inverse_adjoint V A
  rw [← hEq] at hA ⊢
  exact (exactUnarySymmetry_frameLibrary_iff G V B hV).2
    (h B ((projectiveUnarySymmetry_frameLibrary_iff G V B hV).1 hA))

/-- Conjugating the whole library conjugates its actual projective
unary symmetry subgroup by the same projective element. -/
theorem H_frameLibrary (G : GateLibrary) (V : UnaryFrame) (hV : AlgebraicFrame V) :
    H (frameLibrary G V hV) =
      (H G).map (MulAut.conj (projectivize (ofFrame V))⁻¹).toMonoidHom := by
  have hQ (A : UnaryFrame) : projectivize (ofFrame (frameUnary V A)) =
      (MulAut.conj (projectivize (ofFrame V))⁻¹) (projectivize (ofFrame A)) := by
    have he : ofFrame (frameUnary V A) = (ofFrame V)⁻¹ * ofFrame A * ofFrame V := by
      apply U2.ext
      simp only [matrix_ofFrame, matrix_mul, matrix_inv, frameUnary]
    rw [he, map_mul, map_mul, map_inv]
    simp [MulAut.conj_apply]
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective scalarUnitaries x
  let A := toFrame u
  let B := frameUnary (adjointFrame V) A
  have hBA : frameUnary V B = A := frameUnary_inverse_adjoint V A
  have hAu : ofFrame A = u := ofFrame_toFrame u
  rw [← hAu]
  change projectivize (ofFrame A) ∈ H (frameLibrary G V hV) ↔
    projectivize (ofFrame A) ∈
      (H G).map (MulAut.conj (projectivize (ofFrame V))⁻¹).toMonoidHom
  rw [← hBA, frame_mem_H_iff, projectiveUnarySymmetry_frameLibrary_iff, ← frame_mem_H_iff, hQ]
  constructor
  · intro h
    exact Subgroup.mem_map_of_mem _ h
  · rintro ⟨y, hy, he⟩
    have hy' := (MulAut.conj (projectivize (ofFrame V))⁻¹).injective he
    exact hy' ▸ hy

end
end AdditiveDichotomyRebuild.NativeFrameSymmetryReflection
