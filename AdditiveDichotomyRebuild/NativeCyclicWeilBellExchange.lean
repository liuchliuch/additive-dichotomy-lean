import AdditiveDichotomyRebuild.NativeCyclicWeilGraphMatching
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesReality
import AdditiveDichotomyRebuild.NativePhysicalV4OddOrthogonalMoment

/-! The actual native Bell form acts antilinearly on the three cubic
charges. Ordinary unitary moment two rules out preserving a nonreal
charge, and perfectness removes the Bell phase on the derived core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange

open GateSemantics Matrix ProjectiveTower CommonUnaryFrame TensorFrameReflection
open UnaryCharacterExactification NativeCyclicActualGauge NativeCyclicChargeNormalizer
open NativeFiniteUnaryAlgebraicCubicFrame NativeCanonicalWeilCenter NativeCanonicalWeilTypes
open NativeBellCharacterBridge NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open BellPauliVectorization (rootTwo_ne_zero)
open DesignCommutantGenerators Representation TensorSquareReduction
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem star_matrix_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : GateSemantics.IsUnitary A) :
    GateSemantics.IsUnitary (A.map (starRingEnd ℂ)) := by
  have hAdj : (A.map (starRingEnd ℂ)).conjTranspose = A.conjTranspose.map (starRingEnd ℂ) := by
    ext i j
    rfl
  have hmapMul (M N : Matrix ι ι ℂ) :
      (M*N).map (starRingEnd ℂ)=M.map (starRingEnd ℂ)*N.map (starRingEnd ℂ) :=
    map_mul ((starRingEnd ℂ).mapMatrix) M N
  have hmapOne : (1 : Matrix ι ι ℂ).map (starRingEnd ℂ)=1 :=
    map_one ((starRingEnd ℂ).mapMatrix)
  constructor
  · rw [hAdj,←hmapMul,hA.1,hmapOne]
  · rw [hAdj,←hmapMul,hA.2,hmapOne]

private def bellTwistedCubic {G : GateLibrary} (B : NativeBellForm G) : UnaryFrame :=
  ⟨B.frame.matrix * canonicalCubicUnary.map (starRingEnd ℂ) * B.frame.matrix.conjTranspose,
    (B.frame.unitary.mul (star_matrix_isUnitary canonicalCubicUnary_unitary)).mul
      (conjTranspose_isUnitary B.frame.unitary)⟩

private theorem tensorPower_star_matrix (D : UnaryMatrix) (n : ℕ) :
    (tensorPower D n).map (starRingEnd ℂ) = tensorPower (D.map (starRingEnd ℂ)) n := by
  ext i j
  exact map_prod (starRingEnd ℂ) _ _

/-- The conjugate-linear change of coordinates on the actual matrix units. -/
def bellOnUnits {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) : AmbientGroup n →* AmbientGroup n :=
  (MulAut.conj (collectiveUnit B.frame.matrix n B.frame.unitary)).toMonoidHom.comp
    (Units.map ((starRingEnd ℂ).mapMatrix).toMonoidHom)

private theorem bellOnUnits_val {G : GateLibrary} (B : NativeBellForm G) {n : ℕ} (U : AmbientGroup n) :
    (bellOnUnits B n U).val = tensorPower B.frame.matrix n * U.val.map (starRingEnd ℂ) *
      (tensorPower B.frame.matrix n).conjTranspose := rfl

private theorem bellOnUnits_collective_cubic {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    (bellOnUnits B n (cubicChargeUnit n)).val = tensorPower (bellTwistedCubic B).matrix n := by
  rw [bellOnUnits_val]
  change tensorPower B.frame.matrix n * (tensorPower canonicalCubicUnary n).map (starRingEnd ℂ) *
    (tensorPower B.frame.matrix n).conjTranspose = _
  rw [tensorPower_star_matrix]
  change _ = tensorPower (_ * _ * _) n
  rw [tensorPower_mul,tensorPower_mul,tensorPower_conjTranspose]

private theorem bell_covariance_conjugation {ι : Type} [Fintype ι] [DecidableEq ι]
    (U C : Matrix ι ι ℂ) (hU : GateSemantics.IsUnitary U) (hC : GateSemantics.IsUnitary C)
    (c : ℂ) (hc : c ≠ 0) (h : U*C*U.transpose = c • C) :
    C * U.map (starRingEnd ℂ) * C.conjTranspose = c⁻¹ • U := by
  have ht : U.transpose * U.map (starRingEnd ℂ) = 1 := by
    have h := congrArg Matrix.transpose hU.1
    have hstar : U.conjTranspose.transpose=U.map (starRingEnd ℂ) := by
      ext i j
      rfl
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,hstar] using h
  have he : U*C = c • (C * U.map (starRingEnd ℂ)) := by
    calc
      _ = (U*C*U.transpose)*U.map (starRingEnd ℂ) := by rw [mul_assoc,ht,mul_one]
      _ = _ := by rw [h,smul_mul_assoc]
  apply (smul_right_injective (Matrix ι ι ℂ) hc)
  change c • (C * U.map (starRingEnd ℂ) * C.conjTranspose) = c • (c⁻¹ • U)
  rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  calc
    _ = (U*C)*C.conjTranspose := by rw [he,smul_mul_assoc]
    _ = U := by rw [mul_assoc,hC.2,mul_one]

private theorem bellTwistedCubic_commutes {G : GateLibrary} (B : NativeBellForm G)
    (h : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    ∀ g, Commute (G.matrix g) (tensorPower (bellTwistedCubic B).matrix (G.arity g)) := by
  intro g
  let n := G.arity g
  let U := toMatrixUnit (G.matrix g) (G.unitary g)
  have h0 : Commute U (cubicChargeUnit n) := Units.ext (h g).eq
  have h1 := congrArg Units.val ((h0.map (bellOnUnits B n)).eq)
  change (bellOnUnits B n U).val * (bellOnUnits B n (cubicChargeUnit n)).val =
    (bellOnUnits B n (cubicChargeUnit n)).val * (bellOnUnits B n U).val at h1
  have hU : (bellOnUnits B n U).val = (nativeMultiplier B g)⁻¹ • G.matrix g := by
    rw [bellOnUnits_val]
    exact bell_covariance_conjugation _ _ (G.unitary g) (tensorPower_isUnitary B.frame.unitary n)
      _ (nativeMultiplier_ne_zero B g) (nativeMultiplier_equation B g)
  rw [hU,bellOnUnits_collective_cubic,smul_mul_assoc,mul_smul_comm] at h1
  exact smul_right_injective (QubitMatrix n) (inv_ne_zero (nativeMultiplier_ne_zero B g)) h1

private theorem bellTwistedCubic_trace {G : GateLibrary} (B : NativeBellForm G) :
    (bellTwistedCubic B).matrix.trace = -1 := by
  change Matrix.trace ((B.frame.matrix * canonicalCubicUnary.map (starRingEnd ℂ)) *
    B.frame.matrix.conjTranspose) = _
  rw [Matrix.trace_mul_comm,←mul_assoc,B.frame.unitary.1,one_mul]
  have ht : Matrix.trace (canonicalCubicUnary.map (starRingEnd ℂ)) =
      star (Matrix.trace canonicalCubicUnary) := (map_sum (starRingEnd ℂ) _ _).symm
  rw [ht,canonicalCubicUnary_trace]
  simp

private theorem bellTwistedCubic_cube {G : GateLibrary} (B : NativeBellForm G) :
    (bellTwistedCubic B).matrix ^ 3 = 1 := by
  let V := B.frame.matrix
  let X := canonicalCubicUnary.map (starRingEnd ℂ)
  have hMul (A C : UnaryMatrix) : (V*A*V.conjTranspose)*(V*C*V.conjTranspose) =
      V*(A*C)*V.conjTranspose := by
    calc
      _ = (V*A)*(V.conjTranspose*V)*C*V.conjTranspose := by simp only [mul_assoc]
      _ = _ := by rw [B.frame.unitary.1,mul_one,mul_assoc V A C]
  have hCube : X^3 = 1 := by
    change ((starRingEnd ℂ).mapMatrix canonicalCubicUnary)^3 = 1
    rw [← map_pow,canonicalCubicUnary_cube,map_one]
  change (V*X*V.conjTranspose)^3 = 1
  rw [pow_succ,pow_two,hMul,hMul,← pow_two X,← pow_succ,hCube,mul_one,B.frame.unitary.2]

private theorem canonicalCubic_trace_square : (canonicalCubicUnary^2).trace = (-1:ℂ) := by
  have he : canonicalCubicUnary^2 = canonicalCubicUnaryᴴ := by
    calc
      _ = (canonicalCubicUnary^2*canonicalCubicUnary)*canonicalCubicUnaryᴴ := by
        rw [mul_assoc,canonicalCubicUnary_unitary.2,mul_one]
      _ = _ := by rw [←pow_succ,canonicalCubicUnary_cube,one_mul]
  rw [he,Matrix.trace_conjTranspose,canonicalCubicUnary_trace]
  simp

/-- A Bell form of the actual framed tower conjugates the cubic generator
exactly to one of the two nontrivial cubic powers. -/
theorem bellTwistedCubic_eq_or_eq_sq {G : GateLibrary} (B : NativeBellForm G)
    (hH : FramedCyclic G)
    (h : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g))) :
    (bellTwistedCubic B).matrix = canonicalCubicUnary ∨
      (bellTwistedCubic B).matrix = canonicalCubicUnary^2 := by
  classical
  let D := UnarySymmetryGroups.ofFrame canonicalCubicFrame
  let T := UnarySymmetryGroups.ofFrame (bellTwistedCubic B)
  let p := UnarySymmetryGroups.projectivize D
  have hT : UnarySymmetryGroups.projectivize T ∈ UnarySymmetryGroups.H G := by
    apply (UnarySymmetryGroups.frame_mem_H_iff G _).mpr
    apply exactUnarySymmetry_projective
    intro g
    have hComm := bellTwistedCubic_commutes B h g
    change G.matrix g * tensorPower (bellTwistedCubic B).matrix (G.arity g) * (G.matrix g).conjTranspose =
      (1:ℂ) • tensorPower (bellTwistedCubic B).matrix (G.arity g)
    rw [hComm.eq,mul_assoc,(G.unitary g).2,mul_one,one_smul]
  have hD : D^3 = 1 := by
    apply UnarySymmetryGroups.U2.ext
    simpa only [pow_succ,pow_zero,UnarySymmetryGroups.matrix_mul,UnarySymmetryGroups.matrix_one,one_mul,
      D,canonicalCubicFrame,UnarySymmetryGroups.matrix_ofFrame] using canonicalCubicUnary_cube
  have hp : p^3 = 1 := by rw [←map_pow,hD,map_one]
  have hpOrder : IsOfFinOrder p := isOfFinOrder_iff_pow_eq_one.mpr ⟨3,by decide,hp⟩
  change UnarySymmetryGroups.H G = Subgroup.closure ({p} : Set UnarySymmetryGroups.PU2) at hH
  rw [hH,←Subgroup.zpowers_eq_closure,hpOrder.mem_zpowers_iff_mem_range_orderOf] at hT
  obtain ⟨j,hj,hproj⟩ := Finset.mem_image.mp hT
  have hj3 : j < 3 := (Finset.mem_range.mp hj).trans_le (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hp))
  have hproj' : UnarySymmetryGroups.projectivize (D^j) = UnarySymmetryGroups.projectivize T := by
    simpa only [map_pow] using hproj
  obtain ⟨z,_,hz⟩ := (UnarySymmetryGroups.projectivize_eq_iff (D^j) T).mp hproj'
  have hmatrix (r : ℕ) : UnarySymmetryGroups.matrix (D^r) = canonicalCubicUnary^r := by
    induction r with
    | zero => simp [UnarySymmetryGroups.matrix_one]
    | succ r ih => rw [pow_succ,UnarySymmetryGroups.matrix_mul,ih,pow_succ]; rfl
  rw [hmatrix] at hz
  change (bellTwistedCubic B).matrix = z • canonicalCubicUnary^j at hz
  have ht := bellTwistedCubic_trace B
  have hc := bellTwistedCubic_cube B
  interval_cases j
  · rw [pow_zero] at hz
    have ht1 : Matrix.trace (1 : UnaryMatrix) = 2 := by simp [Bit]
    rw [hz,Matrix.trace_smul,ht1,smul_eq_mul] at ht
    have hz' : z = -1/2 := by linear_combination ht/2
    rw [hz,smul_pow,one_pow,hz'] at hc
    have hb := congrFun (congrFun hc (0:Bit)) (0:Bit)
    norm_num [Matrix.one_apply] at hb
  · rw [pow_one] at hz
    rw [hz,Matrix.trace_smul,canonicalCubicUnary_trace,smul_eq_mul] at ht
    have hz' : z = 1 := by linear_combination -ht
    exact Or.inl (by simpa only [hz',one_smul] using hz)
  · rw [hz,Matrix.trace_smul,canonicalCubic_trace_square,smul_eq_mul] at ht
    have hz' : z = 1 := by linear_combination -ht
    exact Or.inr (by simpa only [hz',one_smul] using hz)

private def conjugateFunctions (ι : Type) : (ι → ℂ) ≃ₛₗ[starRingEnd ℂ] (ι → ℂ) where
  toFun x i := star (x i)
  invFun x i := star (x i)
  left_inv x := funext fun _ => star_star _
  right_inv x := funext fun _ => star_star _
  map_add' x y := funext fun _ => map_add (starRingEnd ℂ) _ _
  map_smul' c x := funext fun _ => map_mul (starRingEnd ℂ) _ _

private theorem conjugateFunctions_mulVec {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    conjugateFunctions ι (M.mulVec x) = (M.map (starRingEnd ℂ)).mulVec (conjugateFunctions ι x) := by
  ext i
  change (starRingEnd ℂ) (∑ j, M i j * x j) =
    ∑ j, (starRingEnd ℂ) (M i j) * (starRingEnd ℂ) (x j)
  simp only [map_sum,map_mul]

/-- The antilinear map of the original physical qubit space constructed
from the actual native Bell tensor. -/
def bellAntiLinearEquiv {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    State n ≃ₛₗ[starRingEnd ℂ] State n :=
  (conjugateFunctions (Bits n)).trans (Matrix.GeneralLinearGroup.toLin
    (collectiveUnit B.frame.matrix n B.frame.unitary)).toLinearEquiv

private theorem bellAntiLinearEquiv_apply {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) (x : State n) :
    bellAntiLinearEquiv B n x = (tensorPower B.frame.matrix n).mulVec (conjugateFunctions (Bits n) x) := rfl

private theorem bellAntiLinear_covariance {G : GateLibrary} (B : NativeBellForm G) {n : ℕ}
    (U : AmbientGroup n) (x : State n) :
    bellAntiLinearEquiv B n (U.val.mulVec x) = (bellOnUnits B n U).val.mulVec (bellAntiLinearEquiv B n x) := by
  rw [bellAntiLinearEquiv_apply,bellAntiLinearEquiv_apply,bellOnUnits_val,conjugateFunctions_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have hC : (tensorPower B.frame.matrix n).conjTranspose * tensorPower B.frame.matrix n = 1 :=
    (tensorPower_isUnitary B.frame.unitary n).1
  simp only [mul_assoc,hC,mul_one]

private theorem widthBell_covariance_matrix {G : GateLibrary} (he : HasExactUnaryCharacters G)
    (B : NativeBellForm G) {n : ℕ} (u : widthGroup G n) :
    u.val.val * tensorPower B.frame.matrix n * u.val.val.transpose =
      (widthCharacter he B n u : ℂ) • tensorPower B.frame.matrix n := by
  have h := widthCharacter_equation he B B n u
  rw [bellVector_eq,Matrix.mulVec_smul,tensorSquareMatrix_mulVec_vec,smul_comm] at h
  have h' := smul_right_injective ((Bits n × Bits n) → ℂ)
    (pow_ne_zero n (inv_ne_zero rootTwo_ne_zero)) h
  ext i j
  exact congrFun h' (i,j)

theorem bellAntiLinear_width_covariance {G : GateLibrary} (he : HasExactUnaryCharacters G)
    (B : NativeBellForm G) {n : ℕ} (u : widthGroup G n) (x : State n) :
    u.val.val.mulVec (bellAntiLinearEquiv B n x) =
      (widthCharacter he B n u : ℂ) • bellAntiLinearEquiv B n (u.val.val.mulVec x) := by
  rw [bellAntiLinear_covariance]
  have hC := bell_covariance_conjugation u.val.val (tensorPower B.frame.matrix n)
    (widthGroup_isUnitary u.property) (tensorPower_isUnitary B.frame.unitary n)
    (widthCharacter he B n u : ℂ) (widthCharacter he B n u).ne_zero (widthBell_covariance_matrix he B u)
  rw [bellOnUnits_val,hC,Matrix.smul_mulVec,smul_smul,mul_inv_cancel₀ (widthCharacter he B n u).ne_zero,one_smul]

theorem cubic_conj_eq_square {ζ : ℂ} (hζ : ζ^3 = 1) : star ζ = ζ^2 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ (by decide : (3:ℕ) ≠ 0)
  have he : ζ*ζ^2 = 1 := (pow_succ' ζ 2).symm.trans hζ
  have hζ₀ : ζ ≠ 0 := fun hz => by rw [hz] at hζ; norm_num at hζ
  rw [Complex.star_def,←Complex.inv_eq_conj hn]
  calc
    ζ⁻¹ = ζ⁻¹*(ζ*ζ^2) := by rw [he,mul_one]
    _ = ζ^2 := by rw [←mul_assoc,inv_mul_cancel₀ hζ₀,one_mul]

private theorem bellAntiLinear_mem_same_charge_of_square {G : GateLibrary} (B : NativeBellForm G)
    (hs : (bellTwistedCubic B).matrix = canonicalCubicUnary^2)
    {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (x : cubicChargeEigenspace n ζ) :
    bellAntiLinearEquiv B n x.val ∈ cubicChargeEigenspace n ζ := by
  let D := collectiveOperator canonicalCubicUnary n
  let J := bellAntiLinearEquiv B n
  have hD : D^3 = 1 := by
    change collectiveOperator canonicalCubicUnary n ^ 3 = 1
    rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  have h₂ : (D^2) (J x.val) = star ζ • J x.val := by
    have h := bellAntiLinear_covariance B (cubicChargeUnit n) x.val
    rw [bellOnUnits_collective_cubic,hs] at h
    change J (D x.val) = (collectiveOperator (canonicalCubicUnary^2) n) (J x.val) at h
    rw [←collectiveOperator_pow,Module.End.mem_eigenspace_iff.mp x.property,map_smulₛₗ] at h
    exact h.symm
  have h₄ : (D^2)^2 = D := by rw [←pow_mul,show 2*2 = (3:ℕ)+1 by decide,pow_succ,hD,one_mul]
  apply Module.End.mem_eigenspace_iff.mpr
  change D (J x.val) = ζ • J x.val
  rw [←h₄,pow_two,Module.End.mul_apply,h₂,map_smul,h₂,smul_smul,cubic_conj_eq_square hζ,
    ←pow_two,←pow_mul,show 2*2 = (3:ℕ)+1 by decide,pow_succ,hζ,one_mul]

/-- A nonzero antilinear covariant map on a unitary multiplicity forces
an actual form tensor and hence excludes fourth moment two. -/
theorem fourthMoment_ne_two_of_antilinear_covariance {Γ ι : Type} [Group Γ] [Fintype Γ]
    [Fintype ι] [DecidableEq ι] (σ : Γ →* Matrix.unitaryGroup ι ℂ)
    (ξ : Γ →* ℂˣ) (hd : 3 ≤ Fintype.card ι)
    (J : (ι → ℂ) →ₛₗ[starRingEnd ℂ] (ι → ℂ)) (hJ : J ≠ 0)
    (hCov : ∀ g x, (σ g).val.mulVec (J x) = (ξ g:ℂ) • J ((σ g).val.mulVec x)) :
    FiniteMoment.fourthMoment (fun g => (σ g).val) ≠ 2 := by
  let C := conjugateFunctions ι
  let L : Module.End ℂ (ι → ℂ) :=
    { toFun := fun x => J (C x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c x => by
        rw [map_smulₛₗ,map_smulₛₗ]
        exact congrArg (fun z : ℂ => z • J (C x)) (star_star c) }
  let T := (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)).symm L
  have hTJ (x : ι → ℂ) : T.mulVec (C x) = J x := by
    have h := congrArg (fun A : Module.End ℂ (ι → ℂ) => A (C x))
      ((Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)).apply_symm_apply L)
    change T.mulVec (C x) = J (C (C x)) at h
    have hx : C (C x) = x := C.left_inv x
    rwa [hx] at h
  have hT₀ : T ≠ 0 := by
    intro ht
    apply hJ
    ext x i
    simp only [ht,zero_mulVec] at hTJ
    exact (congrFun (hTJ x) i).symm
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ := by
    intro g
    let A := (σ g).val
    have he : A*T = (ξ g:ℂ) • (T*A.map (starRingEnd ℂ)) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := C.surjective y
      change (A*T).mulVec (C x) = ((ξ g:ℂ) • (T*A.map (starRingEnd ℂ))).mulVec (C x)
      rw [←Matrix.mulVec_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,
        ←conjugateFunctions_mulVec,hTJ,hTJ]
      exact hCov g x
    have ht : A.map (starRingEnd ℂ)*A.transpose = 1 := by
      have hunitary : A*A.conjTranspose=1 := (Unitary.mem_iff.mp (σ g).property).2
      have h := congrArg Matrix.transpose hunitary
      have hstar : A.conjTranspose.transpose=A.map (starRingEnd ℂ) := by
        ext i j
        rfl
      simpa only [Matrix.transpose_mul,Matrix.transpose_one,hstar] using h
    change A*T*A.transpose = (ξ g:ℂ) • T
    rw [he,smul_mul_assoc,mul_assoc,ht,mul_one]
  intro hM
  have h₃ := NativePhysicalV4Sector.fourthMoment_three_of_nonzero_tensor σ ξ hd hT hT₀ (Or.inl hM)
  rw [hM] at h₃
  norm_num at h₃

/-- A literal unitary-moment charge determines how the actual Bell
antiunitary acts on the unary cubic generator. -/
theorem bellTwistedCubic_eq_of_moment_two {G : GateLibrary} (he : HasExactUnaryCharacters G)
    (B : NativeBellForm G) (hH : FramedCyclic G)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {n : ℕ} [Fintype (widthGroup G n)] {ζ : ℂ} (hζ : ζ^3 = 1)
    (hQ : ∀ g : widthGroup G n, Commute (cubicChargeUnit n) g.val)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 3 ≤ Fintype.card ι)
    (A : widthGroup G n →* Matrix.unitaryGroup ι ℂ)
    (E : Representation.Equiv (actualCubicChargeAction (widthGroup G n).subtype hQ ζ)
      (MultiplicityBellForms.representation A))
    (hM : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    (bellTwistedCubic B).matrix = canonicalCubicUnary := by
  rcases bellTwistedCubic_eq_or_eq_sq B hH symmetry with h | h
  · exact h
  exfalso
  let V := cubicChargeEigenspace n ζ
  let ρ := actualCubicChargeAction (widthGroup G n).subtype hQ ζ
  let J := bellAntiLinearEquiv B n
  let ξ := widthCharacter he B n
  let J₀ : V →ₛₗ[starRingEnd ℂ] V :=
    { toFun := fun x => ⟨J x.val,bellAntiLinear_mem_same_charge_of_square B h hζ x⟩
      map_add' := fun x y => Subtype.ext (map_add J _ _)
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ J _ _) }
  have hJ₀ (g : widthGroup G n) (x : V) : ρ g (J₀ x) = (ξ g:ℂ) • J₀ (ρ g x) := by
    apply Subtype.ext
    exact bellAntiLinear_width_covariance he B g x.val
  let e := E.toLinearEquiv
  let J₁ : (ι → ℂ) →ₛₗ[starRingEnd ℂ] (ι → ℂ) :=
    { toFun := fun x => e (J₀ (e.symm x))
      map_add' := fun x y => by rw [map_add,map_add,map_add]
      map_smul' := fun a x => by rw [map_smul,map_smulₛₗ,map_smul] }
  have hInjective : Function.Injective J₁ := by
    intro x y hxy
    apply e.symm.injective
    apply Subtype.ext
    apply J.injective
    exact congrArg Subtype.val (e.injective hxy)
  have hn : J₁ ≠ 0 := by
    intro hz
    letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hv⟩ := exists_ne (0 : ι → ℂ)
    apply hv
    apply hInjective
    rw [hz,LinearMap.zero_apply,LinearMap.zero_apply]
  have hE (g : widthGroup G n) (x : V) : e (ρ g x) = (A g).val.mulVec (e x) :=
    LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) x
  have hCov (g : widthGroup G n) (x : ι → ℂ) :
      (A g).val.mulVec (J₁ x) = (ξ g:ℂ) • J₁ ((A g).val.mulVec x) := by
    obtain ⟨y,rfl⟩ := e.surjective x
    change (A g).val.mulVec (e (J₀ (e.symm (e y)))) =
      (ξ g:ℂ) • e (J₀ (e.symm ((A g).val.mulVec (e y))))
    rw [e.symm_apply_apply,←hE g (J₀ y),hJ₀,map_smul,←hE g y,e.symm_apply_apply]
  exact fourthMoment_ne_two_of_antilinear_covariance A ξ hd J₁ hn hCov hM

private theorem bellAntiLinear_commutes_cubic {G : GateLibrary} (B : NativeBellForm G)
    (hB : (bellTwistedCubic B).matrix = canonicalCubicUnary) (n : ℕ) (x : State n) :
    bellAntiLinearEquiv B n (collectiveOperator canonicalCubicUnary n x) =
      collectiveOperator canonicalCubicUnary n (bellAntiLinearEquiv B n x) := by
  have h := bellAntiLinear_covariance B (cubicChargeUnit n) x
  rw [bellOnUnits_collective_cubic,hB] at h
  exact h

/-- The actual Bell action identifies the conjugate cubic eigenspaces. -/
def bellChargeSemilinearEquiv {G : GateLibrary} (B : NativeBellForm G)
    (hB : (bellTwistedCubic B).matrix = canonicalCubicUnary) (n : ℕ) (ζ : ℂ) :
    cubicChargeEigenspace n ζ ≃ₛₗ[starRingEnd ℂ] cubicChargeEigenspace n (star ζ) := by
  let J := bellAntiLinearEquiv B n
  let D := collectiveOperator canonicalCubicUnary n
  have hc (v : State n) : J (D v) = D (J v) := bellAntiLinear_commutes_cubic B hB n v
  have hci (v : State n) : J.symm (D v) = D (J.symm v) := by
    apply J.injective
    rw [J.apply_symm_apply,hc,J.apply_symm_apply]
  refine
    { toFun := fun x => ⟨J x.val,Module.End.mem_eigenspace_iff.mpr ?_⟩
      invFun := fun y => ⟨J.symm y.val,Module.End.mem_eigenspace_iff.mpr ?_⟩
      left_inv := fun x => Subtype.ext (J.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (J.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add J _ _)
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ J _ _) }
  · change D (J x.val) = star ζ • J x.val
    rw [←hc,Module.End.mem_eigenspace_iff.mp x.property,map_smulₛₗ] <;> rfl
  · change D (J.symm y.val) = ζ • J.symm y.val
    rw [←hci,Module.End.mem_eigenspace_iff.mp y.property,map_smulₛₗ,starRingEnd_apply,star_star]

/-- The Bell covariance character restricts trivially to an actual
perfect width subgroup, so the conjugate charge map is equivariant. -/
theorem bellChargeSemilinearEquiv_intertwines_core {G : GateLibrary}
    (he : HasExactUnaryCharacters G) (B : NativeBellForm G)
    (hB : (bellTwistedCubic B).matrix = canonicalCubicUnary)
    {Γ : Type} [Group Γ] [Group.IsPerfect Γ] {n : ℕ} (u : Γ →* widthGroup G n)
    (hQ : ∀ g, Commute (cubicChargeUnit n) ((widthGroup G n).subtype (u g)))
    (ζ : ℂ) (g : Γ) (x : cubicChargeEigenspace n ζ) :
    bellChargeSemilinearEquiv B hB n ζ
      (actualCubicChargeAction ((widthGroup G n).subtype.comp u) hQ ζ g x) =
    actualCubicChargeAction ((widthGroup G n).subtype.comp u) hQ (star ζ) g
      (bellChargeSemilinearEquiv B hB n ζ x) := by
  let f := (widthCharacter he B n).comp u
  have hg : g ∈ commutator Γ := by rw [Group.IsPerfect.commutator_eq_top]; trivial
  have hχ : widthCharacter he B n (u g) = 1 :=
    MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f hg)
  apply Subtype.ext
  change bellAntiLinearEquiv B n ((u g).val.val.mulVec x.val) =
    (u g).val.val.mulVec (bellAntiLinearEquiv B n x.val)
  simpa only [hχ,Units.val_one,one_smul] using (bellAntiLinear_width_covariance he B (u g) x.val).symm

end
end AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange
