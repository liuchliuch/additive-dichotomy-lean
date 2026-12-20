import AdditiveDichotomyRebuild.BellNativeFormEquation
import AdditiveDichotomyRebuild.FiniteTowerPreparation
import AdditiveDichotomyRebuild.MultiplicitySliceCompression
import AdditiveDichotomyRebuild.ReplicaTensorEquations

/-!
# Common Bell characters of the actual prepared native tower

The native input consists only of unitary unary matrices whose actual
Bell projectors solve the native tensor equations. Their form equations,
ratio characters, common multipliers, ordered-placement compatibility,
and actual width-group character are derived, not supplied as hypotheses.
-/
namespace AdditiveDichotomyRebuild.NativeBellCharacterBridge

open GateSemantics TensorFrameReflection UnaryCharacterExactification
open NativePhaseReflection ProjectiveTower TensorSquareReduction
open BellNativeFormEquation BellFormTransport
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Actual native Bell projector solutions, with no character field. -/
structure NativeBellForm (G : GateLibrary) where
  frame : UnaryFrame
  projector_commutes : ∀ g,
    siteNative (G.matrix g) *
        BellProjectorTangentCore.tensorPower (formProjector frame.matrix) (G.arity g) =
      BellProjectorTangentCore.tensorPower (formProjector frame.matrix) (G.arity g) *
        siteNative (G.matrix g)

theorem native_form_exists {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) :
    ∃ β : ℂ, β ≠ 0 ∧
      G.matrix g * GateSemantics.tensorPower B.frame.matrix (G.arity g) *
        (G.matrix g).transpose = β • GateSemantics.tensorPower B.frame.matrix (G.arity g) := by
  obtain ⟨β, hβ⟩ := native_form_equation_of_bell_projector (G.matrix g) B.frame.matrix
    B.frame.unitary.1 (B.projector_commutes g)
  exact ⟨β, native_form_character_ne_zero (G.matrix g) B.frame.matrix β
    (G.unitary g).1 B.frame.unitary.1 hβ, hβ⟩

def nativeMultiplier {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) : ℂ :=
  Classical.choose (native_form_exists B g)

theorem nativeMultiplier_ne_zero {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) :
    nativeMultiplier B g ≠ 0 := (Classical.choose_spec (native_form_exists B g)).1

theorem nativeMultiplier_equation {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) :
    G.matrix g * GateSemantics.tensorPower B.frame.matrix (G.arity g) *
      (G.matrix g).transpose =
        nativeMultiplier B g • GateSemantics.tensorPower B.frame.matrix (G.arity g) :=
  (Classical.choose_spec (native_form_exists B g)).2

/-- The ratio covariance is computed before invoking H=K. -/
theorem form_ratio_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V W : Matrix ι ι ℂ) (hU : IsUnitary U) (β γ : ℂ)
    (hV : U * V * U.transpose = β • V)
    (hW : U * W * U.transpose = γ • W) :
    conjugate U (V * W.conjTranspose) = (β * star γ) • (V * W.conjTranspose) := by
  have hu : U.transpose * U.transpose.conjTranspose = 1 := by
    have h := congrArg Matrix.transpose hU.1
    have ht : U.conjTranspose.transpose = U.transpose.conjTranspose := by ext i j; rfl
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, ht] using h
  calc
    conjugate U (V * W.conjTranspose) =
        (U * V * U.transpose) * (U * W * U.transpose).conjTranspose := by
      simp only [conjugate, Matrix.conjTranspose_mul, mul_assoc]
      rw [← mul_assoc U.transpose, hu]
      simp
    _ = _ := by rw [hV, hW, Matrix.conjTranspose_smul, smul_mul_smul_comm]

def ratioFrame {G : GateLibrary} (B C : NativeBellForm G) : UnaryFrame :=
  ⟨B.frame.matrix * C.frame.matrix.conjTranspose,
    B.frame.unitary.mul (conjTranspose_isUnitary C.frame.unitary)⟩

theorem native_ratio_character {G : GateLibrary} (B C : NativeBellForm G) (g : Fin G.size) :
    NativeCharacter (ratioFrame B C) (G.matrix g)
      (nativeMultiplier B g * star (nativeMultiplier C g)) := by
  change conjugate (G.matrix g)
    (GateSemantics.tensorPower (B.frame.matrix * C.frame.matrix.conjTranspose) (G.arity g)) = _
  change conjugate (G.matrix g)
    (GateSemantics.tensorPower (B.frame.matrix * C.frame.matrix.conjTranspose) (G.arity g)) =
      _ • GateSemantics.tensorPower (B.frame.matrix * C.frame.matrix.conjTranspose) (G.arity g)
  rw [tensorPower_mul, tensorPower_conjTranspose]
  exact form_ratio_covariance _ _ _ (G.unitary g) _ _
    (nativeMultiplier_equation B g) (nativeMultiplier_equation C g)

/-- This is genuine membership in the native projective unary symmetry set. -/
theorem ratio_projectiveUnarySymmetry {G : GateLibrary} (B C : NativeBellForm G) :
    ProjectiveUnarySymmetry G (ratioFrame B C) := by
  intro g
  exact ⟨_, mul_ne_zero (nativeMultiplier_ne_zero B g)
    (star_ne_zero.mpr (nativeMultiplier_ne_zero C g)), native_ratio_character B C g⟩

theorem nativeMultiplier_mul_star {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) :
    nativeMultiplier B g * star (nativeMultiplier B g) = 1 := by
  have h := native_ratio_character B B g
  have hratio : (ratioFrame B B).matrix = 1 := B.frame.unitary.2
  change conjugate (G.matrix g) (GateSemantics.tensorPower (ratioFrame B B).matrix _) =
    _ • GateSemantics.tensorPower (ratioFrame B B).matrix _ at h
  rw [hratio, tensorPower_one, conjugate_one (G.unitary g)] at h
  exact scalarIdentity_injective (h.symm.trans (one_smul ℂ _).symm)

/-- H=K is applied to the DERIVED ratio symmetry, never to an assumed
common-character Bell family. -/
theorem nativeMultiplier_eq_of_exact {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (B C : NativeBellForm G) (g : Fin G.size) :
    nativeMultiplier B g = nativeMultiplier C g := by
  have he := hexact (ratioFrame B C) (ratio_projectiveUnarySymmetry B C)
  have hratio : nativeMultiplier B g * star (nativeMultiplier C g) = 1 :=
    nativeCharacter_unique (ratioFrame B C) (G.matrix g) (native_ratio_character B C g) (he g)
  exact mul_right_cancel₀ (star_ne_zero.mpr (nativeMultiplier_ne_zero C g))
    (hratio.trans (nativeMultiplier_mul_star C g).symm)

/-- The source's literal quotient expression, without assuming a unit phase. -/
theorem native_ratio_character_div {G : GateLibrary} (B C : NativeBellForm G) (g : Fin G.size) :
    NativeCharacter (ratioFrame B C) (G.matrix g)
      (nativeMultiplier B g / nativeMultiplier C g) := by
  have hs : star (nativeMultiplier C g) = (nativeMultiplier C g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (nativeMultiplier_mul_star C g)
  simpa only [div_eq_mul_inv, hs] using native_ratio_character B C g


open ReplicaTensorEquations
open TensorMonomialReflection
open BellProjectorTangentCore (pair tensorVector)
open BellPauliVectorization (rootTwo)

/-- Explicit original site-major to replica-major bit coordinates. -/
def bellPairWordEquiv (n : ℕ) : SiteBits n 2 ≃ Bits n × Bits n where
  toFun w := (fun i => w i 0, fun i => w i 1)
  invFun w := fun i => ![w.1 i, w.2 i]
  left_inv w := by funext i a; fin_cases a <;> rfl
  right_inv w := rfl

def bellPairMatrixEquiv (n : ℕ) : SiteMatrix n 2 ≃ₗ[ℂ]
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  Matrix.reindexLinearEquiv ℂ ℂ (bellPairWordEquiv n) (bellPairWordEquiv n)

theorem bellPairMatrixEquiv_mul (n : ℕ) (X Y : SiteMatrix n 2) :
    bellPairMatrixEquiv n (X * Y) = bellPairMatrixEquiv n X * bellPairMatrixEquiv n Y :=
  TensorFrameReflection.reindex_mul _ _ _ _ _

theorem bellPairMatrixEquiv_replicated (n : ℕ) (U : QubitMatrix n) :
    bellPairMatrixEquiv n (replicated 2 U) = U ⊗ₖ U := by
  ext y x
  change (∏ a : Fin 2, U (fun i => ![y.1 i, y.2 i] a)
    (fun i => ![x.1 i, x.2 i] a)) = U y.1 x.1 * U y.2 x.2
  simp [Fin.prod_univ_two]

theorem bellPair_commutation_iff (G : GateLibrary) (n : ℕ) (X : SiteMatrix n 2) :
    CommutesWithReplicatedWidthGroup G n 2 X ↔
      ∀ u : widthGroup G n,
        ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n)) * bellPairMatrixEquiv n X =
          bellPairMatrixEquiv n X * ((u.val : QubitMatrix n) ⊗ₖ (u.val : QubitMatrix n)) := by
  rw [commutesWithReplicatedWidthGroup_iff]
  constructor
  · intro h u
    have he := congrArg (bellPairMatrixEquiv n) (h u.val u.property)
    simpa only [bellPairMatrixEquiv_mul, bellPairMatrixEquiv_replicated] using he
  · intro h u hu
    apply (bellPairMatrixEquiv n).injective
    simpa only [bellPairMatrixEquiv_mul, bellPairMatrixEquiv_replicated] using h ⟨u, hu⟩

/-- The source's normalized tensor Bell vector in literal replica coordinates. -/
def bellVector {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    (Bits n × Bits n) → ℂ :=
  fun p => ∏ i : Fin n, formVector B.frame.matrix (p.1 i, p.2 i)

theorem bellVector_eq {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    bellVector B n = rootTwo⁻¹ ^ n • DesignCommutantGenerators.vec
      (GateSemantics.tensorPower B.frame.matrix n) := by
  funext p
  simp [bellVector, formVector, BellPauliVectorization.vec,
    DesignCommutantGenerators.vec, GateSemantics.tensorPower,
    Finset.prod_mul_distrib]

theorem bellVector_normalized {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    pair (bellVector B n) (bellVector B n) = 1 := by
  have h := pair_tensorVector (formVector B.frame.matrix) n
  rw [formVector_normalized B.frame.matrix B.frame.unitary.1, one_pow] at h
  calc
    _ = pair (tensorVector (formVector B.frame.matrix) n)
        (tensorVector (formVector B.frame.matrix) n) := by
      exact ((siteSplit n).sum_comp
        (fun p => star (bellVector B n p) * bellVector B n p)).symm
    _ = 1 := h

theorem bellVector_ne_zero {G : GateLibrary} (B : NativeBellForm G) (n : ℕ) :
    bellVector B n ≠ 0 := by
  intro h
  have he := bellVector_normalized B n
  simp [h, pair] at he

theorem native_bellVector_equation {G : GateLibrary} (B : NativeBellForm G) (g : Fin G.size) :
    (DesignCommutantGenerators.tensorSquareMatrix (G.matrix g)).mulVec
      (bellVector B (G.arity g)) = nativeMultiplier B g • bellVector B (G.arity g) := by
  rw [bellVector_eq, Matrix.mulVec_smul,
    DesignCommutantGenerators.tensorSquareMatrix_mulVec_vec, nativeMultiplier_equation]
  change (rootTwo⁻¹ ^ G.arity g) •
    (nativeMultiplier B g • DesignCommutantGenerators.vec
      (GateSemantics.tensorPower B.frame.matrix (G.arity g))) =
      nativeMultiplier B g • ((rootTwo⁻¹ ^ G.arity g) •
        DesignCommutantGenerators.vec (GateSemantics.tensorPower B.frame.matrix (G.arity g)))
  exact smul_comm _ _ _

/-- The local mixed Bell point in the ORIGINAL native two-replica alphabet. -/
def localBellCrosspoint {G : GateLibrary} (B C : NativeBellForm G) : LocalMatrix 2 :=
  fun y x => formVector B.frame.matrix (y 0, y 1) *
    star (formVector C.frame.matrix (x 0, x 1))

/-- The coordinate dictionary retains all ordered pairs B,C and all powers. -/
theorem localBellCrosspoint_power {G : GateLibrary} (B C : NativeBellForm G) (n : ℕ) :
    bellPairMatrixEquiv n (homogeneous (localBellCrosspoint B C) n) =
      MultiplicitySliceCompression.outer (bellVector B n) (bellVector C n) := by
  ext y x
  change (∏ i : Fin n, formVector B.frame.matrix (y.1 i, y.2 i) *
    star (formVector C.frame.matrix (x.1 i, x.2 i))) =
      (∏ i : Fin n, formVector B.frame.matrix (y.1 i, y.2 i)) *
        star (∏ i : Fin n, formVector C.frame.matrix (x.1 i, x.2 i))
  rw [Finset.prod_mul_distrib, star_prod]


/-- Equal native multipliers imply the ACTUAL mixed rank-one equation. -/
theorem native_bellCrosspoint_commutes {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (B C : NativeBellForm G) (g : Fin G.size) :
    let R := DesignCommutantGenerators.tensorSquareMatrix (G.matrix g)
    R * MultiplicitySliceCompression.outer (bellVector B (G.arity g))
        (bellVector C (G.arity g)) =
      MultiplicitySliceCompression.outer (bellVector B (G.arity g))
        (bellVector C (G.arity g)) * R := by
  dsimp
  let R := DesignCommutantGenerators.tensorSquareMatrix (G.matrix g)
  let X := MultiplicitySliceCompression.outer (bellVector B (G.arity g))
    (bellVector C (G.arity g))
  have hc : R * X * R.conjTranspose = X := by
    have h := MultiplicitySliceCompression.compress_outer R.conjTranspose
      (bellVector B (G.arity g)) (bellVector C (G.arity g))
    simp only [MultiplicitySliceCompression.compress_apply,
      Matrix.conjTranspose_conjTranspose] at h
    change R * X * R.conjTranspose = _ at h
    rw [native_bellVector_equation, native_bellVector_equation,
      MultiplicitySliceCompression.outer_smul,
      nativeMultiplier_eq_of_exact hexact B C g,
      nativeMultiplier_mul_star, one_smul] at h
    exact h
  have he := congrArg (fun A => A * R) hc
  have hu : R.conjTranspose * R = 1 :=
    DesignCommutantGenerators.tensorSquareMatrix_left_unitary _ (G.unitary g).1
  simpa only [mul_assoc, hu, mul_one] using he

/-- No placement/permutation assumption: native equations extend through
literal ordered injections and the defining generators of the actual group. -/
theorem localBellCrosspoint_nativeEquations {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (B C : NativeBellForm G) :
    NativeTensorEquations G 2 (localBellCrosspoint B C) := by
  intro g
  apply (bellPairMatrixEquiv (G.arity g)).injective
  rw [bellPairMatrixEquiv_mul, bellPairMatrixEquiv_mul,
    bellPairMatrixEquiv_replicated, localBellCrosspoint_power]
  exact native_bellCrosspoint_commutes hexact B C g

theorem width_bellCrosspoint_commutes {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (B C : NativeBellForm G)
    (n : ℕ) (u : widthGroup G n) :
    (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)) *
        MultiplicitySliceCompression.outer (bellVector B n) (bellVector C n) =
      MultiplicitySliceCompression.outer (bellVector B n) (bellVector C n) *
        (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)) := by
  have h := (bellPair_commutation_iff G n (homogeneous (localBellCrosspoint B C) n)).mp
    (nativeTensorEquations_commutes_all_widths (localBellCrosspoint_nativeEquations hexact B C) n) u
  rw [localBellCrosspoint_power] at h
  exact h

/-- Every Bell vector has the SAME eigenvalue, extracted from a chosen
normalized Bell vector by applying the mixed commutator to that vector. -/
theorem width_bellVector_common_equation {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C B : NativeBellForm G)
    (n : ℕ) (u : widthGroup G n) :
    (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
      (bellVector B n) =
        pair (bellVector C n)
          ((DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
            (bellVector C n)) • bellVector B n := by
  have hc := width_bellCrosspoint_commutes hexact B C n u
  have he := congrArg (fun A : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ =>
    A.mulVec (bellVector C n)) hc
  change ((_ * BellProjectorTangentCore.outer (bellVector B n) (bellVector C n)).mulVec
    (bellVector C n)) =
      ((BellProjectorTangentCore.outer (bellVector B n) (bellVector C n) * _).mulVec
        (bellVector C n)) at he
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    BellProjectorTangentCore.outer_mulVec, bellVector_normalized, one_smul,
    BellProjectorTangentCore.outer_mulVec] at he
  exact he

def widthMultiplier {G : GateLibrary} (C : NativeBellForm G) (n : ℕ)
    (u : widthGroup G n) : ℂ :=
  pair (bellVector C n)
    ((DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
      (bellVector C n))

theorem widthMultiplier_equation {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C B : NativeBellForm G)
    (n : ℕ) (u : widthGroup G n) :
    (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
      (bellVector B n) = widthMultiplier C n u • bellVector B n :=
  width_bellVector_common_equation hexact C B n u

theorem widthMultiplier_ne_zero {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C : NativeBellForm G)
    (n : ℕ) (u : widthGroup G n) : widthMultiplier C n u ≠ 0 := by
  intro hzero
  have h := widthMultiplier_equation hexact C C n u
  rw [hzero, zero_smul] at h
  have he := congrArg (fun v =>
    (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).conjTranspose.mulVec v) h
  rw [Matrix.mulVec_mulVec,
    DesignCommutantGenerators.tensorSquareMatrix_left_unitary _ (widthGroup_isUnitary u.property).1,
    Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact bellVector_ne_zero C n he

theorem widthMultiplier_one {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C : NativeBellForm G) (n : ℕ) :
    widthMultiplier C n 1 = 1 := by
  apply smul_left_injective ℂ (bellVector_ne_zero C n)
  have h := widthMultiplier_equation hexact C C n 1
  change (DesignCommutantGenerators.tensorSquareMatrix (1 : QubitMatrix n)).mulVec
    (bellVector C n) = widthMultiplier C n 1 • bellVector C n at h
  simpa only [DesignCommutantGenerators.tensorSquareMatrix_one,
    Matrix.one_mulVec, one_smul] using h.symm

theorem widthMultiplier_mul {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C : NativeBellForm G) (n : ℕ)
    (u v : widthGroup G n) :
    widthMultiplier C n (u * v) = widthMultiplier C n u * widthMultiplier C n v := by
  apply smul_left_injective ℂ (bellVector_ne_zero C n)
  calc
    widthMultiplier C n (u * v) • bellVector C n =
        (DesignCommutantGenerators.tensorSquareMatrix ((u * v).val : QubitMatrix n)).mulVec
          (bellVector C n) := (widthMultiplier_equation hexact C C n (u * v)).symm
    _ = (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
        ((DesignCommutantGenerators.tensorSquareMatrix (v.val : QubitMatrix n)).mulVec
          (bellVector C n)) := by
      change (DesignCommutantGenerators.tensorSquareMatrix
        ((u.val : QubitMatrix n) * (v.val : QubitMatrix n))).mulVec _ = _
      rw [DesignCommutantGenerators.tensorSquareMatrix_mul, ← Matrix.mulVec_mulVec]
    _ = _ := by
      rw [widthMultiplier_equation hexact C C n v, Matrix.mulVec_smul,
        widthMultiplier_equation hexact C C n u, smul_smul, mul_comm]

/-- Relations of Γ_n are respected because the character is extracted from
its actual matrix action on a fixed nonzero vector. -/
def widthCharacter {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (C : NativeBellForm G) (n : ℕ) : widthGroup G n →* ℂˣ where
  toFun u := Units.mk0 (widthMultiplier C n u) (widthMultiplier_ne_zero hexact C n u)
  map_one' := by apply Units.ext; exact widthMultiplier_one hexact C n
  map_mul' u v := by apply Units.ext; exact widthMultiplier_mul hexact C n u v

theorem widthCharacter_equation {G : GateLibrary} (hexact : HasExactUnaryCharacters G)
    (C B : NativeBellForm G) (n : ℕ) (u : widthGroup G n) :
    (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
      (bellVector B n) = (widthCharacter hexact C n u : ℂ) • bellVector B n :=
  widthMultiplier_equation hexact C B n u

/-- Empty Bell families use the trivial character and impose no existence
assumption. Width zero and zero-arity gates are included throughout. -/
theorem exists_common_widthCharacter {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (n : ℕ) :
    ∃ ξ : widthGroup G n →* ℂˣ, ∀ (B : NativeBellForm G) (u : widthGroup G n),
      (DesignCommutantGenerators.tensorSquareMatrix (u.val : QubitMatrix n)).mulVec
        (bellVector B n) = (ξ u : ℂ) • bellVector B n := by
  classical
  by_cases h : Nonempty (NativeBellForm G)
  · let C := Classical.choice h
    exact ⟨widthCharacter hexact C n, fun B u => widthCharacter_equation hexact C B n u⟩
  · exact ⟨1, fun B => (h ⟨B⟩).elim⟩

/-- The actual physical width action with its proved unitarity. -/
def widthUnitaryRepresentation (G : GateLibrary) (n : ℕ) :
    widthGroup G n →* Matrix.unitaryGroup (Bits n) ℂ where
  toFun u := ⟨(u.val : QubitMatrix n),
    Matrix.mem_unitaryGroup_iff.mpr (widthGroup_isUnitary u.property).2⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl

/-- Direct replacement for the assumed common-character Bell-family input
in the checked multiplicity compression theorem. -/
theorem prepared_common_widthCharacter (G : GateLibrary) (n : ℕ) :
    ∃ ξ : widthGroup (FiniteTowerPreparation.preparedLibrary G) n →* ℂˣ,
      ∀ (B : NativeBellForm (FiniteTowerPreparation.preparedLibrary G))
        (u : widthGroup (FiniteTowerPreparation.preparedLibrary G) n),
        (DesignCommutantGenerators.tensorSquareMatrix
          ((widthUnitaryRepresentation (FiniteTowerPreparation.preparedLibrary G) n u).val)).mulVec
          (bellVector B n) = (ξ u : ℂ) • bellVector B n :=
  exists_common_widthCharacter (FiniteTowerPreparation.preparedLibrary_hasExactUnaryCharacters G) n


/-- The ratio belongs to the actual projective subgroup H of ambient PU(2). -/
theorem ratio_mem_H {G : GateLibrary} (B C : NativeBellForm G) :
    UnarySymmetryGroups.projectivize (UnarySymmetryGroups.ofFrame (ratioFrame B C)) ∈
      UnarySymmetryGroups.H G :=
  (UnarySymmetryGroups.frame_mem_H_iff G (ratioFrame B C)).mpr
    (ratio_projectiveUnarySymmetry B C)

theorem exactCharacters_of_K_eq_H {G : GateLibrary}
    (h : UnarySymmetryGroups.K G = UnarySymmetryGroups.H G) :
    HasExactUnaryCharacters G := by
  intro A hA
  apply (UnarySymmetryGroups.frame_mem_K_iff G A).mp
  rw [h]
  exact (UnarySymmetryGroups.frame_mem_H_iff G A).mpr hA

theorem nativeMultiplier_eq_of_K_eq_H {G : GateLibrary}
    (h : UnarySymmetryGroups.K G = UnarySymmetryGroups.H G)
    (B C : NativeBellForm G) (g : Fin G.size) :
    nativeMultiplier B g = nativeMultiplier C g :=
  nativeMultiplier_eq_of_exact (exactCharacters_of_K_eq_H h) B C g

/-- Original-arity native gates retain precisely their derived multiplier
when regarded as elements of the actual width group. -/
theorem widthCharacter_native_refl {G : GateLibrary}
    (hexact : HasExactUnaryCharacters G) (C : NativeBellForm G) (g : Fin G.size) :
    (widthCharacter hexact C (G.arity g)
      ⟨nativeGateUnit ⟨g, Function.Embedding.refl _⟩,
        nativeGateUnit_mem_widthGroup ⟨g, Function.Embedding.refl _⟩⟩ : ℂ) =
      nativeMultiplier C g := by
  apply smul_left_injective ℂ (bellVector_ne_zero C (G.arity g))
  have h := widthCharacter_equation hexact C C (G.arity g)
    ⟨nativeGateUnit ⟨g, Function.Embedding.refl _⟩,
      nativeGateUnit_mem_widthGroup ⟨g, Function.Embedding.refl _⟩⟩
  simpa only [nativeGateUnit_val, GateApplication.matrix, place_refl,
    native_bellVector_equation] using h.symm

end
end AdditiveDichotomyRebuild.NativeBellCharacterBridge
