import AdditiveDichotomyRebuild.PositiveInvariantLieDecomposition
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Lie.Prod

/-!
# The center and perfect derived ideal of actual skew-Hermitian matrices

The positive form is the real Hilbert--Schmidt trace pairing. It is defined
as a bilinear form, so it never changes the ambient matrix norm instance.
Positivity is proved from squared real and imaginary entries, and invariance
from the adjoint identity and the cyclic trace.
-/
namespace AdditiveDichotomyRebuild.SkewHermitianLieDecomposition

open scoped BigOperators
open PositiveInvariantLieDecomposition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The literal real Hilbert--Schmidt pairing on physical complex matrices. -/
def hsForm : LinearMap.BilinForm ℝ Mat :=
  LinearMap.mk₂ ℝ (fun A B : Mat => (Matrix.trace (A.conjTranspose * B)).re)
    (by intro A B C; simp [Matrix.conjTranspose_add, add_mul, Matrix.trace_add])
    (by intro c A B; simp [Matrix.conjTranspose_smul, Matrix.trace_smul])
    (by intro A B C; simp [mul_add, Matrix.trace_add])
    (by intro c A B; simp [Matrix.trace_smul])

@[simp] theorem hsForm_apply (A B : Mat) :
    hsForm A B = (Matrix.trace (A.conjTranspose * B)).re := rfl

theorem hsForm_symmetric : (hsForm (ι := ι)).IsSymm := by
  constructor
  intro A B
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (A.conjTranspose * B))
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_re, hsForm_apply] using h.symm

theorem hsForm_self_squares (A : Mat) :
    hsForm A A = ∑ i, ∑ j, ((A j i).re ^ 2 + (A j i).im ^ 2) := by
  simp only [hsForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hsForm_self_nonneg (A : Mat) : 0 ≤ hsForm A A := by
  rw [hsForm_self_squares]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity

theorem hsForm_definite (A : Mat) (h : hsForm A A = 0) : A = 0 := by
  rw [hsForm_self_squares] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp h
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset ι)) =>
      add_nonneg (sq_nonneg (A k j).re) (sq_nonneg (A k j).im))).mp (hi j (by simp)) i (by simp)
  apply Complex.ext <;> simp only [Matrix.zero_apply, Complex.zero_re, Complex.zero_im] <;>
    nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]

/-- Skew-Hermitian adjoint action is antisymmetric for the actual trace
pairing. The other two arguments need no skew-Hermitian assumption. -/
theorem hsForm_ad_invariant (X Y Z : Mat) (hX : X.conjTranspose = -X) :
    hsForm (X * Y - Y * X) Z = -hsForm Y (X * Z - Z * X) := by
  simp only [hsForm_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX,
    mul_neg, neg_mul, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_neg]
  rw [Matrix.trace_mul_cycle X Y.conjTranspose Z]
  rw [Matrix.trace_mul_comm (Z * X) Y.conjTranspose]
  simp only [Complex.sub_re, Complex.neg_re, Matrix.mul_assoc]
  ring

attribute [local instance] LieRing.ofAssociativeRing

/-- The form restricted to the actual given real matrix Lie subalgebra. -/
def restrictedHS (L : LieSubalgebra ℝ Mat) : LinearMap.BilinForm ℝ L :=
  (hsForm (ι := ι)).restrict L.toSubmodule

theorem restrictedHS_symmetric (L : LieSubalgebra ℝ Mat) : (restrictedHS L).IsSymm :=
  hsForm_symmetric.restrict L.toSubmodule

theorem restrictedHS_definite (L : LieSubalgebra ℝ Mat) (X : L)
    (h : restrictedHS L X X = 0) : X = 0 := by
  apply Subtype.ext
  exact hsForm_definite X.val h

theorem restrictedHS_invariant (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) : (restrictedHS L).lieInvariant L := by
  intro X Y Z
  exact hsForm_ad_invariant X.val Y.val Z.val (hL X.val X.property)

/-- The derived orthogonal complement is the literal center, with the
Hilbert--Schmidt form and all its properties derived from the matrix input. -/
theorem derived_orthogonal_eq_center (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    (restrictedHS L).orthogonal (derived L).toSubmodule =
      (LieAlgebra.center ℝ L).toSubmodule :=
  PositiveInvariantLieDecomposition.derived_orthogonal_eq_center
    (restrictedHS L) (restrictedHS_symmetric L) (restrictedHS_definite L)
    (restrictedHS_invariant L hL)

theorem derived_isCompl_center (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    IsCompl (derived L).toSubmodule (LieAlgebra.center ℝ L).toSubmodule :=
  PositiveInvariantLieDecomposition.derived_isCompl_center
    (restrictedHS L) (restrictedHS_symmetric L) (restrictedHS_definite L)
    (restrictedHS_invariant L hL)

/-- The direct-sum isomorphism sends the actual central and derived
components to their sum in the original physical matrix Lie algebra. -/
def centerDerivedEquiv (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    (LieAlgebra.center ℝ L × derived L) ≃ₗ[ℝ] L :=
  Submodule.prodEquivOfIsCompl (LieAlgebra.center ℝ L).toSubmodule
    (derived L).toSubmodule (derived_isCompl_center L hL).symm

@[simp] theorem centerDerivedEquiv_apply (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X)
    (z : LieAlgebra.center ℝ L) (d : derived L) :
    centerDerivedEquiv L hL (z,d) = (z : L) + (d : L) := rfl

/-- The same decomposition is an equivalence of actual real Lie algebras,
because every mixed bracket with the center vanishes. -/
def centerDerivedLieEquiv (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    (LieAlgebra.center ℝ L × derived L) ≃ₗ⁅ℝ⁆ L :=
  { centerDerivedEquiv L hL with
    map_lie' := by
      rintro ⟨z,d⟩ ⟨w,e⟩
      change ⁅(z : L), (w : L)⁆ + ⁅(d : L), (e : L)⁆ =
        ⁅(z : L) + (d : L), (w : L) + (e : L)⁆
      have hz : ∀ x : L, ⁅x,(z : L)⁆ = 0 := z.property
      have hw : ∀ x : L, ⁅x,(w : L)⁆ = 0 := w.property
      have hz' : ⁅(z : L),(e : L)⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
      simp only [add_lie, lie_add, hw, hz', zero_add] }

theorem derived_perfect (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    LieAlgebra.derivedSeries ℝ (derived L) 1 = ⊤ :=
  PositiveInvariantLieDecomposition.derived_perfect
    (restrictedHS L) (restrictedHS_symmetric L) (restrictedHS_definite L)
    (restrictedHS_invariant L hL)

/-- The exact span-of-brackets hypothesis needed by bounded fixed
bracket-coordinate constructions is now a theorem for the actual derived ideal. -/
theorem derived_perfect_span (L : LieSubalgebra ℝ Mat)
    (hL : ∀ X ∈ L, X.conjTranspose = -X) :
    Submodule.span ℝ (Set.range (fun p : derived L × derived L => ⁅p.1, p.2⁆)) = ⊤ :=
  PositiveInvariantLieDecomposition.derived_perfect_span
    (restrictedHS L) (restrictedHS_symmetric L) (restrictedHS_definite L)
    (restrictedHS_invariant L hL)

theorem derived_ne_bot (L : LieSubalgebra ℝ Mat) (h : ¬ IsLieAbelian L) :
    derived L ≠ ⊥ :=
  PositiveInvariantLieDecomposition.derived_ne_bot_of_not_abelian h

/-- A literal noncommuting pair in the original matrix algebra is a
nonzero witness for the actual derived ideal. -/
theorem derived_ne_bot_of_matrix_noncommuting (L : LieSubalgebra ℝ Mat)
    {X Y : Mat} (hX : X ∈ L) (hY : Y ∈ L) (hne : X * Y ≠ Y * X) :
    derived L ≠ ⊥ := by
  apply PositiveInvariantLieDecomposition.derived_ne_bot_of_noncommuting
    (x := (⟨X,hX⟩ : L)) (y := (⟨Y,hY⟩ : L))
  intro he
  have hmat := congrArg (fun Z : L => Z.val) he
  exact hne (sub_eq_zero.mp hmat)

end
end AdditiveDichotomyRebuild.SkewHermitianLieDecomposition
