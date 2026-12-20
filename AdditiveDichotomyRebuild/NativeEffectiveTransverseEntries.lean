import AdditiveDichotomyRebuild.NativeEffectiveTransverse
import AdditiveDichotomyRebuild.NativeEffectiveScalarArithmetic
import AdditiveDichotomyRebuild.NativeSignedWordAlgebraic

/-! Fixed complex matrix entries carry two actual scalar programs.
The transverse operations use only their finite arithmetic, index
selection, and matrix multiplication. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveTransverse

open GateSemantics NativeEffectiveCleanControl TransverseControlReduction
open HomogeneousPowerActivation CollectiveConservation
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

structure EntryProgram (z : ℂ) where
  re : ScalarProgram z.re
  im : ScalarProgram z.im

def EntryProgram.algebraic (z : ℂ) (h : IsAlgebraic ℚ z) : EntryProgram z :=
  ⟨algebraicScalar z.re (algebraic_re h),algebraicScalar z.im (algebraic_im h)⟩

def EntryProgram.zero : EntryProgram 0 :=
  EntryProgram.algebraic 0 isAlgebraic_zero

def EntryProgram.neg {z : ℂ} (p : EntryProgram z) : EntryProgram (-z) where
  re := by simpa only [Complex.neg_re] using p.re.neg
  im := by simpa only [Complex.neg_im] using p.im.neg

def EntryProgram.conj {z : ℂ} (p : EntryProgram z) : EntryProgram (star z) where
  re := by simpa only [Complex.star_def,Complex.conj_re] using p.re
  im := by simpa only [Complex.star_def,Complex.conj_im] using p.im.neg

def EntryProgram.imaginaryUnit : EntryProgram Complex.I where
  re := by simpa only [Complex.I_re] using algebraicScalar 0 isAlgebraic_zero
  im := by simpa only [Complex.I_im] using algebraicScalar 1 isAlgebraic_one

def EntryProgram.ofReal {r : ℝ} (p : ScalarProgram r) : EntryProgram (r:ℂ) where
  re := by simpa only [Complex.ofReal_re] using p
  im := by simpa only [Complex.ofReal_im] using algebraicScalar 0 isAlgebraic_zero

def EntryProgram.add {z w : ℂ} (p : EntryProgram z) (q : EntryProgram w) :
    EntryProgram (z+w) where
  re := by simpa only [Complex.add_re] using p.re.add q.re
  im := by simpa only [Complex.add_im] using p.im.add q.im

def EntryProgram.sub {z w : ℂ} (p : EntryProgram z) (q : EntryProgram w) :
    EntryProgram (z-w) where
  re := by simpa only [Complex.sub_re] using p.re.sub q.re
  im := by simpa only [Complex.sub_im] using p.im.sub q.im

def EntryProgram.mul {z w : ℂ} (p : EntryProgram z) (q : EntryProgram w) :
    EntryProgram (z*w) where
  re := by simpa only [Complex.mul_re] using (p.re.mul q.re).sub (p.im.mul q.im)
  im := by simpa only [Complex.mul_im] using (p.re.mul q.im).add (p.im.mul q.re)

theorem EntryProgram.nonempty_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (p : ∀ i, EntryProgram (z i)) : Nonempty (EntryProgram (∑ i ∈ s, z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (show Nonempty (EntryProgram 0) from ⟨EntryProgram.zero⟩)
  | @insert i s hi ih =>
    obtain ⟨q⟩ := ih
    rw [Finset.sum_insert hi]
    exact ⟨(p i).add q⟩

def EntryProgram.sum {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (p : ∀ i, EntryProgram (z i)) : EntryProgram (∑ i ∈ s, z i) :=
  Classical.choice (EntryProgram.nonempty_sum s z p)

abbrev MatrixPrograms {ι : Type*} (A : Matrix ι ι ℂ) : Type _ :=
  ∀ y x, EntryProgram (A y x)

def matrixPrograms_algebraic {ι : Type*} {A : Matrix ι ι ℂ}
    (h : ∀ y x, IsAlgebraic ℚ (A y x)) : MatrixPrograms A :=
  fun y x => EntryProgram.algebraic (A y x) (h y x)

def matrixPrograms_smul {ι : Type*} {A : Matrix ι ι ℂ} {c : ℂ}
    (p : EntryProgram c) (q : MatrixPrograms A) : MatrixPrograms (c • A) :=
  fun y x => by simpa only [Matrix.smul_apply,smul_eq_mul] using p.mul (q y x)

def matrixPrograms_add {ι : Type*} {A B : Matrix ι ι ℂ}
    (p : MatrixPrograms A) (q : MatrixPrograms B) : MatrixPrograms (A+B) :=
  fun y x => (p y x).add (q y x)

def matrixPrograms_sub {ι : Type*} {A B : Matrix ι ι ℂ}
    (p : MatrixPrograms A) (q : MatrixPrograms B) : MatrixPrograms (A-B) :=
  fun y x => (p y x).sub (q y x)

def matrixPrograms_one {ι : Type*} [DecidableEq ι] : MatrixPrograms (1 : Matrix ι ι ℂ) :=
  fun y x => by
    rw [Matrix.one_apply]
    split
    · exact EntryProgram.algebraic 1 isAlgebraic_one
    · exact EntryProgram.zero

def matrixPrograms_subScalar {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℂ} {r : ℝ}
    (p : MatrixPrograms A) (q : ScalarProgram r) :
    MatrixPrograms (A-(r:ℂ) • (1 : Matrix ι ι ℂ)) :=
  matrixPrograms_sub p (matrixPrograms_smul (EntryProgram.ofReal q) matrixPrograms_one)

def matrixPrograms_conjTranspose {ι : Type*} {A : Matrix ι ι ℂ}
    (p : MatrixPrograms A) : MatrixPrograms A.conjTranspose :=
  fun y x => (p x y).conj

def matrixPrograms_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (p : MatrixPrograms A) (q : MatrixPrograms B) : MatrixPrograms (A*B) :=
  fun y x => by
    rw [Matrix.mul_apply]
    exact EntryProgram.sum Finset.univ (fun i => A y i * B i x) (fun i => (p y i).mul (q i x))

def matrixPrograms_hermitianBracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (p : MatrixPrograms A) (q : MatrixPrograms B) :
    MatrixPrograms (hermitianBracket A B) :=
  matrixPrograms_smul EntryProgram.imaginaryUnit
    (matrixPrograms_sub (matrixPrograms_mul p q) (matrixPrograms_mul q p))

def matrixPrograms_submatrix {ι κ : Type*} {A : Matrix ι ι ℂ}
    (p : MatrixPrograms A) (f g : κ → ι) : MatrixPrograms (A.submatrix f g) :=
  fun y x => p (f y) (g x)

def matrixPrograms_orderedCompression {k n : ℕ} {A : QubitMatrix n}
    (p : MatrixPrograms A) (r : Placement k n) (z : Bits n) :
    MatrixPrograms (orderedCompression r z A) :=
  matrixPrograms_submatrix p (fillPlacement r z) (fillPlacement r z)

def matrixPrograms_computationalSlice {n : ℕ} {A : QubitMatrix n} (p : MatrixPrograms A)
    (s : Finset (Fin n)) (z : Bits n) : MatrixPrograms (ComputationalSlicing.computationalSlice A s z) := by
  rw [NativeOrderedCompressionCoordinates.computationalSlice_eq_orderedCompression]
  exact matrixPrograms_orderedCompression p (ComputationalSlicing.slicePlacement s) z

def matrixPrograms_place {k n : ℕ} {A : QubitMatrix k}
    (p : MatrixPrograms A) (r : Placement k n) : MatrixPrograms (place r A) :=
  fun y x => by
    unfold place
    split
    · exact p _ _
    · exact EntryProgram.zero

def matrixPrograms_nativeConjugate {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (p : MatrixPrograms A) (g : GateApplication G n) :
    MatrixPrograms (g.matrix * A * g.matrix.conjTranspose) :=
  let q := matrixPrograms_algebraic (NativeSignedWordAlgebraic.application_algebraic g)
  matrixPrograms_mul (matrixPrograms_mul q p) (matrixPrograms_conjTranspose q)

def matrixPrograms_exchangeAdd {n : ℕ} {A : QubitMatrix n}
    (p : MatrixPrograms A) (i j : Fin n) : MatrixPrograms (A + exchangePorts A i j) :=
  matrixPrograms_add p
    (matrixPrograms_submatrix p (fun x => x ∘ Equiv.swap i j) (fun x => x ∘ Equiv.swap i j))

private def firstOverlapPrograms {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) : MatrixPrograms (firstOverlap A i) :=
  fun y x => by
    unfold firstOverlap
    split
    · exact p _ _
    · exact EntryProgram.zero

private def secondOverlapPrograms {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) : MatrixPrograms (secondOverlap A i) :=
  fun y x => by
    unfold secondOverlap
    split
    · exact p _ _
    · exact EntryProgram.zero

private def firstTailOverlapPrograms {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) : MatrixPrograms (firstTailOverlap A i) :=
  fun y x => by
    unfold firstTailOverlap
    split
    · exact p _ _
    · exact EntryProgram.zero

private def secondTailOverlapPrograms {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) : MatrixPrograms (secondTailOverlap A i) :=
  fun y x => by
    unfold secondTailOverlap
    split
    · exact p _ _
    · exact EntryProgram.zero

def matrixPrograms_commonTail {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) (s : Bits n) : MatrixPrograms (commonTail A i s) :=
  let f := matrixPrograms_hermitianBracket (firstOverlapPrograms p i) (secondOverlapPrograms p i)
  fun y x => f ((y 0,y 1),s) ((x 0,x 1),s)

def matrixPrograms_commonHead {n : ℕ} {A : QubitMatrix (n+1)}
    (p : MatrixPrograms A) (i : Fin (n+1)) : MatrixPrograms (commonHead A i) :=
  let f := matrixPrograms_hermitianBracket (firstTailOverlapPrograms p i) (secondTailOverlapPrograms p i)
  let e := TensorMonomialReflection.bitsBlockEquiv n n
  fun y x => f (0,e y) (0,e x)

end
end AdditiveDichotomyRebuild.NativeEffectiveTransverse
