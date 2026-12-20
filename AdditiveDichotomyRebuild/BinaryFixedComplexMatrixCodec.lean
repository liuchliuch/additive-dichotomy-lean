import AdditiveDichotomyRebuild.BinaryComplexFixedPrecisionIterationMachine
import AdditiveDichotomyRebuild.BinaryComplexRationalArithmeticMachine
import Mathlib.Data.Fintype.Prod

/-! Fixed-dimension matrices of common-exponent complex integer pairs.
The dimension is a program parameter. Every entry selector consumes a
fixed number of actual signed prefixes, independently of input contents. -/
namespace AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
open ComputationalBitModel BinaryComplexFixedPrecision
open BinaryIntegerArithmetic BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalDivision (bitPolyTime_const)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev Data (d : ℕ) := Matrix (Fin d) (Fin d) Numerator

def tupleCodec : (n : ℕ) → Codec (Fin n → Numerator)
  | 0 =>
    { put := fun _ => []
      get := fun bits => some ((fun i => Fin.elim0 i),bits)
      get_put := by
        intro a tail
        congr 1
        apply Prod.ext
        · funext i; exact Fin.elim0 i
        · rfl }
  | n+1 =>
    { put := fun a => pairCodec.put (a 0) ++ (tupleCodec n).put (fun i => a i.succ)
      get := fun bits => do
        let (a,rest) ← pairCodec.get bits
        let (v,tail) ← (tupleCodec n).get rest
        pure ((Fin.cases a v),tail)
      get_put := by
        intro a tail
        simp only [List.append_assoc,pairCodec.get_put]
        dsimp
        rw [(tupleCodec n).get_put]
        dsimp
        congr 1
        apply Prod.ext
        · funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        · rfl }

def flatten {d : ℕ} (A : Data d) : Fin (d*d) → Numerator :=
  fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def unflatten {d : ℕ} (v : Fin (d*d) → Numerator) : Data d :=
  fun i j => v (finProdFinEquiv (i,j))

@[simp] theorem unflatten_flatten {d : ℕ} (A : Data d) : unflatten (flatten A) = A := by
  funext i j
  simp only [unflatten,flatten,Equiv.symm_apply_apply]

def matrixCodec (d : ℕ) : Codec (Data d) where
  put A := (tupleCodec (d*d)).put (flatten A)
  get bits := do
    let (v,tail) ← (tupleCodec (d*d)).get bits
    pure (unflatten v,tail)
  get_put A tail := by
    rw [(tupleCodec (d*d)).get_put]
    dsimp
    rw [unflatten_flatten]

def afterEntries (k : ℕ) : Binary → Binary := afterPair^[k]

theorem bitPolyTime_afterEntries (k : ℕ) : BitPolyTime (afterEntries k) := by
  induction k with
  | zero => exact bitPolyTime_id
  | succ k ih =>
    unfold afterEntries at *
    simpa only [Function.iterate_succ,Function.comp_def] using ih.comp bitPolyTime_afterPair

def tupleRaw (n : ℕ) (bits : Binary) : Fin n → Numerator :=
  fun k => rawNumerator (afterEntries k.val bits)

theorem tupleRaw_put_append (n : ℕ) (v : Fin n → Numerator) (tail : Binary) :
    tupleRaw n ((tupleCodec n).put v ++ tail) = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [tupleRaw,afterEntries,Fin.val_zero,Function.iterate_zero_apply,tupleCodec,
        List.append_assoc,BinaryComplexFixedPrecisionIteration.rawNumerator_put_append]
    · have hj := congrFun (ih (fun i => v i.succ)) j
      simpa only [tupleRaw,afterEntries,Fin.val_succ,Function.iterate_succ_apply,tupleCodec,
        List.append_assoc,BinaryComplexFixedPrecisionIteration.afterPair_put_append] using hj

def rawMatrix (d : ℕ) (bits : Binary) : Data d := unflatten (tupleRaw (d*d) bits)

@[simp] theorem rawMatrix_put_append {d : ℕ} (A : Data d) (tail : Binary) :
    rawMatrix d ((matrixCodec d).put A ++ tail) = A := by
  simp only [rawMatrix,matrixCodec,tupleRaw_put_append,unflatten_flatten]

@[simp] theorem rawMatrix_put {d : ℕ} (A : Data d) : rawMatrix d ((matrixCodec d).put A) = A := by
  simpa only [List.append_nil] using rawMatrix_put_append A []

def entryOutput (d : ℕ) (i j : Fin d) (bits : Binary) : Binary :=
  BinaryComplexFixedPrecisionIteration.normalizeNumeratorOutput
    (afterEntries (finProdFinEquiv (i,j)).val bits)

theorem bitPolyTime_entryOutput (d : ℕ) (i j : Fin d) : BitPolyTime (entryOutput d i j) :=
  BinaryComplexFixedPrecisionIteration.bitPolyTime_normalizeNumeratorOutput.comp (bitPolyTime_afterEntries _)

theorem entryOutput_formula (d : ℕ) (i j : Fin d) (bits : Binary) :
    entryOutput d i j bits = pairCodec.put (rawMatrix d bits i j) := by
  rw [entryOutput,BinaryComplexFixedPrecisionIteration.normalizeNumeratorOutput_formula]
  rfl

@[simp] theorem entryOutput_put_append {d : ℕ} (A : Data d) (tail : Binary) (i j : Fin d) :
    entryOutput d i j ((matrixCodec d).put A ++ tail) = pairCodec.put (A i j) := by
  rw [entryOutput_formula,rawMatrix_put_append]

/-- The assembly recursion is fixed in the program, never read from input. -/
def assemble : (n : ℕ) → (Fin n → Binary → Binary) → Binary → Binary
  | 0, _, _ => []
  | n+1, f, bits => f 0 bits ++ assemble n (fun i => f i.succ) bits

theorem bitPolyTime_assemble (n : ℕ) (f : Fin n → Binary → Binary)
    (hf : ∀ i, BitPolyTime (f i)) : BitPolyTime (assemble n f) := by
  induction n with
  | zero => exact bitPolyTime_const []
  | succ n ih => exact (hf 0).append (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem assemble_tupleCodec (n : ℕ) (f : Fin n → Binary → Binary) (bits : Binary)
    (v : Fin n → Numerator) (hf : ∀ i, f i bits = pairCodec.put (v i)) :
    assemble n f bits = (tupleCodec n).put v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [assemble,hf,ih (fun i => f i.succ) (fun i => v i.succ) (fun i => hf i.succ)]
    rfl

def matrixAssemble (d : ℕ) (f : Fin d → Fin d → Binary → Binary) : Binary → Binary :=
  assemble (d*d) (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

theorem bitPolyTime_matrixAssemble (d : ℕ) (f : Fin d → Fin d → Binary → Binary)
    (hf : ∀ i j, BitPolyTime (f i j)) : BitPolyTime (matrixAssemble d f) :=
  bitPolyTime_assemble _ _ (fun _k => hf _ _)

theorem matrixAssemble_formula (d : ℕ) (f : Fin d → Fin d → Binary → Binary)
    (bits : Binary) (A : Data d) (hf : ∀ i j, f i j bits = pairCodec.put (A i j)) :
    matrixAssemble d f bits = (matrixCodec d).put A :=
  assemble_tupleCodec _ _ bits (flatten A) (fun _k => hf _ _)

end
end AdditiveDichotomyRebuild.BinaryFixedComplexMatrix
