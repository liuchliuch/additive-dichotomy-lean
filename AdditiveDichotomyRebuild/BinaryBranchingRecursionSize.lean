import AdditiveDichotomyRebuild.BinaryBranchingRecursionMachine

/-! Uniform polynomial space bounds for the physical interpreter. Each
step adds a fixed number of frames carrying capped payloads, even if
the initial state is malformed. -/
namespace AdditiveDichotomyRebuild.BinaryBranchingRecursion
open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFixedComplexMatrix (familyStream)
open BinaryFramedListFold (stream)
noncomputable section

theorem pack_length (a b : Binary) : (pack a b).length = 2*a.length + 2*b.length + 2 := by
  simp only [pack, List.length_append, length_block]
  omega

theorem state_length_le (c x w v : Binary) :
    (state c x w v).length ≤ 8*(c.length + x.length + w.length + v.length)+14 := by
  simp only [state, pack_length]
  omega

theorem capOf_length_le (b : Binary) : (capOf b).length ≤ b.length :=
  BinaryNaturalPower.firstPayload_length_le _
theorem contextOf_length_le (b : Binary) : (contextOf b).length ≤ b.length :=
  (BinaryNaturalPower.firstPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _)
theorem workOf_length_le (b : Binary) : (workOf b).length ≤ b.length :=
  (BinaryNaturalPower.firstPayload_length_le _).trans
    ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _))
theorem valuesOf_length_le (b : Binary) : (valuesOf b).length ≤ b.length :=
  (BinaryNaturalPower.secondPayload_length_le _).trans
    ((BinaryNaturalPower.secondPayload_length_le _).trans (BinaryNaturalPower.secondPayload_length_le _))

theorem length_enter_block (d t : Binary) : (block (enter d t)).length = 8*d.length+8*t.length+13 := by
  simp only [enter, length_block, pack_length, List.length_nil]
  omega

theorem length_fork_block (d t : Binary) : (block (fork d t)).length = 8*d.length+8*t.length+17 := by
  simp only [fork, length_block, pack_length, List.length_singleton]
  omega

theorem length_join_block : (block join).length = 9 := by
  simp only [join, length_block, pack_length, List.length_singleton, List.length_nil]

theorem familyStream_length_le (k : ℕ) (f : Fin k → Binary → Binary) (bits : Binary) (L : ℕ)
    (h : ∀ i, (block (f i bits)).length ≤ L) :
    (familyStream k f bits).length ≤ k*L := by
  induction k with
  | zero => simp [familyStream]
  | succ k ih =>
    simp only [familyStream,List.length_append,Nat.succ_mul]
    have h0 := h 0
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    omega

theorem enterWork_length_le (b : Binary) :
    (enterWork b).length ≤ (workOf b).length + 32*(capOf b).length + 30 := by
  have hd := clip_length_le (capOf b) (firstPayload (framePayload b))
  have ht := clip_length_le (capOf b) (secondPayload (framePayload b))
  have hr := BinaryNaturalPower.afterFirstBlock_length_le (workOf b)
  simp only [enterWork, List.length_append, length_enter_block, length_fork_block, List.length_tail,
    restWork]
  change (depthOf b).length ≤ _ at hd
  change (targetOf b).length ≤ _ at ht
  omega

theorem forkWork_length_le {k : ℕ} (p : Calls k) (b : Binary) :
    (forkWork p b).length ≤ (workOf b).length + k*(16*(capOf b).length+13)+9 := by
  have hnext (i : Fin k) : (block (nextBranch p i b)).length ≤ 16*(capOf b).length+13 := by
    rw [nextBranch, length_enter_block]
    have hd : (depthOf b).length ≤ (capOf b).length := clip_length_le _ _
    have ht := clip_length_le (capOf b)
      (p.child i (childRequest (contextOf b) (depthOf b) (targetOf b) (firstPayload (valuesOf b))))
    omega
  have hsum := familyStream_length_le k (nextBranch p) b _ hnext
  have hr := BinaryNaturalPower.afterFirstBlock_length_le (workOf b)
  simp only [forkWork, List.length_append, length_join_block, restWork]
  omega

def fieldsLength (b : Binary) : ℕ :=
  (capOf b).length + (contextOf b).length + (workOf b).length + (valuesOf b).length

def charge (k n : ℕ) : ℕ := 64*(k+2)*(n+1)

theorem capOf_step {k : ℕ} (p : Calls k) (b : Binary) :
    capOf (step p b) = capOf b := by
  unfold step
  split_ifs <;> simp

theorem fieldsLength_step {k : ℕ} (p : Calls k) (b : Binary) :
    fieldsLength (step p b) ≤ fieldsLength b + charge k (capOf b).length := by
  have hn := BinaryNaturalPower.afterFirstBlock_length_le (workOf b)
  have hd := dropFrames_length_le (k+1) (valuesOf b)
  have hbase : (baseValue p b).length ≤ (capOf b).length := clip_length_le _ _
  have hjoin : (joinValue p b).length ≤ (capOf b).length := clip_length_le _ _
  have he := enterWork_length_le b
  have hf := forkWork_length_le p b
  have hfc : k*(16*(capOf b).length+13)+9 ≤ charge k (capOf b).length := by
    unfold charge
    nlinarith
  have hec : 32*(capOf b).length+30 ≤ charge k (capOf b).length := by
    unfold charge
    nlinarith
  have hvc : 2*(capOf b).length+1 ≤ charge k (capOf b).length := by
    unfold charge
    nlinarith
  unfold step
  split_ifs <;>
    simp only [fieldsLength, capOf_state, contextOf_state, workOf_state, valuesOf_state,
      restWork, List.length_append, length_block] <;> omega

theorem capOf_iterate {k : ℕ} (p : Calls k) (b : Binary) (j : ℕ) :
    capOf ((step p)^[j] b) = capOf b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', capOf_step, ih]

theorem fieldsLength_iterate {k : ℕ} (p : Calls k) (b : Binary) (j : ℕ) :
    fieldsLength ((step p)^[j] b) ≤ fieldsLength b + j*charge k (capOf b).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := fieldsLength_step p ((step p)^[j] b)
    rw [capOf_iterate] at h
    rw [Nat.succ_mul]
    omega

private theorem step_length_or_stutter {k : ℕ} (p : Calls k) (b : Binary) :
    step p b = b ∨ (step p b).length ≤ 8*fieldsLength (step p b)+14 := by
  unfold step
  split_ifs
  · exact Or.inl rfl
  all_goals
    right
    simpa only [fieldsLength,capOf_state,contextOf_state,workOf_state,valuesOf_state]
      using state_length_le _ _ _ _

theorem iterate_length_le {k : ℕ} (p : Calls k) (b : Binary) (j : ℕ) :
    ((step p)^[j] b).length ≤ b.length + 8*(fieldsLength b + j*charge k (capOf b).length)+14 := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    obtain h | h := step_length_or_stutter p ((step p)^[j] b)
    · rw [Function.iterate_succ_apply', h, Nat.succ_mul j (charge k (capOf b).length)]
      omega
    · have H := fieldsLength_iterate p b (j+1)
      rw [Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply'] at H
      omega

def sizePolynomial (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (1024*(k+2)) * (Polynomial.X+1)^2

theorem step_intermediateSize {k : ℕ} (p : Calls k) :
    PolynomialIntermediateSize (step p) (sizePolynomial k) := by
  intro b count j hj
  have hc := capOf_length_le b
  have hx := contextOf_length_le b
  have hw := workOf_length_le b
  have hv := valuesOf_length_le b
  have hfields : fieldsLength b ≤ 4*b.length := by
    unfold fieldsLength
    omega
  let N := b.length+count+1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hlen : b.length ≤ N := by dsimp [N]; omega
  have hcap : (capOf b).length+1 ≤ N := by dsimp [N]; omega
  have hjN : j ≤ N := by dsimp [N]; omega
  have hsq : N ≤ N^2 := by nlinarith
  have hquad : j*((capOf b).length+1) ≤ N^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hjN hcap
  have hlinear : b.length + 8*fieldsLength b + 14 ≤ 47*N^2 := by
    nlinarith
  have hJ := Nat.mul_le_mul_left (512*(k+2)) hquad
  have hterm : 8*(j*charge k (capOf b).length) ≤ 512*(k+2)*N^2 := by
    convert hJ using 1
    unfold charge
    ring
  simp only [sizePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change ((step p)^[j] b).length ≤ 1024*(k+2)*N^2
  have hsize := iterate_length_le p b j
  have hcoef : 47 + 512*(k+2) ≤ 1024*(k+2) := by omega
  have hcoef' := Nat.mul_le_mul_right (N^2) hcoef
  rw [Nat.add_mul] at hcoef'
  nlinarith

end
end AdditiveDichotomyRebuild.BinaryBranchingRecursion
