import AdditiveDichotomyRebuild.BinaryBranchingRecursionSize

/-! The operational stack interpreter exactly realizes the staged
recursion, with an explicit work count for the whole call tree. -/
namespace AdditiveDichotomyRebuild.BinaryBranchingRecursion
open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryFixedComplexMatrix (familyStream_eq)
open BinaryFramedListFold (stream stream_cons stream_nil)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def cost (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (k+1)*cost k n+3

@[simp] theorem cost_zero (k : ℕ) : cost k 0 = 1 := rfl
theorem cost_succ (k n : ℕ) : cost k (n+1) = (k+1)*cost k n+3 := rfl

def solve {k : ℕ} (p : Calls k) (cap ctx : Binary) : Binary → Binary → Binary
  | [], t => clip cap (p.base (pack ctx t))
  | _::d, t =>
    let first := solve p cap ctx d t
    let req := childRequest ctx d t first
    let results := List.ofFn (fun i => solve p cap ctx d (clip cap (p.child i req)))
    clip cap (p.finish (pack ctx (stream (results.reverse ++ [first]))))

@[simp] theorem solve_nil {k : ℕ} (p : Calls k) (cap ctx t : Binary) :
    solve p cap ctx [] t = clip cap (p.base (pack ctx t)) := rfl

theorem solve_cons {k : ℕ} (p : Calls k) (cap ctx : Binary) (c : Bool) (d t : Binary) :
    solve p cap ctx (c::d) t =
      let first := solve p cap ctx d t
      let req := childRequest ctx d t first
      let results := List.ofFn (fun i => solve p cap ctx d (clip cap (p.child i req)))
      clip cap (p.finish (pack ctx (stream (results.reverse ++ [first])))) := rfl

theorem solve_length_le {k : ℕ} (p : Calls k) (cap ctx d t : Binary) :
    (solve p cap ctx d t).length ≤ cap.length := by
  cases d with
  | nil => exact clip_length_le _ _
  | cons c d => exact clip_length_le _ _

private theorem stream_append (xs ys : List Binary) : stream (xs ++ ys) = stream xs ++ stream ys := by
  simp only [stream, List.flatMap_append]

private theorem block_append_ne_nil (a b : Binary) : block a ++ b ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, length_block, List.length_nil] at hlen
  omega

@[simp] theorem step_done {k : ℕ} (p : Calls k) (cap ctx v : Binary) :
    step p (state cap ctx [] v) = state cap ctx [] v := by
  simp only [step, workOf_state, ite_true]

theorem step_enter_nil {k : ℕ} (p : Calls k) (cap ctx target : Binary)
    (work values : List Binary) (ht : target.length ≤ cap.length) :
    step p (state cap ctx (stream (enter [] target :: work)) (stream values)) =
      state cap ctx (stream work) (stream (clip cap (p.base (pack ctx target)) :: values)) := by
  simp only [step, workOf_state, stream_cons, block_append_ne_nil, ite_false, enter, tagOf,
    firstPayload_block_append, firstPayload_pack, ite_true, depthOf, targetOf,
    framePayload, restWork, baseValue, capOf_state, contextOf_state, valuesOf_state,
    secondPayload_pack, clip_nil, clip_eq_of_length_le ht, afterFirstBlock_block_append]

theorem step_enter_cons {k : ℕ} (p : Calls k) (cap ctx d t : Binary) (a : Bool)
    (work values : List Binary) (hd : (a::d).length ≤ cap.length) (ht : t.length ≤ cap.length) :
    step p (state cap ctx (stream (enter (a::d) t :: work)) (stream values)) =
      state cap ctx (stream (enter d t :: fork d t :: work)) (stream values) := by
  simp only [step, workOf_state, stream_cons, block_append_ne_nil, ite_false,
    tagOf, enter, firstPayload_block_append, firstPayload_pack, ite_true, depthOf, framePayload,
    secondPayload_pack, capOf_state, clip_eq_of_length_le hd, List.cons_ne_nil,
    contextOf_state, valuesOf_state, enterWork, restWork, afterFirstBlock_block_append,
    List.tail_cons, targetOf, clip_eq_of_length_le ht]

theorem step_fork {k : ℕ} (p : Calls k) (cap ctx d t first : Binary)
    (work values : List Binary) (hd : d.length ≤ cap.length) (ht : t.length ≤ cap.length) :
    step p (state cap ctx (stream (fork d t :: work)) (stream (first :: values))) =
      state cap ctx
        (stream ((List.ofFn (fun i => enter d (clip cap (p.child i (childRequest ctx d t first))))) ++
          join :: work))
        (stream (first :: values)) := by
  simp only [step, workOf_state, stream_cons, block_append_ne_nil, ite_false, tagOf, fork,
    firstPayload_block_append, firstPayload_pack, List.cons_ne_nil, ite_true, capOf_state,
    contextOf_state, valuesOf_state, forkWork, restWork, afterFirstBlock_block_append, familyStream_eq,
    nextBranch, depthOf, targetOf, framePayload, secondPayload_pack, clip_eq_of_length_le hd,
    clip_eq_of_length_le ht, stream_append]

theorem step_join {k : ℕ} (p : Calls k) (cap ctx : Binary)
    (work results values : List Binary) (hlen : results.length = k+1) :
    step p (state cap ctx (stream (join :: work)) (stream (results ++ values))) =
      state cap ctx (stream work) (stream (clip cap (p.finish (pack ctx (stream results))) :: values)) := by
  have htag : ([false] : Binary) ≠ [true] := by decide
  simp only [step, workOf_state, stream_cons, block_append_ne_nil, ite_false, tagOf, join,
    firstPayload_block_append, firstPayload_pack, List.cons_ne_nil, htag, capOf_state,
    contextOf_state, valuesOf_state, joinValue, restWork, afterFirstBlock_block_append, ← hlen,
    takeFrames_stream_append, dropFrames_stream_append]

private theorem iterate_branches {k : ℕ} (p : Calls k) (cap ctx d : Binary)
    (H : ∀ t, t.length ≤ cap.length → ∀ (work values : List Binary),
      (step p)^[cost k d.length] (state cap ctx (stream (enter d t :: work)) (stream values)) =
        state cap ctx (stream work) (stream (solve p cap ctx d t :: values)))
    (targets : List Binary) (ht : ∀ t ∈ targets, t.length ≤ cap.length)
    (work values : List Binary) :
    (step p)^[targets.length*cost k d.length]
      (state cap ctx (stream (targets.map (enter d) ++ work)) (stream values)) =
        state cap ctx (stream work) (stream ((targets.map (solve p cap ctx d)).reverse ++ values)) := by
  induction targets generalizing values with
  | nil => simp
  | cons t targets ih =>
    have hrun := H t (ht t (by simp)) (targets.map (enter d) ++ work) values
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.cons_append,
      Function.iterate_add_apply, hrun,
      List.reverse_cons, List.append_assoc]
    exact ih (fun s hs => ht s (List.mem_cons_of_mem _ hs)) _

theorem iterate_enter {k : ℕ} (p : Calls k) (cap ctx d t : Binary)
    (hd : d.length ≤ cap.length) (ht : t.length ≤ cap.length) (work values : List Binary) :
    (step p)^[cost k d.length] (state cap ctx (stream (enter d t :: work)) (stream values)) =
      state cap ctx (stream work) (stream (solve p cap ctx d t :: values)) := by
  induction d generalizing t work values with
  | nil => simpa only [List.length_nil,cost_zero, Function.iterate_one, solve_nil] using
      step_enter_nil p cap ctx t work values ht
  | cons a d ih =>
    have hd' : d.length ≤ cap.length := Nat.le_trans (Nat.le_succ _) hd
    let first := solve p cap ctx d t
    let req := childRequest ctx d t first
    let targets := List.ofFn (fun i => clip cap (p.child i req))
    have hts : ∀ x ∈ targets, x.length ≤ cap.length := by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact clip_length_le _ _
    have hbr := iterate_branches p cap ctx d (fun x hx => ih x hd' hx)
      targets hts (join::work) (first::values)
    have hlen : targets.length = k := List.length_ofFn
    have htargets : targets.map (enter d) =
        List.ofFn (fun i => enter d (clip cap (p.child i req))) := by simp [targets, Function.comp_def]
    rw [hlen, htargets] at hbr
    have hcost : cost k (a::d).length =
        (1 + k*cost k d.length + 1) + cost k d.length + 1 := by
      rw [List.length_cons, cost_succ, Nat.add_mul]
      omega
    simp only [hcost, Function.iterate_add_apply, Function.iterate_one]
    rw [step_enter_cons _ _ _ _ _ _ _ _ hd ht, ih _ hd' ht, step_fork _ _ _ _ _ _ _ _ hd' ht]
    change step p ((step p)^[k*cost k d.length] (state cap ctx
      (stream ((List.ofFn (fun i => enter d (clip cap (p.child i req)))) ++ join :: work))
        (stream (first::values)))) = _
    rw [hbr]
    have hresults : ((targets.map (solve p cap ctx d)).reverse ++ [first]).length = k+1 := by
      simp [hlen]
    have hvals : (targets.map (solve p cap ctx d)).reverse ++ first::values =
        ((targets.map (solve p cap ctx d)).reverse ++ [first]) ++ values := by
      simp only [List.append_assoc, List.singleton_append]
    rw [hvals, step_join _ _ _ _ _ _ hresults, solve_cons]
    simp only [targets, List.map_ofFn, Function.comp_def, first, req]

/-- Physical request fields are cap, fuel, context, depth, target, in
that order. The two outer clocks are unary words. -/
def request (cap fuel ctx d t : Binary) : Binary :=
  pack cap (pack fuel (pack ctx (pack d t)))

def requestFuel (bits : Binary) : Binary := firstPayload (secondPayload bits)
def requestContext (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def requestArgs (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

def initial (bits : Binary) : Binary :=
  state (firstPayload bits) (requestContext bits)
    (block (enter (firstPayload (requestArgs bits)) (secondPayload (requestArgs bits)))) []

theorem bitPolyTime_requestFuel : BitPolyTime requestFuel :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_requestContext : BitPolyTime requestContext :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_requestArgs : BitPolyTime requestArgs :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

theorem bitPolyTime_initial : BitPolyTime initial :=
  bitPolyTime_state bitPolyTime_firstPayload bitPolyTime_requestContext
    (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_enter
      (bitPolyTime_firstPayload.comp bitPolyTime_requestArgs)
      (bitPolyTime_secondPayload.comp bitPolyTime_requestArgs)))
    (bitPolyTime_const [])

@[simp] theorem initial_request (cap fuel ctx d t : Binary) :
    initial (request cap fuel ctx d t) = state cap ctx (stream [enter d t]) (stream []) := by
  simp [initial, request, requestContext, requestArgs]

@[simp] theorem requestFuel_request (cap fuel ctx d t : Binary) :
    requestFuel (request cap fuel ctx d t) = fuel := by simp [request, requestFuel]

def output {k : ℕ} (p : Calls k) (bits : Binary) : Binary :=
  firstPayload (valuesOf (unaryIteration (step p) (pack (initial bits) (requestFuel bits))))

theorem bitPolyTime_output {k : ℕ} {p : Calls k} (hp : p.BitPolyTime) : BitPolyTime (output p) :=
  bitPolyTime_firstPayload.comp (bitPolyTime_valuesOf.comp
    (((bitPolyTime_step hp).unaryIteration (sizePolynomial k) (step_intermediateSize p)).comp
      (bitPolyTime_pack bitPolyTime_initial bitPolyTime_requestFuel)))

/-- The interpreter uses exactly the recurrence's number of useful
steps. Extra physical fuel only executes the stuttering state. -/
theorem output_correct {k : ℕ} (p : Calls k) (cap fuel ctx d t : Binary)
    (hd : d.length ≤ cap.length) (ht : t.length ≤ cap.length)
    (hf : cost k d.length ≤ fuel.length) :
    output p (request cap fuel ctx d t) = solve p cap ctx d t := by
  simp only [output, unaryIteration, firstPayload_pack, secondPayload_pack, initial_request,
    requestFuel_request]
  rw [← Nat.sub_add_cancel hf, Function.iterate_add_apply, iterate_enter _ _ _ _ _ hd ht]
  simp only [stream_nil, Function.iterate_fixed (step_done p cap ctx _), valuesOf_state,
    stream_cons, firstPayload_block_append]

end
end AdditiveDichotomyRebuild.BinaryBranchingRecursion
