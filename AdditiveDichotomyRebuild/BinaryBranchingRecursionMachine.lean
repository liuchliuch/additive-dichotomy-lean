import AdditiveDichotomyRebuild.BinaryTakeByLength
import AdditiveDichotomyRebuild.BinaryFixedComplexMatrixFamily

/-! A fixed-arity recursion implemented with explicit work and value
stacks. The first subcall determines the inputs of the remaining subcalls.
The depth is a physical token word; each advancing step consumes one
token of the external work clock. -/
namespace AdditiveDichotomyRebuild.BinaryBranchingRecursion

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const bitPolyTime_tail)
open BinaryFramedListFold (stream stream_cons)
open BinaryFixedComplexMatrix (familyStream familyStream_eq bitPolyTime_familyStream)
open BinaryTakeByLength
open BinaryConditionalMachine (bitPolyTime_eq_nil bitPolyTime_eq_fixed)
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The base, child and finish calls are the local computations of the
recursion. The runtime stores and resumes their results in physical
stacks. -/
structure Calls (k : ℕ) where
  base : Binary → Binary
  child : Fin k → Binary → Binary
  finish : Binary → Binary

def Calls.BitPolyTime {k : ℕ} (p : Calls k) : Prop :=
  ComputationalBitModel.BitPolyTime p.base ∧
    (∀ i, ComputationalBitModel.BitPolyTime (p.child i)) ∧
    ComputationalBitModel.BitPolyTime p.finish

def clip (cap data : Binary) : Binary := data.take cap.length

theorem clip_length_le (cap data : Binary) : (clip cap data).length ≤ cap.length := by
  simp only [clip, List.length_take]
  exact Nat.min_le_left _ _

theorem clip_eq_of_length_le {cap data : Binary} (h : data.length ≤ cap.length) :
    clip cap data = data := List.take_of_length_le h

@[simp] theorem clip_nil (cap : Binary) : clip cap [] = [] := by simp [clip]

theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => pack (f bits) (g bits)) := by
  simpa only [pack, binaryCodec] using hf.pair hg

theorem bitPolyTime_clip {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => clip (f bits) (g bits)) := by
  have h := bitPolyTime_takeByLength.comp (bitPolyTime_pack hg hf)
  simpa only [Function.comp_def, takeByLength_pack, clip] using h

def childRequest (ctx depth target first : Binary) : Binary :=
  pack ctx (pack depth (pack target first))

theorem bitPolyTime_childRequest {ctx d t x : Binary → Binary}
    (hc : BitPolyTime ctx) (hd : BitPolyTime d) (ht : BitPolyTime t) (hx : BitPolyTime x) :
    BitPolyTime (fun b => childRequest (ctx b) (d b) (t b) (x b)) :=
  bitPolyTime_pack hc (bitPolyTime_pack hd (bitPolyTime_pack ht hx))

def state (cap ctx work values : Binary) : Binary :=
  pack cap (pack ctx (pack work values))

def capOf (b : Binary) : Binary := firstPayload b
def contextOf (b : Binary) : Binary := firstPayload (secondPayload b)
def workOf (b : Binary) : Binary := firstPayload (secondPayload (secondPayload b))
def valuesOf (b : Binary) : Binary := secondPayload (secondPayload (secondPayload b))

@[simp] theorem capOf_state (c x w v : Binary) : capOf (state c x w v) = c := by simp [capOf,state]
@[simp] theorem contextOf_state (c x w v : Binary) : contextOf (state c x w v) = x := by simp [contextOf,state]
@[simp] theorem workOf_state (c x w v : Binary) : workOf (state c x w v) = w := by simp [workOf,state]
@[simp] theorem valuesOf_state (c x w v : Binary) : valuesOf (state c x w v) = v := by simp [valuesOf,state]

theorem bitPolyTime_state {c x w v : Binary → Binary} (hc : BitPolyTime c)
    (hx : BitPolyTime x) (hw : BitPolyTime w) (hv : BitPolyTime v) :
    BitPolyTime (fun b => state (c b) (x b) (w b) (v b)) :=
  bitPolyTime_pack hc (bitPolyTime_pack hx (bitPolyTime_pack hw hv))

theorem bitPolyTime_capOf : BitPolyTime capOf := bitPolyTime_firstPayload
theorem bitPolyTime_contextOf : BitPolyTime contextOf :=
  bitPolyTime_firstPayload.comp bitPolyTime_secondPayload
theorem bitPolyTime_workOf : BitPolyTime workOf :=
  bitPolyTime_firstPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)
theorem bitPolyTime_valuesOf : BitPolyTime valuesOf :=
  bitPolyTime_secondPayload.comp (bitPolyTime_secondPayload.comp bitPolyTime_secondPayload)

def enter (d t : Binary) : Binary := pack [] (pack d t)
def fork (d t : Binary) : Binary := pack [true] (pack d t)
def join : Binary := pack [false] []

theorem bitPolyTime_enter {d t : Binary → Binary} (hd : BitPolyTime d) (ht : BitPolyTime t) :
    BitPolyTime (fun b => enter (d b) (t b)) := bitPolyTime_pack (bitPolyTime_const []) (bitPolyTime_pack hd ht)

theorem bitPolyTime_fork {d t : Binary → Binary} (hd : BitPolyTime d) (ht : BitPolyTime t) :
    BitPolyTime (fun b => fork (d b) (t b)) := bitPolyTime_pack (bitPolyTime_const [true]) (bitPolyTime_pack hd ht)

/-- A fixed number of physical frames, padded with empty frames if needed.
There is no dynamic iteration count involved in the finish call. -/
def takeFrames : ℕ → Binary → Binary
  | 0, _ => []
  | n+1, b => block (firstPayload b) ++ takeFrames n (afterFirstBlock b)

def dropFrames : ℕ → Binary → Binary
  | 0, b => b
  | n+1, b => dropFrames n (afterFirstBlock b)

theorem bitPolyTime_takeFrames (n : ℕ) : BitPolyTime (takeFrames n) := by
  induction n with
  | zero => exact bitPolyTime_const []
  | succ n ih =>
    change BitPolyTime (fun b => block (firstPayload b) ++ takeFrames n (afterFirstBlock b))
    exact (BinaryCodecMachine.bitPolyTime_block.comp bitPolyTime_firstPayload).append
      (ih.comp bitPolyTime_afterFirstBlock)

theorem bitPolyTime_dropFrames (n : ℕ) : BitPolyTime (dropFrames n) := by
  induction n with
  | zero => exact bitPolyTime_id
  | succ n ih => exact ih.comp bitPolyTime_afterFirstBlock

theorem takeFrames_stream_append (xs ys : List Binary) :
    takeFrames xs.length (stream (xs ++ ys)) = stream xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,stream_cons,takeFrames,
      firstPayload_block_append,afterFirstBlock_block_append,ih]

theorem dropFrames_stream_append (xs ys : List Binary) :
    dropFrames xs.length (stream (xs ++ ys)) = stream ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,stream_cons,dropFrames,
      afterFirstBlock_block_append,ih]

theorem dropFrames_length_le (n : ℕ) (b : Binary) : (dropFrames n b).length ≤ b.length := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (ih _).trans (BinaryNaturalPower.afterFirstBlock_length_le _)

def tagOf (b : Binary) : Binary := firstPayload (firstPayload (workOf b))
def framePayload (b : Binary) : Binary := secondPayload (firstPayload (workOf b))
def depthOf (b : Binary) : Binary := clip (capOf b) (firstPayload (framePayload b))
def targetOf (b : Binary) : Binary := clip (capOf b) (secondPayload (framePayload b))
def restWork (b : Binary) : Binary := afterFirstBlock (workOf b)

theorem bitPolyTime_tagOf : BitPolyTime tagOf :=
  bitPolyTime_firstPayload.comp (bitPolyTime_firstPayload.comp bitPolyTime_workOf)
theorem bitPolyTime_framePayload : BitPolyTime framePayload :=
  bitPolyTime_secondPayload.comp (bitPolyTime_firstPayload.comp bitPolyTime_workOf)
theorem bitPolyTime_depthOf : BitPolyTime depthOf :=
  bitPolyTime_clip bitPolyTime_capOf (bitPolyTime_firstPayload.comp bitPolyTime_framePayload)
theorem bitPolyTime_targetOf : BitPolyTime targetOf :=
  bitPolyTime_clip bitPolyTime_capOf (bitPolyTime_secondPayload.comp bitPolyTime_framePayload)
theorem bitPolyTime_restWork : BitPolyTime restWork := bitPolyTime_afterFirstBlock.comp bitPolyTime_workOf

def enterWork (b : Binary) : Binary :=
  block (enter (depthOf b).tail (targetOf b)) ++
    (block (fork (depthOf b).tail (targetOf b)) ++ restWork b)

def baseValue {k : ℕ} (p : Calls k) (b : Binary) : Binary :=
  clip (capOf b) (p.base (pack (contextOf b) (targetOf b)))

def nextBranch {k : ℕ} (p : Calls k) (i : Fin k) (b : Binary) : Binary :=
  enter (depthOf b) (clip (capOf b)
    (p.child i (childRequest (contextOf b) (depthOf b) (targetOf b) (firstPayload (valuesOf b)))))

def forkWork {k : ℕ} (p : Calls k) (b : Binary) : Binary :=
  familyStream k (nextBranch p) b ++ (block join ++ restWork b)

def joinValue {k : ℕ} (p : Calls k) (b : Binary) : Binary :=
  clip (capOf b) (p.finish (pack (contextOf b) (takeFrames (k+1) (valuesOf b))))

theorem bitPolyTime_enterWork : BitPolyTime enterWork := by
  have hd := bitPolyTime_tail.comp bitPolyTime_depthOf
  unfold enterWork
  exact (BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_enter hd bitPolyTime_targetOf)).append
    ((BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_fork hd bitPolyTime_targetOf)).append
      bitPolyTime_restWork)

theorem bitPolyTime_baseValue {k : ℕ} {p : Calls k} (h : p.BitPolyTime) : BitPolyTime (baseValue p) :=
  bitPolyTime_clip bitPolyTime_capOf (h.1.comp (bitPolyTime_pack bitPolyTime_contextOf bitPolyTime_targetOf))

theorem bitPolyTime_nextBranch {k : ℕ} {p : Calls k} (h : p.BitPolyTime) (i : Fin k) :
    BitPolyTime (nextBranch p i) :=
  bitPolyTime_enter bitPolyTime_depthOf (bitPolyTime_clip bitPolyTime_capOf
    ((h.2.1 i).comp (bitPolyTime_childRequest bitPolyTime_contextOf bitPolyTime_depthOf bitPolyTime_targetOf
      (bitPolyTime_firstPayload.comp bitPolyTime_valuesOf))))

theorem bitPolyTime_forkWork {k : ℕ} {p : Calls k} (h : p.BitPolyTime) : BitPolyTime (forkWork p) := by
  unfold forkWork
  exact (bitPolyTime_familyStream _ _ (bitPolyTime_nextBranch h)).append
    ((bitPolyTime_const (block join)).append bitPolyTime_restWork)

theorem bitPolyTime_joinValue {k : ℕ} {p : Calls k} (h : p.BitPolyTime) : BitPolyTime (joinValue p) :=
  bitPolyTime_clip bitPolyTime_capOf (h.2.2.comp (bitPolyTime_pack bitPolyTime_contextOf
    ((bitPolyTime_takeFrames _).comp bitPolyTime_valuesOf)))

/-- Instructions are popped after reading the fixed tag.  A finished
state stutters for all remaining work tokens. -/
def step {k : ℕ} (p : Calls k) (b : Binary) : Binary :=
  if workOf b = [] then b
  else if tagOf b = [] then
    if depthOf b = [] then
      state (capOf b) (contextOf b) (restWork b) (block (baseValue p b) ++ valuesOf b)
    else state (capOf b) (contextOf b) (enterWork b) (valuesOf b)
  else if tagOf b = [true] then state (capOf b) (contextOf b) (forkWork p b) (valuesOf b)
  else state (capOf b) (contextOf b) (restWork b)
    (block (joinValue p b) ++ dropFrames (k+1) (valuesOf b))

theorem bitPolyTime_step {k : ℕ} {p : Calls k} (h : p.BitPolyTime) : BitPolyTime (step p) := by
  have hm := bitPolyTime_state bitPolyTime_capOf bitPolyTime_contextOf
    bitPolyTime_restWork ((BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_baseValue h)).append
      bitPolyTime_valuesOf)
  have he := bitPolyTime_state bitPolyTime_capOf bitPolyTime_contextOf
    bitPolyTime_enterWork bitPolyTime_valuesOf
  have hf := bitPolyTime_state bitPolyTime_capOf bitPolyTime_contextOf
    (bitPolyTime_forkWork h) bitPolyTime_valuesOf
  have hj := bitPolyTime_state bitPolyTime_capOf bitPolyTime_contextOf
    bitPolyTime_restWork ((BinaryCodecMachine.bitPolyTime_block.comp (bitPolyTime_joinValue h)).append
      ((bitPolyTime_dropFrames (k+1)).comp bitPolyTime_valuesOf))
  exact (bitPolyTime_eq_nil.comp bitPolyTime_workOf).ite bitPolyTime_id
    ((bitPolyTime_eq_nil.comp bitPolyTime_tagOf).ite
      ((bitPolyTime_eq_nil.comp bitPolyTime_depthOf).ite hm he)
      (((bitPolyTime_eq_fixed [true]).comp bitPolyTime_tagOf).ite hf hj))

end
end AdditiveDichotomyRebuild.BinaryBranchingRecursion
