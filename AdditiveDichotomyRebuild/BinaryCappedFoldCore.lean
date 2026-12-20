import AdditiveDichotomyRebuild.BinaryTakeByLength

/-! Capped state folds. Configuration and a physical size-bound word are
retained while an item stream is consumed. Every call to the source update
is followed by a real prefix-copy machine; thus even malformed computations
have uniformly bounded states, independently of the source's growth. -/
namespace AdditiveDichotomyRebuild.BinaryCappedFold

open ComputationalBitModel BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryFramedListFold (stream length_le_stream_length)

def state (config cap data rest : Binary) : Binary :=
  pack config (pack cap (pack data rest))

def config (bits : Binary) : Binary := firstPayload bits
def cap (bits : Binary) : Binary := firstPayload (secondPayload bits)
def data (bits : Binary) : Binary := firstPayload (secondPayload (secondPayload bits))
def rest (bits : Binary) : Binary := secondPayload (secondPayload (secondPayload bits))

@[simp] theorem config_state (c b d r : Binary) : config (state c b d r) = c := by
  simp only [config, state, firstPayload_pack]
@[simp] theorem cap_state (c b d r : Binary) : cap (state c b d r) = b := by
  simp only [cap, state, firstPayload_pack, secondPayload_pack]
@[simp] theorem data_state (c b d r : Binary) : data (state c b d r) = d := by
  simp only [data, state, firstPayload_pack, secondPayload_pack]
@[simp] theorem rest_state (c b d r : Binary) : rest (state c b d r) = r := by
  simp only [rest, state, secondPayload_pack]

theorem state_length (c b d r : Binary) :
    (state c b d r).length = 2*c.length+4*b.length+8*d.length+8*r.length+14 := by
  simp only [state, pack, List.length_append, length_block]
  omega

def clip (data cap : Binary) : Binary := BinaryTakeByLength.takeByLength (pack data cap)

@[simp] theorem clip_formula (d b : Binary) : clip d b = d.take b.length :=
  BinaryTakeByLength.takeByLength_pack d b

theorem clip_length (d b : Binary) : (clip d b).length ≤ b.length := by
  rw [clip_formula, List.length_take]
  exact Nat.min_le_left _ _

theorem clip_eq {d b : Binary} (h : d.length ≤ b.length) : clip d b = d := by
  rw [clip_formula, List.take_of_length_le h]

def update (f : Binary → Binary) (c b d item : Binary) : Binary :=
  clip (f (pack c (pack d item))) b

def step (f : Binary → Binary) (bits : Binary) : Binary :=
  if rest bits = [] then state (config bits) (cap bits) (clip (data bits) (cap bits)) []
  else state (config bits) (cap bits)
    (update f (config bits) (cap bits) (data bits) (firstPayload (rest bits)))
    (afterFirstBlock (rest bits))

@[simp] theorem config_step (f : Binary → Binary) (bits : Binary) : config (step f bits) = config bits := by
  unfold step
  split_ifs <;> simp only [config_state]
@[simp] theorem cap_step (f : Binary → Binary) (bits : Binary) : cap (step f bits) = cap bits := by
  unfold step
  split_ifs <;> simp only [cap_state]

theorem data_step_length (f : Binary → Binary) (bits : Binary) :
    (data (step f bits)).length ≤ (cap bits).length := by
  unfold step
  split_ifs <;> simp only [data_state, update]
  all_goals exact clip_length _ _

theorem rest_step_length (f : Binary → Binary) (bits : Binary) :
    (rest (step f bits)).length ≤ (rest bits).length := by
  unfold step
  split_ifs <;> simp only [rest_state, List.length_nil]
  · omega
  · exact BinaryNaturalPower.afterFirstBlock_length_le _

theorem step_length (f : Binary → Binary) (bits : Binary) :
    (step f bits).length = 2*(config (step f bits)).length+4*(cap (step f bits)).length+
      8*(data (step f bits)).length+8*(rest (step f bits)).length+14 := by
  unfold step
  split_ifs <;> simp only [state_length,config_state,cap_state,data_state,rest_state]

@[simp] theorem config_iterate (f : Binary → Binary) (bits : Binary) (count : ℕ) :
    config ((step f)^[count] bits) = config bits := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply',config_step,ih]

@[simp] theorem cap_iterate (f : Binary → Binary) (bits : Binary) (count : ℕ) :
    cap ((step f)^[count] bits) = cap bits := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply',cap_step,ih]

theorem rest_iterate_length (f : Binary → Binary) (bits : Binary) (count : ℕ) :
    (rest ((step f)^[count] bits)).length ≤ (rest bits).length := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    exact (rest_step_length f _).trans ih

theorem fields_length_le (bits : Binary) :
    (config bits).length ≤ bits.length ∧ (cap bits).length ≤ bits.length ∧
      (data bits).length ≤ bits.length ∧ (rest bits).length ≤ bits.length := by
  have hfirst := BinaryNaturalPower.firstPayload_length_le
  have hsecond := BinaryNaturalPower.secondPayload_length_le
  exact ⟨hfirst bits, (hfirst _).trans (hsecond bits),
    (hfirst _).trans ((hsecond _).trans (hsecond bits)),
    (hsecond _).trans ((hsecond _).trans (hsecond bits))⟩

/-- The bound is independent of f and of the number of iterations. Its
source execution is charged later using the actual f machine. -/
theorem intermediateSize (f : Binary → Binary) :
    PolynomialIntermediateSize (step f) (22*Polynomial.X+14) := by
  intro bits count stage _
  have hs := fields_length_le bits
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  cases stage with
  | zero => simp; omega
  | succ stage =>
    have hd := data_step_length f ((step f)^[stage] bits)
    have hr := rest_iterate_length f bits (stage+1)
    rw [cap_iterate] at hd
    rw [Function.iterate_succ_apply'] at hr
    rw [Function.iterate_succ_apply',step_length,config_step,cap_step,config_iterate,cap_iterate]
    omega

def normalState (bits : Binary) : Binary :=
  state (config bits) (cap bits) (clip (data bits) (cap bits)) (rest bits)

def foldOutput (f : Binary → Binary) (bits : Binary) : Binary :=
  data (unaryIteration (step f)
    (pack (normalState bits) (BinaryUnaryLengthMachine.lengthClock (rest bits))))

theorem step_state_nil (f : Binary → Binary) (c b d : Binary) (h : d.length ≤ b.length) :
    step f (state c b d []) = state c b d [] := by
  simp only [step,rest_state,ite_true,config_state,cap_state,data_state,clip_eq h]

theorem step_state_cons (f : Binary → Binary) (c b d item : Binary) (items : List Binary) :
    step f (state c b d (stream (item::items))) =
      state c b (update f c b d item) (stream items) := by
  have hn : block item ++ stream items ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,length_block,List.length_nil] at hl
    omega
  simp only [step,rest_state,BinaryFramedListFold.stream_cons,hn,ite_false,
    config_state,cap_state,data_state,firstPayload_block_append,afterFirstBlock_block_append]

theorem iterate_state (f : Binary → Binary) (c b d : Binary) (items : List Binary)
    (count : ℕ) (hd : d.length ≤ b.length) :
    (step f)^[count] (state c b d (stream items)) =
      state c b ((items.take count).foldl (update f c b) d) (stream (items.drop count)) := by
  induction count generalizing d items with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply]
    cases items with
    | nil =>
      rw [BinaryFramedListFold.stream_nil,step_state_nil f c b d hd]
      simpa using ih d [] hd
    | cons item items =>
      have hs : (update f c b d item).length ≤ b.length := clip_length _ _
      rw [step_state_cons,ih (update f c b d item) items hs]
      simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]

theorem foldOutput_state (f : Binary → Binary) (c b d : Binary) (items : List Binary)
    (hd : d.length ≤ b.length) :
    foldOutput f (state c b d (stream items)) = items.foldl (update f c b) d := by
  simp only [foldOutput,normalState,config_state,cap_state,data_state,rest_state,clip_eq hd,
    unaryIteration,firstPayload_pack,secondPayload_pack,BinaryUnaryLengthMachine.lengthClock_length,
    iterate_state f c b d items _ hd]
  rw [List.take_of_length_le (length_le_stream_length items)]

end AdditiveDichotomyRebuild.BinaryCappedFold
