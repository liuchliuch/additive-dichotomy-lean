import AdditiveDichotomyRebuild.ComputationalBitModel

/-!
# Disjoint finite-machine embeddings for sequential composition

The two source machines keep disjoint stacks and registers. A Boolean
scratch stack and two transfer labels connect them. The first machine's
halt statement becomes a jump to the first transfer label; the second
machine's halt remains the true halt. These translations preserve every
successful source transition and its exact number of label steps.
-/
namespace AdditiveDichotomyRebuild.BitMachineCompositionCore

open ComputationalBitModel Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

abbrev Stack (M N : FinTM2) := M.K ⊕ (Unit ⊕ N.K)
abbrev Label (M N : FinTM2) := M.Λ ⊕ (Bool ⊕ N.Λ)
abbrev State (M N : FinTM2) := M.σ × (N.σ × Option Bool)

def Alphabet (M N : FinTM2) : Stack M N → Type
  | .inl k => M.Γ k
  | .inr (.inl _) => Bool
  | .inr (.inr k) => N.Γ k

abbrev Statement (M N : FinTM2) := TM2.Stmt (Alphabet M N) (Label M N) (State M N)
abbrev Config (M N : FinTM2) := TM2.Cfg (Alphabet M N) (Label M N) (State M N)

def tape (M N : FinTM2) (a : ∀ k, List (M.Γ k)) (scratch : Binary)
    (b : ∀ k, List (N.Γ k)) : ∀ k : Stack M N, List (Alphabet M N k)
  | .inl k => a k
  | .inr (.inl _) => scratch
  | .inr (.inr k) => b k

@[simp] theorem tape_first (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) (k : M.K) :
    tape M N a s b (.inl k) = a k := rfl

@[simp] theorem tape_scratch (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) :
    tape M N a s b (.inr (.inl ())) = s := rfl

@[simp] theorem tape_second (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) (k : N.K) :
    tape M N a s b (.inr (.inr k)) = b k := rfl

@[simp] theorem update_tape_first (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) (k : M.K) (v : List (M.Γ k)) :
    Function.update (tape M N a s b) (.inl k) v =
      tape M N (Function.update a k v) s b := by
  funext j
  rcases j with j | (_ | j)
  · by_cases h : j = k
    · subst j; simp
    · simp [Function.update, h, tape]
  · simp [Function.update, tape]
  · simp [Function.update, tape]

@[simp] theorem update_tape_second (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) (k : N.K) (v : List (N.Γ k)) :
    Function.update (tape M N a s b) (.inr (.inr k)) v =
      tape M N a s (Function.update b k v) := by
  funext j
  rcases j with j | (_ | j)
  · simp [Function.update, tape]
  · simp [Function.update, tape]
  · by_cases h : j = k
    · subst j; simp
    · simp [Function.update, h, tape]

@[simp] theorem update_tape_scratch (M N : FinTM2) (a : ∀ k, List (M.Γ k))
    (s : Binary) (b : ∀ k, List (N.Γ k)) (v : Binary) :
    Function.update (tape M N a s b) (.inr (.inl ())) v = tape M N a v b := by
  funext j
  rcases j with j | (_ | j) <;> simp [Function.update, tape]

def liftFirst (M N : FinTM2) : M.Stmt → Statement M N
  | .push k f q => .push (.inl k) (fun st => f st.1) (liftFirst M N q)
  | .peek k f q => .peek (.inl k) (fun st v => (f st.1 v, st.2)) (liftFirst M N q)
  | .pop k f q => .pop (.inl k) (fun st v => (f st.1 v, st.2)) (liftFirst M N q)
  | .load f q => .load (fun st => (f st.1, st.2)) (liftFirst M N q)
  | .branch f q r => .branch (fun st => f st.1) (liftFirst M N q) (liftFirst M N r)
  | .goto f => .goto (fun st => .inl (f st.1))
  | .halt => .goto (fun _ => .inr (.inl false))

def liftSecond (M N : FinTM2) : N.Stmt → Statement M N
  | .push k f q => .push (.inr (.inr k)) (fun st => f st.2.1) (liftSecond M N q)
  | .peek k f q => .peek (.inr (.inr k))
      (fun st v => (st.1, f st.2.1 v, st.2.2)) (liftSecond M N q)
  | .pop k f q => .pop (.inr (.inr k))
      (fun st v => (st.1, f st.2.1 v, st.2.2)) (liftSecond M N q)
  | .load f q => .load (fun st => (st.1, f st.2.1, st.2.2)) (liftSecond M N q)
  | .branch f q r => .branch (fun st => f st.2.1) (liftSecond M N q) (liftSecond M N r)
  | .goto f => .goto (fun st => .inr (.inr (f st.2.1)))
  | .halt => .halt

def embedFirst (M N : FinTM2) (c : M.Cfg) (other : N.σ × Option Bool)
    (scratch : Binary) (b : ∀ k, List (N.Γ k)) : Config M N :=
  ⟨some (c.l.elim (.inr (.inl false)) Sum.inl), (c.var, other), tape M N c.stk scratch b⟩

def embedSecond (M N : FinTM2) (firstState : M.σ) (a : ∀ k, List (M.Γ k))
    (scratch : Binary) (flag : Option Bool) (c : N.Cfg) : Config M N :=
  ⟨c.l.map (fun l => .inr (.inr l)), (firstState, c.var, flag), tape M N a scratch c.stk⟩

theorem stepAux_liftFirst (M N : FinTM2) (q : M.Stmt) (v : M.σ)
    (a : ∀ k, List (M.Γ k)) (other : N.σ × Option Bool)
    (scratch : Binary) (b : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftFirst M N q) (v, other) (tape M N a scratch b) =
      embedFirst M N (TM2.stepAux q v a) other scratch b := by
  induction q generalizing v a with
  | push k f q ih => simpa [liftFirst, TM2.stepAux] using ih v (Function.update a k (f v :: a k))
  | peek k f q ih => simpa [liftFirst, TM2.stepAux] using ih (f v (a k).head?) a
  | pop k f q ih => simpa [liftFirst, TM2.stepAux] using ih (f v (a k).head?) (Function.update a k (a k).tail)
  | load f q ih => simpa [liftFirst, TM2.stepAux] using ih (f v) a
  | branch f q r ihq ihr => cases h : f v <;> simp [liftFirst, TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

theorem stepAux_liftSecond (M N : FinTM2) (q : N.Stmt) (v : N.σ)
    (b : ∀ k, List (N.Γ k)) (firstState : M.σ) (a : ∀ k, List (M.Γ k))
    (scratch : Binary) (flag : Option Bool) :
    TM2.stepAux (liftSecond M N q) (firstState, v, flag) (tape M N a scratch b) =
      embedSecond M N firstState a scratch flag (TM2.stepAux q v b) := by
  induction q generalizing v b with
  | push k f q ih => simpa [liftSecond, TM2.stepAux] using ih v (Function.update b k (f v :: b k))
  | peek k f q ih => simpa [liftSecond, TM2.stepAux] using ih (f v (b k).head?) b
  | pop k f q ih => simpa [liftSecond, TM2.stepAux] using ih (f v (b k).head?) (Function.update b k (b k).tail)
  | load f q ih => simpa [liftSecond, TM2.stepAux] using ih (f v) b
  | branch f q r ihq ihr => cases h : f v <;> simp [liftSecond, TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => rfl

/-- The copy labels are left as an actual finite program parameter here;
source simulation does not execute them. -/
def program (M N : FinTM2) (copy : Bool → Statement M N) : Label M N → Statement M N
  | .inl l => liftFirst M N (M.m l)
  | .inr (.inl phase) => copy phase
  | .inr (.inr l) => liftSecond M N (N.m l)

theorem step_embedFirst (M N : FinTM2) (copy : Bool → Statement M N)
    (c d : M.Cfg) (h : M.step c = some d) (other : N.σ × Option Bool)
    (scratch : Binary) (b : ∀ k, List (N.Γ k)) :
    TM2.step (program M N copy) (embedFirst M N c other scratch b) =
      some (embedFirst M N d other scratch b) := by
  rcases c with ⟨l, v, a⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hd : TM2.stepAux (M.m l) v a = d := Option.some.inj h
      subst d
      exact congrArg some (stepAux_liftFirst M N (M.m l) v a other scratch b)

theorem step_embedSecond (M N : FinTM2) (copy : Bool → Statement M N)
    (c d : N.Cfg) (h : N.step c = some d) (firstState : M.σ)
    (a : ∀ k, List (M.Γ k)) (scratch : Binary) (flag : Option Bool) :
    TM2.step (program M N copy) (embedSecond M N firstState a scratch flag c) =
      some (embedSecond M N firstState a scratch flag d) := by
  rcases c with ⟨l, v, b⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hd : TM2.stepAux (N.m l) v b = d := Option.some.inj h
      subst d
      exact congrArg some (stepAux_liftSecond M N (N.m l) v b firstState a scratch flag)

/-- Successful exact finite traces transport through a transition simulation.
No relation is required after the final halt state has been reached. -/
theorem iterate_simulation {A B : Type*} (f : A → Option A) (g : B → Option B)
    (embed : A → B)
    (step : ∀ a a', f a = some a' → g (embed a) = some (embed a'))
    (n : ℕ) (a a' : A)
    (h : (fun c => c.bind f)^[n] (some a) = some a') :
    (fun c => c.bind g)^[n] (some (embed a)) = some (embed a') := by
  induction n generalizing a with
  | zero =>
      have he : a = a' := Option.some.inj h
      subst a
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      cases hs : f a with
      | none =>
          have hn : ∀ m : ℕ, (fun c => c.bind f)^[m] none = none := by
            intro m
            induction m with
            | zero => rfl
            | succ m hm => simp only [Function.iterate_succ_apply', hm, Option.bind_none]
          simp only [Option.bind_some, hs, hn] at h
          cases h
      | some next =>
          simp only [Option.bind_some, hs] at h
          simp only [Option.bind_some, step a next hs]
          exact ih next h

end AdditiveDichotomyRebuild.BitMachineCompositionCore
