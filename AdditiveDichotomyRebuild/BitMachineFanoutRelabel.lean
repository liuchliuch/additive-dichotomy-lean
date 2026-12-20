import AdditiveDichotomyRebuild.BitMachineCompositionCore

/-!
# Finite-label relabeling with a specified halt continuation

Only the finite control graph is changed. Stack operations, stack contents,
and registers are preserved exactly. Replacing a halt by a jump supplies
the continuation needed when two simulated machines retain both outputs.
-/
namespace AdditiveDichotomyRebuild.BitMachineFanoutRelabel

open Turing TM2 TM2.Stmt
set_option backward.isDefEq.respectTransparency false

variable {K Γ L L' σ : Type}

/-- Relabel goto targets and optionally continue instead of halting. -/
def relabel {K : Type} {Γ : K → Type} {L L' σ : Type}
    (labels : L → L') (done : Option L') : TM2.Stmt Γ L σ → TM2.Stmt Γ L' σ
  | .push k f q => .push k f (relabel labels done q)
  | .peek k f q => .peek k f (relabel labels done q)
  | .pop k f q => .pop k f (relabel labels done q)
  | .load f q => .load f (relabel labels done q)
  | .branch f q r => .branch f (relabel labels done q) (relabel labels done r)
  | .goto f => .goto (labels ∘ f)
  | .halt => match done with
    | none => .halt
    | some l => .goto (fun _ => l)

def relabelCfg {K : Type} {Γ : K → Type} {L L' σ : Type}
    (labels : L → L') (done : Option L') (c : TM2.Cfg Γ L σ) : TM2.Cfg Γ L' σ :=
  ⟨c.l.elim done (fun l => some (labels l)), c.var, c.stk⟩

theorem stepAux_relabel {K : Type} [DecidableEq K] {Γ : K → Type} {L L' σ : Type}
    (labels : L → L') (done : Option L') (q : TM2.Stmt Γ L σ)
    (state : σ) (store : ∀ k, List (Γ k)) :
    TM2.stepAux (relabel labels done q) state store =
      relabelCfg labels done (TM2.stepAux q state store) := by
  induction q generalizing state store with
  | push k f q ih => exact ih state (Function.update store k (f state :: store k))
  | peek k f q ih => exact ih (f state (store k).head?) store
  | pop k f q ih => exact ih (f state (store k).head?) (Function.update store k (store k).tail)
  | load f q ih => exact ih (f state) store
  | branch f q r ihq ihr => cases h : f state <;> simp [relabel, TM2.stepAux, h, ihq, ihr]
  | goto f => rfl
  | halt => cases done <;> rfl

end AdditiveDichotomyRebuild.BitMachineFanoutRelabel
