import AdditiveDichotomyRebuild.RandomizedBitMachineComposition
import AdditiveDichotomyRebuild.RandomizedBitMachinePreprocessing
import AdditiveDichotomyRebuild.DyadicSamplingApproximation
import Mathlib.Logic.Equiv.Fin.Basic

/-! Physical consecutive blocks of one finite fair seed. All product laws
below are obtained from explicit bijections of finite bitstrings. -/
namespace AdditiveDichotomyRebuild.BinaryProductBernoulliSampler
noncomputable section
attribute [local instance] Classical.propDecidable
open ComputationalBitModel DyadicSamplingApproximation
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Wire-major blocks: bit `j` of wire `i` is bit `l*i+j`. -/
def blockEquiv (n l : ℕ) : Seed (n*l) ≃ (Fin n → Seed l) where
  toFun s i j := s (finProdFinEquiv (i,j))
  invFun s k := s (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv s := by
    funext k
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv s := by
    funext i j
    simp only [Equiv.symm_apply_apply]

@[simp] theorem blockEquiv_apply (n l : ℕ) (s : Seed (n*l)) (i : Fin n) (j : Fin l) :
    blockEquiv n l s i j = s (finProdFinEquiv (i,j)) := rfl

/-- The bijection has exactly the consecutive-list interpretation consumed
by the actual prefix copier. -/
theorem seedBits_blocks (n l : ℕ) (s : Seed (n*l)) :
    seedBits s = (List.ofFn (fun i => seedBits (blockEquiv n l s i))).flatten := by
  simpa only [seedBits,blockEquiv,finProdFinEquiv,Equiv.coe_fn_mk,
    Nat.add_comm,Nat.mul_comm] using List.ofFn_mul s

def blockEventEquiv (n l : ℕ) (E : Fin n → Seed l → Prop) :
    {s : Seed (n*l) // ∀ i, E i (blockEquiv n l s i)} ≃
      ((i : Fin n) → {s : Seed l // E i s}) :=
  ((blockEquiv n l).subtypeEquiv (fun _ => Iff.rfl)).trans Equiv.subtypePiEquivPi

theorem blockEvent_card (n l : ℕ) (E : Fin n → Seed l → Prop) :
    Fintype.card {s : Seed (n*l) // ∀ i, E i (blockEquiv n l s i)} =
      ∏ i, Fintype.card {s : Seed l // E i s} := by
  classical
  rw [Fintype.card_congr (blockEventEquiv n l E), Fintype.card_pi]

/-- Independence is a finite-cardinality identity, not an input premise. -/
theorem fairProbability_blocks (n l : ℕ) (E : Fin n → Seed l → Prop) :
    fairProbability (n*l) (fun s => ∀ i, E i (blockEquiv n l s i)) =
      ∏ i, fairProbability l (E i) := by
  classical
  unfold fairProbability
  rw [Finset.prod_div_distrib]
  apply congrArg₂ (fun a b : ℝ => a/b)
  · norm_cast
    rw [← Fintype.card_pi]
    exact @Fintype.card_congr _ _
      (@Subtype.fintype (Seed (n*l)) (fun s => ∀ i, E i (blockEquiv n l s i))
        (fun _ => Classical.propDecidable _) inferInstance) _ (blockEventEquiv n l E)
  · simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
    rw [Nat.mul_comm]

/-- Separate a used prefix from the unused random suffix. -/
def prefixEquiv (a b : ℕ) : Seed (a+b) ≃ Seed a × Seed b where
  toFun s := (fun i => s (Fin.castAdd b i), fun j => s (Fin.natAdd a j))
  invFun s := Fin.addCases s.1 s.2
  left_inv s := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  right_inv s := by
    rcases s with ⟨s,t⟩
    ext i <;> simp

def prefixEventEquiv (a b : ℕ) (E : Seed a → Prop) :
    {s : Seed (a+b) // E ((prefixEquiv a b s).1)} ≃
      {s : Seed a // E s} × Seed b where
  toFun s := (⟨(prefixEquiv a b s.val).1,s.property⟩,(prefixEquiv a b s.val).2)
  invFun z := ⟨(prefixEquiv a b).symm (z.1.val,z.2),by simpa using z.1.property⟩
  left_inv s := by apply Subtype.ext; simp
  right_inv z := by ext <;> simp

theorem seedBits_prefix (a b : ℕ) (s : Seed (a+b)) :
    seedBits s = seedBits ((prefixEquiv a b s).1) ++ seedBits ((prefixEquiv a b s).2) := by
  simp only [seedBits,List.ofFn_add,prefixEquiv,Equiv.coe_fn_mk]
  congr 1

theorem fairProbability_prefix (a b : ℕ) (E : Seed a → Prop) :
    fairProbability (a+b) (fun s => E ((prefixEquiv a b s).1)) = fairProbability a E := by
  classical
  unfold fairProbability
  rw [Fintype.card_congr (prefixEventEquiv a b E),Fintype.card_prod]
  simp only [Seed,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

/-- The exact uniform law on all fixed-length bitstrings. -/
def seedLaw (l : ℕ) : FiniteLaw (Seed l) where
  mass _ := 1/(2:ℝ)^l
  nonneg _ := by positivity
  total := by simp [Seed]

/-- The law of an actual deterministic function on the finite seed bank. -/
def outputLaw {α : Type*} [Fintype α] (l : ℕ) (f : Seed l → α) : FiniteLaw α :=
  (seedLaw l).map f

theorem outputLaw_mass {α : Type*} [Fintype α] (l : ℕ) (f : Seed l → α) (a : α) :
    (outputLaw l f).mass a = fairProbability l (fun s => f s = a) := by
  classical
  simp only [outputLaw,FiniteLaw.map,seedLaw,fairProbability,Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [eq_comm,div_eq_mul_inv]

def bankSplitEquiv (used total : ℕ) (h : used ≤ total) :
    Seed total ≃ Seed used × Seed (total-used) :=
  (seedCastEquiv (Nat.add_sub_of_le h).symm).trans (prefixEquiv used (total-used))

theorem seedBits_bankSplit (used total : ℕ) (h : used ≤ total) (seed : Seed total) :
    seedBits seed = seedBits ((bankSplitEquiv used total h seed).1) ++
      seedBits ((bankSplitEquiv used total h seed).2) := by
  simpa only [bankSplitEquiv,Equiv.trans_apply,seedBits_seedCastEquiv] using
    seedBits_prefix used (total-used) (seedCastEquiv (Nat.add_sub_of_le h).symm seed)

/-- Exact marginalization of all unused physical random bits. -/
theorem outputLaw_bankSplit {α : Type*} [Fintype α] (used total : ℕ) (h : used ≤ total)
    (f : Seed used → α) :
    outputLaw total (fun seed => f (bankSplitEquiv used total h seed).1) = outputLaw used f := by
  apply FiniteLaw.ext
  intro a
  simp only [outputLaw_mass,bankSplitEquiv,Equiv.trans_apply]
  calc
    _ = fairProbability (used+(total-used))
        (fun seed => f ((prefixEquiv used (total-used) seed).1) = a) :=
      fairProbability_seedCast (Nat.add_sub_of_le h).symm
        (fun seed => f ((prefixEquiv used (total-used) seed).1) = a)
    _ = _ := fairProbability_prefix used (total-used) (fun seed => f seed = a)

/-- The simultaneous output law is exactly the product of its single-block laws. -/
theorem outputLaw_blocks {α : Type*} [Fintype α] (n l : ℕ)
    (f : Fin n → Seed l → α) :
    outputLaw (n*l) (fun s i => f i (blockEquiv n l s i)) =
      FiniteLaw.pi (fun i => outputLaw l (f i)) := by
  apply FiniteLaw.ext
  intro a
  simp only [outputLaw_mass,FiniteLaw.pi]
  rw [fairProbability_congr (n*l) (fun s => funext_iff)]
  exact fairProbability_blocks n l (fun i s => f i s = a i)

/-- Total variation errors add for the actual output map, with no
independent random-source premise. -/
theorem outputLaw_blocks_tv_le {α : Type*} [Fintype α] (n l : ℕ)
    (f : Fin n → Seed l → α) (p : Fin n → FiniteLaw α) :
    (outputLaw (n*l) (fun s i => f i (blockEquiv n l s i))).tv (FiniteLaw.pi p) ≤
      ∑ i, (outputLaw l (f i)).tv (p i) := by
  rw [outputLaw_blocks]
  exact FiniteLaw.tv_pi_le n _ _

theorem outputLaw_blocks_tv_le_mul {α : Type*} [Fintype α] (n l : ℕ)
    (f : Fin n → Seed l → α) (p : Fin n → FiniteLaw α) (ε : ℝ)
    (h : ∀ i, (outputLaw l (f i)).tv (p i) ≤ ε) :
    (outputLaw (n*l) (fun s i => f i (blockEquiv n l s i))).tv (FiniteLaw.pi p) ≤
      (n:ℝ)*ε := by
  calc
    _ ≤ ∑ i, (outputLaw l (f i)).tv (p i) := outputLaw_blocks_tv_le n l f p
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

end
end AdditiveDichotomyRebuild.BinaryProductBernoulliSampler
