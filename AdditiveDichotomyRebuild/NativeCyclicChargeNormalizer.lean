import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizerLocality
import Mathlib.Logic.Equiv.Fintype

/-! Spectator-independent pair and triple ratios give the exact product of
unary phases and the three collective charge phases. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NumberConservingTower ProjectiveTower MonomialCircuitEstimator
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem phase_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

def unaryProduct {n : ℕ} (z : Fin n → ℂ) (x : Bits n) : ℂ :=
  ∏ i, z i ^ (x i).val

theorem unaryProduct_phase {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (x : Bits n) : ‖unaryProduct z x‖ = 1 := by
  simp [unaryProduct, norm_prod, norm_pow, hz]

def oneHot {n : ℕ} (i : Fin n) : Bits n := fun j => if j = i then 1 else 0

@[simp] theorem unaryProduct_oneHot {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    unaryProduct z (oneHot i) = z i := by
  classical
  unfold unaryProduct
  rw [Finset.prod_eq_single i]
  · simp [oneHot]
  · intro j _ hj
    simp [oneHot, hj]
  · simp

private theorem unaryProduct_split {n r : ℕ} (z : Fin n → ℂ)
    (p : Placement r n) (x : Bits n) (u : Bits r) :
    unaryProduct z (fillPlacement p x u) =
      (∏ i : Fin r, z (p i) ^ (u i).val) *
        (∏ j : OffWire p, z j.val ^ (x j.val).val) := by
  rw [unaryProduct, ← (Equiv.prod_comp (placementWireEquiv p)
    (fun i => z i ^ (fillPlacement p x u i).val)), Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    change z (p i) ^ (restrict p (fillPlacement p x u) i).val = _
    rw [restrict_fillPlacement]
  · apply Finset.prod_congr rfl
    intro i _
    change z i.val ^ (fillPlacement p x u i.val).val = _
    rw [fillPlacement_agreeOff p x u i.val i.property]

theorem unaryProduct_spectatorRatios {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) : SpectatorRatios (unaryProduct z) := by
  intro r _ p u v _ x y
  have hn (w : Bits n) : (∏ j : OffWire p, z j.val ^ (w j.val).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (phase_ne_zero (hz j.val)))
  rw [unaryProduct_split z p x u, unaryProduct_split z p x v,
    unaryProduct_split z p y u, unaryProduct_split z p y v, mul_div_mul_right _ _ (hn x),
    mul_div_mul_right _ _ (hn y)]

private theorem spectatorRatios_div {n : ℕ} {f g : Bits n → ℂ}
    (hf : SpectatorRatios f) (hg : SpectatorRatios g) :
    SpectatorRatios (fun x => f x / g x) := by
  intro r hr p u v huv x y
  have hdiv (a b c d : ℂ) : a / b / (c / d) = a / c / (b / d) := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  change f (fillPlacement p x u) / g (fillPlacement p x u) /
      (f (fillPlacement p x v) / g (fillPlacement p x v)) =
      f (fillPlacement p y u) / g (fillPlacement p y u) /
        (f (fillPlacement p y v) / g (fillPlacement p y v))
  rw [hdiv (f (fillPlacement p x u)), hdiv (f (fillPlacement p y u)),
    hf r hr p u v huv x y, hg r hr p u v huv x y]

def pairPorts {n : ℕ} (i j : Fin n) (h : i ≠ j) : Placement 2 n where
  toFun a := ![i,j] a
  inj' a b hab := by fin_cases a <;> fin_cases b <;> simp_all

@[simp] theorem pairPorts_zero {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    pairPorts i j h 0 = i := rfl

@[simp] theorem pairPorts_one {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    pairPorts i j h 1 = j := rfl

private theorem oneHot_weight {n : ℕ} (i : Fin n) : weight (oneHot i) = 1 := by
  classical
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp [oneHot]
  · intro j _ hj
    simp [oneHot, hj]
  · simp

private theorem fill_pair_oneHot {n : ℕ} (i j : Fin n) (h : i ≠ j) (a : Fin 2) :
    fillPlacement (pairPorts i j h) (vacuum n) (oneHot a) =
      oneHot (pairPorts i j h a) := by
  apply eq_of_restrict_eq_of_agreeOff
  · rw [restrict_fillPlacement]
    funext b
    simp [restrict, oneHot, (pairPorts i j h).injective.eq_iff]
  · intro w hw
    rw [fillPlacement_agreeOff _ _ _ w hw]
    have hn : w ≠ pairPorts i j h a := fun he => hw ⟨a, he.symm⟩
    simp [oneHot, vacuum, hn]

/-- After normalizing the one-excitation states, every exchange of two wires
fixes the phase, for every assignment on the other wires. -/
private theorem invariant_swap {n : ℕ} {g : Bits n → ℂ}
    (hg : ∀ x, ‖g x‖ = 1) (hlocal : SpectatorRatios g)
    (hone : ∀ i, g (oneHot i) = 1)
    (i j : Fin n) (hij : i ≠ j) (x : Bits n) :
    g (wireAction (Equiv.swap i j) x) = g x := by
  classical
  let p := pairPorts i j hij
  let y := wireAction (Equiv.swap i j) x
  have hyi : y i = x j := by simp [y]
  have hyj : y j = x i := by simp [y]
  have hoff : AgreeOff p y x := by
    intro w hw
    have hi : w ≠ i := fun he => hw ⟨0, he.symm⟩
    have hj : w ≠ j := fun he => hw ⟨1, he.symm⟩
    simp [y, Equiv.swap_apply_of_ne_of_ne hi hj]
  have equalBits (h : x i = x j) : y = x := by
    apply eq_of_restrict_eq_of_agreeOff _ hoff
    funext w
    fin_cases w
    · simpa [restrict,p,hyi] using h.symm
    · simpa [restrict,p,hyj] using h
  have unequalBits (a b : Fin 2) (hu : restrict p y = oneHot a)
      (hv : restrict p x = oneHot b) : g y = g x := by
    have hq : charge (oneHot a) = charge (oneHot b) := by simp [charge, oneHot_weight]
    have he := hlocal 2 (by decide) p (oneHot a) (oneHot b) hq x (vacuum n)
    rw [← hu, fillPlacement_restrict p x y hoff, ← hv,
      fillPlacement_restrict p x x (by intro _ _; rfl), hu, hv] at he
    rw [fill_pair_oneHot i j hij a, fill_pair_oneHot i j hij b, hone, hone, div_self one_ne_zero] at he
    exact (div_eq_one_iff_eq (phase_ne_zero (hg x))).mp he
  change g y = g x
  have hb (b : Bit) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb (x i) with hi | hi <;> rcases hb (x j) with hj | hj
  · rw [equalBits (hi.trans hj.symm)]
  · apply unequalBits 0 1 <;> funext w <;> fin_cases w <;>
      simp [restrict, p, oneHot, hyi, hyj, hi, hj]
  · apply unequalBits 1 0 <;> funext w <;> fin_cases w <;>
      simp [restrict, p, oneHot, hyi, hyj, hi, hj]
  · rw [equalBits (hi.trans hj.symm)]

private theorem weight_card_ones {n : ℕ} (x : Bits n) :
    weight x = Fintype.card {i : Fin n // x i = 1} := by
  rw [Fintype.card_subtype, weight]
  calc
    _ = ∑ i : Fin n, if x i = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have h (b : Bit) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases h (x i) with h | h <;> simp [h]
    _ = _ := by simp

theorem exists_wireAction_of_weight_eq {n : ℕ} {x y : Bits n} (h : weight x = weight y) :
    ∃ σ : Equiv.Perm (Fin n), wireAction σ x = y := by
  classical
  rw [weight_card_ones, weight_card_ones] at h
  obtain ⟨e⟩ := Fintype.card_eq.mp h
  refine ⟨e.extendSubtype, ?_⟩
  funext j
  let i := e.extendSubtype.symm j
  have hi : e.extendSubtype i = j := e.extendSubtype.apply_symm_apply j
  change x i = y j
  by_cases hx : x i = 1
  · rw [hx]
    simpa only [hi] using (e.extendSubtype_mem i hx).symm
  · have hy : y j ≠ 1 := by simpa only [hi] using e.extendSubtype_not_mem i hx
    have hb (b : Bit) (hb : b ≠ 1) : b = 0 := by fin_cases b <;> simp_all
    rw [hb _ hx, hb _ hy]

private theorem weightInvariant {n : ℕ} {g : Bits n → ℂ}
    (hg : ∀ x, ‖g x‖ = 1) (hlocal : SpectatorRatios g)
    (hone : ∀ i, g (oneHot i) = 1) {x y : Bits n} (h : weight x = weight y) :
    g y = g x := by
  obtain ⟨σ,rfl⟩ := exists_wireAction_of_weight_eq h
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rfl
  | swap_mul σ i j hij ih =>
    change g (wireAction (Equiv.swap i j) (wireAction σ x)) = g x
    rw [invariant_swap hg hlocal hone i j hij]
    exact ih (weight_wireAction σ x).symm

private def initialBits (n w : ℕ) : Bits n := fun i => if i.val < w then 1 else 0

@[simp] private theorem weight_initialBits (n w : ℕ) (h : w ≤ n) :
    weight (initialBits n w) = w := by
  induction n generalizing w with
  | zero =>
    have hw : w = 0 := by omega
    subst w
    simp [weight, initialBits]
  | succ n ih =>
    cases w with
    | zero => simp [weight, initialBits]
    | succ w =>
      have h₁ : (initialBits (n+1) (w+1) 0).val = 1 := by simp [initialBits]
      have he (i : Fin n) : initialBits (n+1) (w+1) i.succ = initialBits n w i := by
        simp [initialBits]
      rw [weight, Fin.sum_univ_succ, h₁]
      simp only [he]
      change 1 + weight (initialBits n w) = w+1
      rw [ih w (by omega), Nat.add_comm]

private theorem weight_le_width {n : ℕ} (x : Bits n) : weight x ≤ n := by
  rw [weight_card_ones]
  exact (Fintype.card_subtype_le (fun i => x i = 1)).trans_eq (Fintype.card_fin n)

private theorem weight_append {n m : ℕ} (x : Bits n) (y : Bits m) :
    weight (Fin.append x y) = weight x + weight y := by
  simp only [weight, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def leadingThree (m : ℕ) : Placement 3 (3+m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective 3 m⟩

private theorem fill_leadingThree {m : ℕ} (x : Bits 3) (y : Bits m) (u : Bits 3) :
    fillPlacement (leadingThree m) (Fin.append x y) u = Fin.append u y := by
  apply eq_of_restrict_eq_of_agreeOff
  · rw [restrict_fillPlacement]
    funext i
    exact (Fin.append_left _ _ i).symm
  · intro i hi
    rw [fillPlacement_agreeOff _ _ _ i hi]
    induction i using Fin.addCases with
    | left i => exact False.elim (hi ⟨i, rfl⟩)
    | right i => rw [Fin.append_right, Fin.append_right]

private theorem norm_pow_eq_one {a : ℂ} (h : ‖a ^ 3‖ = 1) : ‖a‖ = 1 := by
  rw [norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by decide)).mp h

private theorem periodic_phase {g : ℕ → ℂ} {c : ℂ} {n : ℕ}
    (hg : ∀ w, ‖g w‖ = 1) (hc : ‖c‖ = 1)
    (step : ∀ w, w+3 ≤ n → g (w+3) = c * g w) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ t : Fin 3 → ℂ, (∀ r, ‖t r‖ = 1) ∧
      ∀ w, w ≤ n → g w = a ^ w * t ⟨w%3, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 3) (by decide)
  have hna : ‖a‖ = 1 := norm_pow_eq_one (ha ▸ hc)
  let t : Fin 3 → ℂ := fun r => g r.val / a ^ r.val
  refine ⟨a, hna, t, fun r => by simp [t, norm_pow, hg, hna], ?_⟩
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases h : w < 3
    · simp [t, Nat.mod_eq_of_lt h, mul_div_cancel₀ _ (pow_ne_zero _ (phase_ne_zero hna))]
    · let s := w-3
      have hws : s+3 = w := by dsimp [s]; omega
      have hmod : (s+3)%3 = s%3 := by omega
      have hidx : (⟨(s+3)%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
          ⟨s%3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
      rw [← hws, step s (hws ▸ hw), ih s (by omega) (by omega), pow_add, ← ha, hidx]
      ring

/-- Exact diagonal factorization in the common unary charge basis. The pair
matrix units remove individual phases and the triple matrix units supply
the remaining recurrence with period three after one common unary phase. -/
theorem factor_spectatorRatios {n : ℕ} (hn : 3 ≤ n) {f : Bits n → ℂ}
    (hf : ∀ x, ‖f x‖ = 1) (hlocal : SpectatorRatios f) :
    ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧
      ∃ t : Fin 3 → ℂ, (∀ r, ‖t r‖ = 1) ∧ ∀ x,
        f x = unaryProduct z x * t ⟨charge x, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let z₀ : Fin (3+m) → ℂ := fun i => f (oneHot i)
  let f₀ : Bits (3+m) → ℂ := fun x => f x / unaryProduct z₀ x
  have hz₀ (i : Fin (3+m)) : ‖z₀ i‖ = 1 := hf _
  have hf₀ (x : Bits (3+m)) : ‖f₀ x‖ = 1 := by
    simp [f₀, hf, unaryProduct_phase z₀ hz₀]
  have hone (i : Fin (3+m)) : f₀ (oneHot i) = 1 := by
    simp [f₀, z₀, div_self (phase_ne_zero (hf (oneHot i)))]
  have hlocal₀ : SpectatorRatios f₀ :=
    spectatorRatios_div hlocal (unaryProduct_spectatorRatios z₀ hz₀)
  let g : ℕ → ℂ := fun w => f₀ (initialBits (3+m) w)
  have hg (w : ℕ) : ‖g w‖ = 1 := hf₀ _
  have hweight (x : Bits (3+m)) : f₀ x = g (weight x) := by
    apply weightInvariant hf₀ hlocal₀ hone
    rw [weight_initialBits _ _ (weight_le_width x)]
  let u : Bits 3 := fun _ => 1
  let v : Bits 3 := vacuum 3
  have hu : weight u = 3 := by simp [u, weight]
  have hv : weight v = 0 := weight_vacuum 3
  have hq : charge u = charge v := by simp [charge, hu, hv]
  let c := g 3 / g 0
  have hc : ‖c‖ = 1 := by simp [c, hg]
  have step (s : ℕ) (hs : s+3 ≤ 3+m) : g (s+3) = c * g s := by
    have fs (j : ℕ) (hj : j ≤ m) :
        f₀ (Fin.append u (initialBits m j)) / f₀ (Fin.append v (initialBits m j)) =
          g (j+3) / g j := by
      rw [hweight, hweight, weight_append, weight_append, hu, hv, weight_initialBits _ _ hj,
        zero_add, Nat.add_comm 3 j]
    have he := hlocal₀ 3 le_rfl (leadingThree m) u v hq
      (Fin.append v (initialBits m s)) (Fin.append v (initialBits m 0))
    simp only [fill_leadingThree] at he
    rw [fs s (by omega), fs 0 (Nat.zero_le m), zero_add] at he
    exact (div_eq_iff (phase_ne_zero (hg s))).mp he
  obtain ⟨a,ha,t,ht,hform⟩ := periodic_phase hg hc step
  refine ⟨fun i => a*z₀ i, fun i => by simp [ha, hz₀], t, ht, ?_⟩
  intro x
  have hp : unaryProduct (fun i => a*z₀ i) x = a ^ weight x * unaryProduct z₀ x := by
    simp only [unaryProduct, mul_pow, Finset.prod_mul_distrib, weight, Finset.prod_pow_eq_pow_sum]
  have he : f x = f₀ x * unaryProduct z₀ x := by
    dsimp [f₀]
    rw [div_mul_cancel₀ _ (phase_ne_zero (unaryProduct_phase z₀ hz₀ x))]
  rw [he, hweight, hform (weight x) (weight_le_width x), hp]
  unfold charge
  ring

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
