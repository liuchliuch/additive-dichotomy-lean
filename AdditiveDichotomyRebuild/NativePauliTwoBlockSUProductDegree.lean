import AdditiveDichotomyRebuild.NativePauliTwoBlockSUBinaryDegree
import AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductSimple

/-! The full binary degree bound for two actual special unitary cores.
Below four times the natural degree, a simple factor can see only one
side. A binary trace requires at least two such factors on each side. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductDegree

open Representation
open NativePauliTwoBlockSUScalarDescent NativePauliTwoBlockSUTraceWitness
open NativePauliTwoBlockSUBinaryDegree NativePauliTwoBlockSUProductSimple
open NativeCFSGUnitaryModularDegrees
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section TraceCost
variable {K G V : Type} [Field K] [CharP K 2] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private def traceDefect (f : Module.End K V) : K :=
  (LinearMap.trace K V f)^2 - LinearMap.trace K V f

@[simp] private theorem traceDefect_one : traceDefect (1 : Module.End K V) = 0 := by
  rw [traceDefect, LinearMap.trace_one, sub_eq_zero]
  exact map_natCast (frobenius K 2) _

private theorem traceDefect_exact {ρ : Representation K G V} (W : Subrepresentation ρ) (g : G) :
    traceDefect (ρ g) = traceDefect (W.toRepresentation g) + traceDefect (W.quotient g) := by
  simp only [traceDefect, trace_subrepresentation_quotient W g, add_pow_char]
  ring

private def cost (f : Module.End K V) : ℕ := by
  classical
  exact if f = 1 then 0 else if traceDefect f = 0 then 2 else 1

omit [CharP K 2] [FiniteDimensional K V] in
private theorem one_le_cost {f : Module.End K V} (h : f ≠ 1) : 1 ≤ cost f := by
  classical
  simp only [cost, ite_eq_right h]
  split <;> decide

omit [CharP K 2] [FiniteDimensional K V] in
private theorem cost_le_two (f : Module.End K V) : cost f ≤ 2 := by
  classical
  by_cases h : f = 1
  · simp [cost, h]
  · by_cases ht : traceDefect f = 0 <;> simp [cost, h, ht]

private theorem cost_le_sub_add_quot {ρ : Representation K G V} (W : Subrepresentation ρ)
    (g : G) (hg : g^3 = 1) :
    cost (ρ g) ≤ cost (W.toRepresentation g) + cost (W.quotient g) := by
  classical
  by_cases h : ρ g = 1
  · simp [cost,h]
  rcases action_sub_or_quot W hg h with hl | hr
  · by_cases hz : W.quotient g = 1
    · have ht := traceDefect_exact W g
      rw [hz, traceDefect_one, add_zero] at ht
      simp [cost, h, hl, hz, ht]
    · have h₁ := one_le_cost hl
      have h₂ := one_le_cost hz
      have h₃ := cost_le_two (ρ g)
      omega
  · by_cases hz : W.toRepresentation g = 1
    · have ht := traceDefect_exact W g
      rw [hz, traceDefect_one, zero_add] at ht
      simp [cost, h, hr, hz, ht]
    · have h₁ := one_le_cost hz
      have h₂ := one_le_cost hr
      have h₃ := cost_le_two (ρ g)
      omega

end TraceCost

section Product
variable {K F : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [Field F] [Finite F] [CharP F 2] {n : ℕ}

private abbrev S := StandardSU F n

variable [IsSimpleGroup (S (F := F) (n := n))]

omit [CharP K 2] [IsAlgClosed K] in
private theorem kills_detector_acts_trivially {U : Type} [AddCommGroup U] [Module K U]
    (ρ : Representation K (S (F := F) (n := n)) U)
    {g : S (F := F) (n := n)} (hg : g ≠ 1) (h : ρ g = 1) (a : S (F := F) (n := n)) :
    ρ a = 1 := by
  apply LinearMap.ext
  intro v
  change ρ a v = v
  by_contra hn
  exact (ne_one_at_detector ρ hg ⟨a,v,hn⟩) h

omit [CharP K 2] [IsAlgClosed K] in
private theorem irreducible_of_every_subrep_stable {G H U : Type} [Group G] [Group H]
    [AddCommGroup U] [Module K U]
    (ρ : Representation K G U) [IsIrreducible ρ] (τ : Representation K H U)
    (h : ∀ (W : Subrepresentation τ) (g : G) {v : U}, v ∈ W.toSubmodule →
      ρ g v ∈ W.toSubmodule) : IsIrreducible τ := by
  let : Nontrivial U := NativeCharacteristicPCore.representation_nontrivial ρ
  let : Nontrivial (Subrepresentation τ) := ⟨⊥,⊤,fun he => bot_ne_top
    (congrArg (fun W : Subrepresentation τ => W.toSubmodule) he :
      (⊥ : Submodule K U) = ⊤)⟩
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation ρ := ⟨W.toSubmodule, fun g _ hv => h W g hv⟩
  rcases eq_bot_or_eq_top W' with hb | ht
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun Z : Subrepresentation ρ => Z.toSubmodule) hb))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun Z : Subrepresentation ρ => Z.toSubmodule) ht))

private theorem simple_cost_bound {U : Type} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (hF : Nat.card F = 4) (hn : 9 ≤ n)
    (g : S (F := F) (n := n)) (hg : g^3 = 1)
    (ht₁ : (Matrix.trace (suNatural g))^2 ≠ Matrix.trace (suNatural g))
    (ht₂ : (Matrix.trace (suNatural g⁻¹))^2 ≠ Matrix.trace (suNatural g⁻¹))
    (ρ : Representation K (S (F := F) (n := n) × S (F := F) (n := n)) U)
    [IsIrreducible ρ] (hd : Module.finrank K U < 4*n) :
    n*(cost (ρ (g,1)) + cost (ρ (1,g))) ≤ Module.finrank K U := by
  classical
  let L : Representation K (S (F := F) (n := n)) U := ρ.comp (MonoidHom.inl _ _)
  let R : Representation K (S (F := F) (n := n)) U := ρ.comp (MonoidHom.inr _ _)
  have hg₁ := detector_ne_one ht₁
  have hg₅ : 5 ≤ n := by omega
  have hsmall : Module.finrank K U < n.choose 2 :=
    hd.trans_le (choose_two_ge_mul_width (k := 4) (by omega))
  have D : SimpleActionLowerBound (K := K) g n := simple_su_lower_bound hF hg₅ g
  by_cases hL : ρ (g,1) = 1 <;> by_cases hR : ρ (1,g) = 1
  · simp [cost,hL,hR]
  · let : IsIrreducible R := irreducible_of_every_subrep_stable ρ R (by
      rintro W ⟨a,b⟩ v hv
      have ha := kills_detector_acts_trivially L hg₁ hL a
      rw [← Prod.fst_mul_snd (a,b), map_mul]
      change L a (R b v) ∈ W.toSubmodule
      rw [ha]
      exact W.apply_mem_toSubmodule b hv)
    have htr := simple_su_trace_not_fixed hF hg₅ g ht₁ ht₂ R hR hsmall
    have he : traceDefect (ρ (1,g)) ≠ 0 := fun h => htr (sub_eq_zero.mp h)
    simpa [cost, hL, hR, he] using D R hR
  · let : IsIrreducible L := irreducible_of_every_subrep_stable ρ L (by
      rintro W ⟨a,b⟩ v hv
      have hb := kills_detector_acts_trivially R hg₁ hR b
      rw [← Prod.fst_mul_snd (a,b), map_mul]
      change L a (R b v) ∈ W.toSubmodule
      rw [hb]
      exact W.apply_mem_toSubmodule a hv)
    have htr := simple_su_trace_not_fixed hF hg₅ g ht₁ ht₂ L hL hsmall
    have he : traceDefect (ρ (g,1)) ≠ 0 := fun h => htr (sub_eq_zero.mp h)
    simpa [cost, hL, hR, he] using D L hL
  · have h := simpleProduct_finrank_ge_mul ρ g g hg D D hL hR
    have hn' : 4 ≤ n := by omega
    exact (not_le_of_gt hd) ((Nat.mul_le_mul_right n hn').trans h) |>.elim

private theorem small_cost_bound (hF : Nat.card F = 4) (hn : 9 ≤ n)
    (g : S (F := F) (n := n)) (hg : g^3 = 1)
    (ht₁ : (Matrix.trace (suNatural g))^2 ≠ Matrix.trace (suNatural g))
    (ht₂ : (Matrix.trace (suNatural g⁻¹))^2 ≠ Matrix.trace (suNatural g⁻¹))
    {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (ρ : Representation K (S (F := F) (n := n) × S (F := F) (n := n)) U)
    (hd : Module.finrank K U < 4*n) :
    n*(cost (ρ (g,1)) + cost (ρ (1,g))) ≤ Module.finrank K U := by
  classical
  suffices H : ∀ (d : ℕ) {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (σ : Representation K (S (F := F) (n := n) × S (F := F) (n := n)) V),
      Module.finrank K V = d → d < 4*n → n*(cost (σ (g,1)) + cost (σ (1,g))) ≤ d by
    exact H _ ρ rfl hd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ σ hd hdim
    by_cases hi : IsIrreducible σ
    · rw [← hd]
      exact simple_cost_bound hF hn g hg ht₁ ht₂ σ (by omega)
    by_cases h0 : σ (g,1) = 1 ∧ σ (1,g) = 1
    · simp [cost, h0.1, h0.2]
    let : Nontrivial V := by
      have h : ∃ x : _, σ x ≠ 1 := by
        by_contra h
        push Not at h
        exact h0 ⟨h (g,1),h (1,g)⟩
      obtain ⟨x,hx⟩ := h
      obtain ⟨v,hv⟩ : ∃ v, σ x v ≠ v := by
        by_contra hh
        push Not at hh
        exact hx (LinearMap.ext hh)
      exact ⟨σ x v,v,hv⟩
    let : Nontrivial (Subrepresentation σ) := ⟨⊥,⊤,fun he => bot_ne_top
      (congrArg (fun W : Subrepresentation σ => W.toSubmodule) he :
        (⊥ : Submodule K V) = ⊤)⟩
    obtain ⟨W,hb,ht⟩ : ∃ W : Subrepresentation σ, W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≠ ⊤ := by
      by_contra h
      push Not at h
      apply hi
      refine ⟨fun W => ?_⟩
      by_cases hb : W.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      · exact Or.inr (Subrepresentation.toSubmodule_injective (h W hb))
    have hlt := Submodule.finrank_lt ht
    have hpos : 0 < Module.finrank K W.toSubmodule :=
      Nat.pos_of_ne_zero (fun h => hb (Submodule.finrank_eq_zero.mp h))
    have hadd := W.toSubmodule.finrank_quotient_add_finrank
    have hsub := ih _ (by omega) W.toRepresentation rfl (by omega)
    have hquo := ih _ (by omega) W.quotient rfl (by omega)
    have hgl : (g,(1:S (F := F) (n := n)))^3 = 1 := Prod.ext hg (one_pow _)
    have hgr : ((1:S (F := F) (n := n)),g)^3 = 1 := Prod.ext (one_pow _) hg
    have hl := cost_le_sub_add_quot W (g,1) hgl
    have hr := cost_le_sub_add_quot W (1,g) hgr
    have hcost : cost (σ (g,1)) + cost (σ (1,g)) ≤
        (cost (W.toRepresentation (g,1)) + cost (W.toRepresentation (1,g))) +
        (cost (W.quotient (g,1)) + cost (W.quotient (1,g))) := by omega
    have hmul : n*(cost (σ (g,1)) + cost (σ (1,g))) ≤
        n*(cost (W.toRepresentation (g,1)) + cost (W.toRepresentation (1,g))) +
        n*(cost (W.quotient (g,1)) + cost (W.quotient (1,g))) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left n hcost
    exact hmul.trans ((Nat.add_le_add hsub hquo).trans (by omega))

/-- Every binary module nontrivial on each actual special unitary factor
has dimension at least four times the natural width. -/
theorem binary_su_product_finrank_ge_four
    (hF : Nat.card F = 4) (hn : 9 ≤ n)
    {V : Type} [AddCommGroup V] [Module Binary V] [FiniteDimensional Binary V]
    (ρ : Representation Binary (S (F := F) (n := n) × S (F := F) (n := n)) V)
    (hl : ∃ g v, ρ (g,1) v ≠ v) (hr : ∃ g v, ρ (1,g) v ≠ v) :
    4*n ≤ Module.finrank Binary V := by
  classical
  by_contra! hd
  obtain ⟨g,hcube,ht₁,ht₂⟩ := exists_su_trace_witness_inverse hF (n := n) (by omega)
  have h0 := detector_ne_one ht₁
  have hL := ne_one_at_detector (ρ.comp (MonoidHom.inl _ _)) h0 hl
  have hR := ne_one_at_detector (ρ.comp (MonoidHom.inr _ _)) h0 hr
  let σ := extendBinary ρ
  have hσL : σ (g,1) ≠ 1 := extendBinary_ne_one ρ (g,1) hL
  have hσR : σ (1,g) ≠ 1 := extendBinary_ne_one ρ (1,g) hR
  have hdim : Module.finrank BinaryClosure (BinaryClosure ⊗[Binary] V) < 4*n := by
    rwa [Module.finrank_baseChange]
  have h := small_cost_bound hF hn g hcube ht₁ ht₂ σ hdim
  have hl0 : traceDefect (σ (g,1)) = 0 := sub_eq_zero.mpr (extendBinary_trace_fixed ρ (g,1))
  have hr0 : traceDefect (σ (1,g)) = 0 := sub_eq_zero.mpr (extendBinary_trace_fixed ρ (1,g))
  have hh : n*(2+2) ≤ Module.finrank BinaryClosure (BinaryClosure ⊗[Binary] V) := by
    simpa only [cost, ite_eq_right hσL, ite_eq_right hσR, ite_eq_left hl0, ite_eq_left hr0] using h
  omega

end Product
end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductDegree
