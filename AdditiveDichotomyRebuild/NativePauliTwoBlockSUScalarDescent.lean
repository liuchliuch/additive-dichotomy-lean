import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegreesFundamental

/-! Trace descent for binary representations of a finite simple group.
The proof uses the actual invariant-subspace / quotient decomposition
and keeps composition factors valid in characteristic two. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUScalarDescent

open Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section TraceExact
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : Representation K G V}

theorem trace_subrepresentation_quotient (W : Subrepresentation ρ) (g : G) :
    LinearMap.trace K V (ρ g) = LinearMap.trace K W.toSubmodule (W.toRepresentation g) +
      LinearMap.trace K (V ⧸ W.toSubmodule) (W.quotient g) := by
  let P := W.toSubmodule
  obtain ⟨s, hs⟩ := P.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  have hs' (y : V ⧸ P) : P.mkQ (s y) = y :=
    LinearMap.ext_iff.mp hs y
  let r : V →ₗ[K] P :=
    (LinearMap.id - s.comp P.mkQ).codRestrict P (fun v => by
      rw [← Submodule.Quotient.mk_eq_zero (p := P)]
      change P.mkQ (v-s (P.mkQ v)) = 0
      rw [map_sub, hs', sub_self])
  have hdecomp : P.subtype.comp r + s.comp P.mkQ = LinearMap.id := by
    ext v
    change v-s (P.mkQ v)+s (P.mkQ v) = v
    exact sub_add_cancel _ _
  have hW : (r.comp (ρ g)).comp P.subtype = W.toRepresentation g := by
    ext w
    change ρ g w.val-s (P.mkQ (ρ g w.val)) = ρ g w.val
    have hw : ρ g w.val ∈ P := W.apply_mem_toSubmodule g w.property
    have hQ : P.mkQ (ρ g w.val) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hw
    rw [hQ,map_zero,sub_zero]
  have hQ : (P.mkQ.comp (ρ g)).comp s = W.quotient g := by
    apply LinearMap.ext
    intro y
    change P.mkQ (ρ g (s y)) = W.quotient g y
    calc
      _ = W.quotient g (P.mkQ (s y)) := (W.quotient_apply_mk _ _).symm
      _ = _ := by rw [hs']
  calc
    LinearMap.trace K V (ρ g) =
        LinearMap.trace K V ((P.subtype.comp r + s.comp P.mkQ).comp (ρ g)) := by
      rw [hdecomp, LinearMap.id_comp]
    _ = LinearMap.trace K V (P.subtype.comp (r.comp (ρ g))) +
        LinearMap.trace K V (s.comp (P.mkQ.comp (ρ g))) := by
      rw [LinearMap.add_comp, map_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = _ := by
      rw [LinearMap.trace_comp_comm' (r.comp (ρ g)) P.subtype,
        LinearMap.trace_comp_comm' (P.mkQ.comp (ρ g)) s, hW, hQ]

end TraceExact

section CharTwo
variable {K G V : Type} [Field K] [CharP K 2] [Group G]
  [AddCommGroup V] [Module K V] {ρ : Representation K G V}

/-- A cubic action trivial on an invariant space and its quotient is
already trivial in characteristic two. -/
theorem action_sub_or_quot (W : Subrepresentation ρ) {g : G} (hg : g^3 = 1)
    (h : ρ g ≠ 1) : W.toRepresentation g ≠ 1 ∨ W.quotient g ≠ 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨hl,hq⟩ := hn
  have hw (v : V) : ρ g v-v ∈ W.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero (p := W.toSubmodule)]
    change W.toSubmodule.mkQ (ρ g v-v) = 0
    rw [map_sub, sub_eq_zero]
    exact (W.quotient_apply_mk g v).symm.trans (by rw [hq]; rfl)
  have hp (v : V) : ρ g (ρ g v-v) = ρ g v-v := by
    let w : W.toSubmodule := ⟨ρ g v-v, hw v⟩
    have h' : W.toRepresentation g w = w := by rw [hl]; rfl
    exact congrArg Subtype.val h'
  have htwo (v : V) : v+v = 0 := by
    have h2 : (2:K) = 0 := CharP.cast_eq_zero K 2
    rw [← two_smul K, h2, zero_smul]
  have hs : (ρ g)^2 = 1 := by
    ext v
    change ρ g (ρ g v) = v
    calc
      _ = ρ g (ρ g v-v) + ρ g v := by rw [← map_add, sub_add_cancel]
      _ = v := by
        rw [hp, sub_add_eq_add_sub, htwo, zero_sub]
        exact neg_eq_of_add_eq_zero_left (htwo v)
  have hcube : (ρ g)^3 = 1 := by rw [← map_pow, hg, map_one]
  rw [show (3:ℕ) = 2+1 by decide, pow_succ, hs, one_mul] at hcube
  exact h hcube

omit [CharP K 2] in
private theorem proper_subrepresentation_of_not_irreducible
    (g : G) (h : ρ g ≠ 1) (hi : ¬ IsIrreducible ρ) :
    ∃ W : Subrepresentation ρ, W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≠ ⊤ := by
  let : Nontrivial V := by
    obtain ⟨v,hv⟩ : ∃ v, ρ g v ≠ v := by
      by_contra hn
      push Not at hn
      exact h (LinearMap.ext hn)
    exact ⟨ρ g v,v,hv⟩
  let : Nontrivial (Subrepresentation ρ) := ⟨⊥,⊤,fun he => bot_ne_top
    (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) he :
      (⊥ : Submodule K V) = ⊤)⟩
  by_contra hn
  push Not at hn
  apply hi
  refine ⟨fun W => ?_⟩
  by_cases hb : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
  · exact Or.inr (Subrepresentation.toSubmodule_injective (hn W hb))

variable (g : G) (hg : g^3 = 1) (m : ℕ)

def SimpleActionLowerBound : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (σ : Representation K G U) [IsIrreducible σ],
      σ g ≠ 1 → m ≤ Module.finrank K U

def SimpleActionTraceObstruction : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (σ : Representation K G U) [IsIrreducible σ],
      σ g ≠ 1 → Module.finrank K U < 2*m →
      (LinearMap.trace K U (σ g))^2 ≠ LinearMap.trace K U (σ g)

include hg in
theorem moduleLowerBound (D : SimpleActionLowerBound (K := K) g m)
    [FiniteDimensional K V] (h : ρ g ≠ 1) : m ≤ Module.finrank K V := by
  suffices H : ∀ (d : ℕ) {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K G U), Module.finrank K U = d → σ g ≠ 1 → m ≤ d by
    exact H _ ρ rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U _ _ _ σ hd hσ
    by_cases hi : IsIrreducible σ
    · rw [← hd]
      exact D σ hσ
    obtain ⟨W,hbot,htop⟩ := proper_subrepresentation_of_not_irreducible g hσ hi
    have hadd := W.toSubmodule.finrank_quotient_add_finrank
    have hlt := Submodule.finrank_lt htop
    have hpos : 0 < Module.finrank K W.toSubmodule :=
      Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    rcases action_sub_or_quot W hg hσ with hl | hq
    · exact (ih _ (by omega) W.toRepresentation rfl hl).trans (by omega)
    · exact (ih _ (by omega) W.quotient rfl hq).trans (by omega)

private theorem trace_one_square_fixed {U : Type} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] :
    (LinearMap.trace K U (1 : Module.End K U))^2 = LinearMap.trace K U (1 : Module.End K U) := by
  rw [LinearMap.trace_one]
  exact map_natCast (frobenius K 2) _

include hg in
/-- A nontrivial module of dimension below twice the first absolute
degree has exactly one nontrivial trace contribution at the witness. -/
theorem trace_square_ne_of_small
    (D : SimpleActionLowerBound (K := K) g m)
    (C : SimpleActionTraceObstruction (K := K) g m) [FiniteDimensional K V]
    (h : ρ g ≠ 1) (hd : Module.finrank K V < 2*m) :
    (LinearMap.trace K V (ρ g))^2 ≠ LinearMap.trace K V (ρ g) := by
  suffices H : ∀ (d : ℕ) {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (σ : Representation K G U), Module.finrank K U = d → σ g ≠ 1 → d < 2*m →
      (LinearMap.trace K U (σ g))^2 ≠ LinearMap.trace K U (σ g) by
    exact H _ ρ rfl h hd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U _ _ _ σ hd hσ hm
    by_cases hi : IsIrreducible σ
    · exact C σ hσ (by omega)
    obtain ⟨W,hbot,htop⟩ := proper_subrepresentation_of_not_irreducible g hσ hi
    have hadd := W.toSubmodule.finrank_quotient_add_finrank
    have hlt := Submodule.finrank_lt htop
    have hpos : 0 < Module.finrank K W.toSubmodule :=
      Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    rw [trace_subrepresentation_quotient W g, add_pow_char]
    rcases action_sub_or_quot W hg hσ with hl | hq
    · have hnq : W.quotient g = 1 := by
        by_contra hn
        have h₁ := moduleLowerBound g hg m D hl
        have h₂ := moduleLowerBound g hg m D hn
        omega
      rw [hnq, trace_one_square_fixed]
      exact fun h => ih _ (by omega) W.toRepresentation rfl hl (by omega)
        (add_right_cancel h)
    · have hnl : W.toRepresentation g = 1 := by
        by_contra hn
        have h₁ := moduleLowerBound g hg m D hn
        have h₂ := moduleLowerBound g hg m D hq
        omega
      rw [hnl, trace_one_square_fixed]
      exact fun h => ih _ (by omega) W.quotient rfl hq (by omega) (add_left_cancel h)

end CharTwo
end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUScalarDescent
