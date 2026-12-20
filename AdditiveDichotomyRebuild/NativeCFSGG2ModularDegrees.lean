import AdditiveDichotomyRebuild.NativeCFSGG2ModularDegreesRank
import AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees

/-! Original F₂-module endpoints for actual G₂(2^s), s ≥ 2.  The
family-independent product-faithfulness argument and ordinary
representation action are reused from the symplectic source module. -/
namespace AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
open CFSG.Open Module
open NativeCFSGSymplecticModularDegrees (simple_pi_action_injective linearAction)
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] {s : ℕ}
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- Nontriviality on every actual simple G₂ factor forces joint faithfulness. -/
theorem pi_action_injective_of_each_nontrivial {ι : Type} [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : (ι → G2 F) →* (V ≃ₗ[ZMod 2] V))
    (hnt : ∀ i, ρ.comp (MonoidHom.mulSingle (fun _ : ι => G2 F) i) ≠ 1) :
    Function.Injective ρ := by
  have := g2_isSimple hF hs
  exact simple_pi_action_injective g2_center_eq_bot ρ hnt

/-- The full binary degree is additive over nontrivially acting G₂ factors. -/
theorem nontrivial_pi_finrank_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : (ι → G2 F) →* (V ≃ₗ[ZMod 2] V))
    (hnt : ∀ i, ρ.comp (MonoidHom.mulSingle (fun _ : ι => G2 F) i) ≠ 1) :
    Fintype.card ι * (6 * s) ≤ finrank (ZMod 2) V :=
  faithful_pi_finrank_ge hF hs ρ
    (pi_action_injective_of_each_nontrivial hF hs ρ hnt)

/-- Every nontrivial original binary G₂(2^s)-module has dimension at least 6s. -/
theorem module_finrank_ge_six_mul (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : Representation (ZMod 2) (G2 F) V)
    (hnt : ∃ (g : G2 F) (v : V), ρ g v ≠ v) :
    6 * s ≤ finrank (ZMod 2) V := by
  apply nontrivial_finrank_ge_six_mul hF hs (linearAction ρ)
  intro hz
  obtain ⟨g, v, hne⟩ := hnt
  apply hne
  have he := congrArg (fun f : G2 F →* (V ≃ₗ[ZMod 2] V) => f g v) hz
  change ρ g v = v at he
  exact he

/-- The original module needs only actual nontriviality on each factor;
joint faithfulness is proved internally. -/
theorem pi_module_finrank_ge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : Representation (ZMod 2) (ι → G2 F) V)
    (hnt : ∀ i, ∃ (g : G2 F) (v : V), ρ (Pi.mulSingle i g) v ≠ v) :
    Fintype.card ι * (6 * s) ≤ finrank (ZMod 2) V := by
  apply nontrivial_pi_finrank_ge hF hs (linearAction ρ)
  intro i hz
  obtain ⟨g, v, hne⟩ := hnt i
  apply hne
  have he := congrArg (fun f : G2 F →* (V ≃ₗ[ZMod 2] V) => f g v) hz
  change ρ (Pi.mulSingle i g) v = v at he
  exact he

/-- Two nontrivially acting G₂(2^s) core factors force dimension at least 12s. -/
theorem product_module_finrank_ge_twelve_mul
    (hF : Nat.card F = 2 ^ s) (hs : 2 ≤ s)
    (ρ : Representation (ZMod 2) (G2 F × G2 F) V)
    (hleft : ∃ (g : G2 F) (v : V), ρ (g, 1) v ≠ v)
    (hright : ∃ (g : G2 F) (v : V), ρ (1, g) v ≠ v) :
    12 * s ≤ finrank (ZMod 2) V := by
  let e : (Fin 2 → G2 F) ≃* G2 F × G2 F :=
    { toEquiv := piFinTwoEquiv (fun _ => G2 F)
      map_mul' _ _ := rfl }
  have hnt : ∀ i : Fin 2, ∃ (g : G2 F) (v : V),
      (ρ.comp e.toMonoidHom) (Pi.mulSingle i g) v ≠ v := by
    intro i
    fin_cases i
    · simpa [e] using hleft
    · simpa [e] using hright
  have hd := pi_module_finrank_ge hF hs (ρ.comp e.toMonoidHom) hnt
  have he : Fintype.card (Fin 2) * (6 * s) = 12 * s := by
    rw [Fintype.card_fin]
    ring
  rwa [he] at hd

end
end AdditiveDichotomyRebuild.NativeCFSGG2ModularDegrees
