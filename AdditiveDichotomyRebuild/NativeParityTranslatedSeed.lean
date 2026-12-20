import AdditiveDichotomyRebuild.NativeParityFrameAxes
import AdditiveDichotomyRebuild.NativeParityDiagonalAlternative
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
import AdditiveDichotomyRebuild.NativeDeterminantNormalization

/-! A literal native Z conjugate supplies a transverse Pauli factor
and an identity spectator in the reconstructed diagonal frame. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics CommonUnaryFrame PauliSamplingCoordinates MonomialCircuitEstimator
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open OneSitePauliAlgebra (pauliZ)
open scoped BigOperators

noncomputable section

private theorem pauli_diagonal_of_Z_labels {n : ℕ} (q : Label n)
    (hq : ∀ i, q i = 0 ∨ q i = 3) : IsDiagonal (pauli q) := by
  intro y x h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change (∏ j, unaryPauli (q j) (y j) (x j)) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hq i with hiq | hiq
  · simp [hiq, unaryPauli, hi]
  · rw [hiq]
    change pauliZ (y i) (x i) = 0
    generalize hy : y i = b at hi ⊢
    generalize hx : x i = c at hi ⊢
    fin_cases b <;> fin_cases c <;> simp_all [pauliZ]

private theorem transverse_factor_of_not_diagonal {n : ℕ} (q : Label n) (c : ℂ)
    (h : ¬ IsDiagonal (c • pauli q)) : ∃ i, q i = 1 ∨ q i = 2 := by
  classical
  by_contra hq
  push Not at hq
  have hdiag := pauli_diagonal_of_Z_labels q (fun i => by
    obtain ⟨h1, h2⟩ := hq i
    generalize hi : q i = a at h1 h2 ⊢
    fin_cases a <;> simp_all)
  exact h fun y x hyx => by simp [Matrix.smul_apply, hdiag y x hyx]

/-- The nonmonomial hypothesis forces a native Z conjugate to have an
equatorial Pauli factor. Its original placement leaves an identity factor
at a designated physical spectator. -/
theorem exists_translated_nativeZ_seed_of_not_computational_monomial (G : GateLibrary)
    (hm : ¬ ∀ g, IsMonomialUnitary (G.matrix g))
    (V : UnaryFrame) (hZ : unaryConj V pauliZ = pauliZ)
    (hFrame : ∀ t : NativeZIndex G, ∃ q : Label (nativeZWidth G t), ∃ c : ℝ,
      (c = 1 ∨ c = -1) ∧ inFrame V (nativeZMatrix G t) = (c : ℂ) • pauli q)
    {n : ℕ} (hn : ∀ g, G.arity g < n) :
    ∃ (g : Fin G.size) (j : Fin (G.arity g)) (p : Placement (G.arity g) n)
      (q : Label n) (c : ℂ) (i₀ j₀ : Fin n), c * c = 1 ∧ i₀ ≠ j₀ ∧
        (q i₀ = 1 ∨ q i₀ = 2) ∧ q j₀ = 0 ∧ j₀ ∉ Set.range p ∧
        inFrame V (place p (nativeZMatrix G (some ⟨g,j⟩))) = c • pauli q := by
  classical
  have hnd : ∃ t : NativeZIndex G, ¬ IsDiagonal (inFrame V (nativeZMatrix G t)) := by
    by_contra h
    push Not at h
    exact hm (nativeZ_diagonal_implies_computational_monomial G ⟨V, h⟩)
  obtain ⟨t, ht⟩ := hnd
  cases t with
  | none =>
      exfalso
      apply ht
      change IsDiagonal (inFrame V (zPauli (0 : Fin 1)))
      rw [inFrame_zPauli_of_unary_Z V hZ]
      intro y x hyx
      simp [zPauli, hyx]
  | some z =>
      obtain ⟨g, j⟩ := z
      obtain ⟨q, c, hc, hq⟩ := hFrame (some ⟨g,j⟩)
      rw [hq] at ht
      obtain ⟨i, hi⟩ := transverse_factor_of_not_diagonal q (c : ℂ) ht
      let p : Placement (nativeZWidth G (some ⟨g,j⟩)) n := Fin.castLEEmb (hn g).le
      let j₀ : Fin n := ⟨G.arity g, hn g⟩
      have hj₀ : j₀ ∉ Set.range p := by
        rintro ⟨b, hb⟩
        have hval : b.val = G.arity g := congrArg Fin.val hb
        exact b.isLt.ne hval
      refine ⟨g, j, p, extendLabel p q, c, p i, j₀, ?_,
        fun he => hj₀ ⟨i, he⟩, ?_, extendLabel_off p q j₀ hj₀, hj₀, ?_⟩
      · rcases hc with rfl | rfl <;> norm_num
      · simpa only [extendLabel_on] using hi
      · calc
          _ = place p (inFrame V (nativeZMatrix G (some ⟨g,j⟩))) := inFrame_place V p _
          _ = place p ((c : ℂ) • pauli q) := congrArg (place p) hq
          _ = (c : ℂ) • place p (pauli q) := NativeDeterminantNormalization.place_smul p _ _
          _ = (c : ℂ) • pauli (extendLabel p q) := congrArg ((c : ℂ) • ·) (place_pauli p q)

/-- A nonmonomial library in every unary frame also has a transverse seed. -/
theorem exists_translated_nativeZ_seed (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G)
    (V : UnaryFrame) (hZ : unaryConj V pauliZ = pauliZ)
    (hFrame : ∀ t : NativeZIndex G, ∃ q : Label (nativeZWidth G t), ∃ c : ℝ,
      (c = 1 ∨ c = -1) ∧ inFrame V (nativeZMatrix G t) = (c : ℂ) • pauli q)
    {n : ℕ} (hn : ∀ g, G.arity g < n) :
    ∃ (g : Fin G.size) (j : Fin (G.arity g)) (p : Placement (G.arity g) n)
      (q : Label n) (c : ℂ) (i₀ j₀ : Fin n), c * c = 1 ∧ i₀ ≠ j₀ ∧
        (q i₀ = 1 ∨ q i₀ = 2) ∧ q j₀ = 0 ∧ j₀ ∉ Set.range p ∧
        inFrame V (place p (nativeZMatrix G (some ⟨g,j⟩))) = c • pauli q :=
  exists_translated_nativeZ_seed_of_not_computational_monomial G (fun h =>
    hm ⟨identityFrame, fun g => by simpa only [inFrame_identity] using h g⟩)
    V hZ hFrame hn

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
