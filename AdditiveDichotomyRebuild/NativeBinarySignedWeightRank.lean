import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

/-! Independent simultaneous weights with independently reversible signs. -/
namespace AdditiveDichotomyRebuild.NativeBinarySignedWeightRank

open Module CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]

theorem two_pow_le_finrank_of_sign_switches {k : ℕ}
    (X Y : Fin k → Module.End ℂ V)
    (hX : ∀ i, X i * X i = 1) (hc : ∀ i j, Commute (X i) (X j))
    (hY : ∀ j, Function.Injective (Y j))
    (hs : ∀ i j, X i * Y j = (if i=j then (-1:ℂ) else 1) • (Y j * X i)) :
    2^k ≤ finrank ℂ V := by
  classical
  obtain ⟨v₀,hv₀⟩ := exists_ne (0:V)
  obtain ⟨v,_,hv,χ,hχ⟩ := exists_common_eigenvector X hc hX ⊤
    (fun _ _ _ => Submodule.mem_top) Submodule.mem_top hv₀ Finset.univ
  have he (i : Fin k) := hχ i (Finset.mem_univ _)
  have hχ0 (i : Fin k) : χ i ≠ 0 := by
    intro hi
    have hz : X i v = 0 := by rw [he,hi,zero_smul]
    have hv' : X i (X i v) = v := by rw [← Module.End.mul_apply,hX,Module.End.one_apply]
    exact hv (by simpa [hz] using hv'.symm)
  let weight (T : Finset (Fin k)) (i : Fin k) : ℂ := if i ∈ T then -(χ i) else χ i
  have hex (T : Finset (Fin k)) :
      ∃ w : V, w ≠ 0 ∧ ∀ i, X i w = weight T i • w := by
    induction T using Finset.induction_on with
    | empty => exact ⟨v,hv,by simpa [weight] using he⟩
    | @insert j T hj ih =>
      obtain ⟨w,hw,he⟩ := ih
      refine ⟨Y j w, fun h => hw ((hY j) (h.trans (map_zero (Y j)).symm)), fun i => ?_⟩
      have h₁ : X i (Y j w) = (if i=j then (-1:ℂ) else 1) • (weight T i • Y j w) := by
        rw [← Module.End.mul_apply,hs,LinearMap.smul_apply,Module.End.mul_apply,he,map_smul]
      rw [h₁,smul_smul]
      by_cases hij : i=j
      · subst i
        simp [weight,hj]
      · simp [weight,hij]
  have hwt : Function.Injective weight := by
    intro S T h
    ext i
    have hh := congrFun h i
    simp only [weight] at hh
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS,hT,ite_true,ite_false] at hh ⊢
    · exact (hχ0 i (by linear_combination -hh / 2)).elim
    · exact (hχ0 i (by linear_combination hh / 2)).elim
  choose w hw hwe using hex
  have hlin := linearIndependent_of_eigen X hc weight hwt w hwe hw
  have hdim := natCard_le_finrank hlin
  simpa only [Nat.card_eq_fintype_card,Fintype.card_finset,Fintype.card_fin] using hdim

end AdditiveDichotomyRebuild.NativeBinarySignedWeightRank
