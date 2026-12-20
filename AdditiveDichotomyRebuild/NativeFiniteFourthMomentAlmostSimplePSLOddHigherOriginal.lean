import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherWeights

/-! Transfer the standard radical calculation to the literal matrices of
the original odd-degree almost-simple image. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial NativeResidualAlmostSimple
open NativeResidualTensorFactors Matrix Module Representation
open scoped Matrix MatrixGroups BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The actual degree bound and nonscalar radical average in a linear
socle of dimension at least three and odd defining characteristic. -/
theorem psl_higher_odd_original_row_average
    {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : Odd (Fintype.card ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {m p f : ℕ} (hm : 1 ≤ m) (hp2 : p ≠ 2) (hsmall : p^f = 3 → 4 ≤ m+2)
    (hK : LieModel K .PSL (m+2) p f) :
    (p^f)^(m+1)-1 ≤ Fintype.card ι ∧
      ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Nat.card F = p^f ∧
        ∃ (u : A.simpleSubgroup ≃* LinearFlag.projectiveSL (m+2) F)
          (b : SL(m+2,F) →* socleLift A),
          u.toMonoidHom.comp ((socleLiftProjection A).comp b) = LinearFlag.proj (m+2) F ∧
          ∀ c : ℂ, slRowAverage ((MultiplicityBellForms.representation ρ).comp
              ((socleLift A).subtype.comp b)) ≠ c • (1 : Module.End ℂ (ι → ℂ)) := by
  obtain ⟨F,_,_,hF,u,b,hb⟩ :=
    psl_higher_actual_odd_cover A e (by omega) hp2 hsmall hK
  let : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = p^f := Fintype.card_eq_nat_card.trans hF
  have hOdd : Odd (Fintype.card F) :=
    hFc.symm ▸ (hK.admissible.1.odd_of_ne_two hp2).pow
  let σ := (MultiplicityBellForms.representation ρ).comp ((socleLift A).subtype.comp b)
  let j : Fin (m+1) := ⟨0, by omega⟩
  let t : LineRow m F := Pi.single j 1
  have ht : t ≠ 0 := by
    intro h
    have he := congrFun h j
    simp [t] at he
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro h
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [h,map_one]
    have ht' : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    apply projective_slRowTranslation_ne_one ht
    have he := DFunLike.congr_fun hb (slRowTranslation t)
    change u (socleLiftProjection A (b (slRowTranslation t))) = _ at he
    rw [ht',map_one,map_one] at he
    exact he.symm
  have hd' : Odd (finrank ℂ (ι → ℂ)) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hd
  obtain ⟨hlow,hAvg⟩ := slRow_degree_and_average_of_odd hOdd hm σ ⟨t,hσ⟩ hd'
  refine ⟨?_,F,inferInstance,inferInstance,hF,u,b,hb,slRowAverage_not_scalar σ ⟨t,hσ⟩ hAvg⟩
  simpa only [hFc,Module.finrank_fintype_fun_eq_card] using hlow

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
