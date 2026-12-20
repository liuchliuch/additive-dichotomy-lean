import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalShell

/-! Over the field of three elements, the two shears move one nonzero
rank-one weight into four disjoint families on the same quadratic level. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalRankOneWeightCount

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeFiniteFourthMomentOddOrthogonalShell

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K W : Type} [Field K] [Finite K] [CharP K 3] [AddCommGroup W]
  [Module K W] [FiniteDimensional K W]

private def rankOneDirection (x : W) : Fin 4 → W × W :=
  ![(x,0),(x,x),(x,-x),(0,x)]

private theorem rankOneDirection_injective (K : Type) [Field K] [CharP K 3] [Module K W]
    (x : W) (hx : x ≠ 0) :
    Function.Injective (rankOneDirection x) := by
  have htwo : (2:K) ≠ 0 := by
    intro he
    exact (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp he)
  have hneg : x ≠ -x := by
    intro he
    have hsmul : (2:K) • x = 0 := calc
      _ = x+x := two_smul K x
      _ = x+(-x) := congrArg (fun y => x+y) he
      _ = 0 := add_neg_cancel x
    exact hx ((smul_eq_zero.mp hsmul).resolve_left htwo)
  have hneg' : -x ≠ x := Ne.symm hneg
  have hzero : 0 ≠ x := Ne.symm hx
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [rankOneDirection]

/-- The orbit of one nonzero rank-one weight under diagonal orthogonal
motion and the two elementary shears contains the displayed number of
distinct ordered pairs. -/
theorem exists_rank_one_weight_embedding
    (hK : Nat.card K = 3) {Q : QuadraticForm K W}
    (hQ : (polarBilin Q).Nondegenerate) {L L' : HypPair Q} (hLL' : L.Orth L')
    {S : W → W → Prop}
    (hDiag : ∀ (a : Gom Q) (x y : W), S x y → S (a.app x) (a.app y))
    (hRight : ∀ (x y : W), S x y → ∀ a : K, S x (y + a • x))
    (hLeft : ∀ (x y : W), S x y → ∀ a : K, S (x + a • y) y)
    {u v : W} {c : K} (hu : u ≠ 0) (hv : v = c • u) (hSeed : S u v) :
    ∃ f : Fin (32*3^(finrank K W-3)) ↪ W × W, ∀ i, S (f i).1 (f i).2 := by
  classical
  have hseed₀ : S u 0 := by
    simpa only [hv,neg_smul,add_neg_cancel] using hRight u v hSeed (-c)
  let m := 8*3^(finrank K W-3)
  obtain ⟨p,hp⟩ : ∃ p : Fin m ↪ W, ∀ i, p i ≠ 0 ∧ Q (p i) = Q u := by
    have h := exists_nonzero_orthogonal_level_embedding L hLL' (Q u)
    rw [hK] at h
    exact h
  have hbase (i : Fin m) : S (p i) 0 := by
    obtain ⟨a,ha,hau⟩ := exists_mem_elementaryGroup_apply_eq hQ hLL' hu (hp i).1 (hp i).2.symm
    let a' : Gom Q := ⟨a,ha⟩
    have he : a'.app u = p i := hau
    have ha0 : a'.app 0 = 0 := map_zero a'.val
    simpa only [he,ha0] using hDiag a' u 0 hseed₀
  let f : Fin 4 × Fin m → W × W := fun i => rankOneDirection (p i.2) i.1
  let recover (w : W × W) : W := if w.1 = 0 then w.2 else w.1
  have hrecover (d : Fin 4) (i : Fin m) : recover (rankOneDirection (p i) d) = p i := by
    have hn := (hp i).1
    fin_cases d <;> simp [recover,rankOneDirection,hn]
  have hinj : Function.Injective f := by
    rintro ⟨d,i⟩ ⟨e,j⟩ h
    have he := congrArg recover h
    have hij := p.injective ((hrecover d i).symm.trans (he.trans (hrecover e j)))
    subst j
    exact Prod.ext (rankOneDirection_injective K (p i) (hp i).1 h) rfl
  have hfor (d : Fin 4) (i : Fin m) :
      S (rankOneDirection (p i) d).1 (rankOneDirection (p i) d).2 := by
    let x := p i
    have h₀ : S x 0 := hbase i
    have h₁ : S x x := by
      simpa only [one_smul,zero_add] using hRight x 0 h₀ 1
    have h₂ : S x (-x) := by
      simpa only [neg_one_smul,zero_add] using hRight x 0 h₀ (-1)
    have h₃ : S 0 x := by
      simpa only [neg_one_smul,add_neg_cancel] using hLeft x x h₁ (-1)
    change S (rankOneDirection x d).1 (rankOneDirection x d).2
    fin_cases d
    · simpa [rankOneDirection] using h₀
    · simpa [rankOneDirection] using h₁
    · simpa [rankOneDirection] using h₂
    · simpa [rankOneDirection] using h₃
  have hcount : 4*m = 32*3^(finrank K W-3) := by dsimp [m]; ring
  let e : (Fin 4 × Fin m) ≃ Fin (32*3^(finrank K W-3)) :=
    finProdFinEquiv.trans (finCongr hcount)
  exact ⟨⟨f ∘ e.symm,hinj.comp e.symm.injective⟩,fun i => hfor (e.symm i).1 (e.symm i).2⟩

end

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalRankOneWeightCount
