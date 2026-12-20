import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalShell
import CFSG.ClassicalGroups.Orthogonal.Restrict

/-! Two independent weights on the common orthogonal tail give a
large family of actual pairs under the diagonal action and the two
elementary coordinate shears. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalRankTwoWeightCount

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeFiniteFourthMomentOddOrthogonalShell

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {K W : Type} [Field K] [Finite K] [CharP K 3]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {Q : QuadraticForm K W} {S : W → W → Prop}

private theorem transport_first_coordinates {I : Type} (hQ : (polarBilin Q).Nondegenerate)
    {P L : HypPair Q} (hPL : P.Orth L)
    (f : I → W) {u : W} (hu : u ≠ 0)
    (hf : ∀ i, f i ≠ 0 ∧ Q (f i)=Q u) :
    ∃ g : I → Gom Q, ∀ i, (g i).app u=f i := by
  have h (i : I) : ∃ g : Gom Q, g.app u=f i := by
    obtain ⟨g,hg,hgf⟩ := exists_mem_elementaryGroup_apply_eq hQ hPL hu (hf i).1 (hf i).2.symm
    exact ⟨⟨g,hg⟩,hgf⟩
  choose g hg using h
  exact ⟨g,hg⟩

private theorem encode_fibres (hK : Nat.card K=3) (n : ℕ)
    (a b : Fin n ⊕ Fin n → W) (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, S (a i) (b i))
    (hShear : ∀ u v, S u v → ∀ c : K, S u (v+c • u))
    (hsep : ∀ i j (s t : K), a i=a j → b i+s • a i=b j+t • a j → i=j) :
    ∃ f : Fin (6*n) ↪ W×W, ∀ i, S (f i).1 (f i).2 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let I := (Fin n ⊕ Fin n) × K
  have hI : Fintype.card I=6*n := by
    change Fintype.card ((Fin n ⊕ Fin n) × K)=_
    rw [Fintype.card_prod,Fintype.card_sum]
    simp only [Fintype.card_fin,Fintype.card_eq_nat_card (α:=K),hK]
    omega
  let e : Fin (6*n) ≃ I := (Fintype.equivFinOfCardEq hI).symm
  let f : I ↪ W×W :=
    ⟨fun i => (a i.1,b i.1+i.2 • a i.1),by
      rintro ⟨i,s⟩ ⟨j,t⟩ h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change a i=a j at h₁
      change b i+s • a i=b j+t • a j at h₂
      obtain rfl := hsep i j s t h₁ h₂
      exact Prod.ext rfl (smul_left_injective K (ha i) (add_left_cancel h₂))⟩
  exact ⟨e.toEmbedding.trans f,fun i => hShear _ _ (hs (e i).1) (e i).2⟩

private theorem weight_shell_embedding
    (hK : Nat.card K=3) {P L : HypPair Q} (hPL : P.Orth L) (r : K) :
    ∃ f : Fin (8*3^(finrank K W-3)) ↪ W, ∀ i, f i ≠ 0 ∧ Q (f i)=r := by
  have h := exists_nonzero_orthogonal_level_embedding P hPL r
  rw [hK] at h
  exact h

private theorem two_different_shell_fibres (hK : Nat.card K=3)
    (hQ : (polarBilin Q).Nondegenerate) {P L : HypPair Q} (hPL : P.Orth L)
    (hDiag : ∀ (g : Gom Q) u v, S u v → S (g.app u) (g.app v))
    (hShear : ∀ u v, S u v → ∀ c : K, S u (v+c • u))
    {u v x y : W} (hu : u ≠ 0) (hx : x ≠ 0) (hux : Q u ≠ Q x) (huv : S u v) (hxy : S x y) :
    ∃ f : Fin (48*3^(finrank K W-3)) ↪ W×W, ∀ i, S (f i).1 (f i).2 := by
  classical
  let n := 8*3^(finrank K W-3)
  obtain ⟨F,hF⟩ := weight_shell_embedding hK hPL (Q u)
  obtain ⟨E,hE⟩ := weight_shell_embedding hK hPL (Q x)
  obtain ⟨g,hg⟩ := transport_first_coordinates hQ hPL F hu hF
  obtain ⟨k,hk⟩ := transport_first_coordinates hQ hPL E hx hE
  let a : Fin n ⊕ Fin n → W := Sum.elim F E
  let b : Fin n ⊕ Fin n → W := Sum.elim (fun i => (g i).app v) (fun j => (k j).app y)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (i|i)
    · exact (hF i).1
    · exact (hE i).1
  have hb : ∀ i, S (a i) (b i) := by
    rintro (i|i)
    · simpa only [a,b,Sum.elim_inl,hg] using hDiag (g i) u v huv
    · simpa only [a,b,Sum.elim_inr,hk] using hDiag (k i) x y hxy
  have hsep : ∀ i j (s t : K), a i=a j → b i+s • a i=b j+t • a j → i=j := by
    rintro (i|i) (j|j) s t h₁ h₂
    · exact congrArg Sum.inl (F.injective h₁)
    · exact (hux ((hF i).2.symm.trans ((congrArg Q h₁).trans (hE j).2))).elim
    · exact (hux ((hF j).2.symm.trans ((congrArg Q h₁.symm).trans (hE i).2))).elim
    · exact congrArg Sum.inr (E.injective h₁)
  have h := encode_fibres hK n a b ha hb hShear hsep
  have hn : 6*n = 48*3^(finrank K W-3) := by dsimp only [n]; ring
  rw [hn] at h
  exact h

private theorem two_fibres_same_shell (hK : Nat.card K=3)
    (hQ : (polarBilin Q).Nondegenerate) {P L : HypPair Q} (hPL : P.Orth L)
    (hDiag : ∀ (g : Gom Q) u v, S u v → S (g.app u) (g.app v))
    (hShear : ∀ u v, S u v → ∀ c : K, S u (v+c • u))
    {u v w : W} (hu : u ≠ 0) (hv : S u v) (hw : S u w)
    (hvw : ∀ c : K, v ≠ w+c • u) :
    ∃ f : Fin (48*3^(finrank K W-3)) ↪ W×W, ∀ i, S (f i).1 (f i).2 := by
  classical
  let n := 8*3^(finrank K W-3)
  obtain ⟨F,hF⟩ := weight_shell_embedding hK hPL (Q u)
  obtain ⟨g,hg⟩ := transport_first_coordinates hQ hPL F hu hF
  let a : Fin n ⊕ Fin n → W := Sum.elim F F
  let b : Fin n ⊕ Fin n → W := Sum.elim (fun i => (g i).app v) (fun j => (g j).app w)
  have ha : ∀ i, a i ≠ 0 := by rintro (i|i) <;> exact (hF i).1
  have hb : ∀ i, S (a i) (b i) := by
    rintro (i|i)
    · simpa only [a,b,Sum.elim_inl,hg] using hDiag (g i) u v hv
    · simpa only [a,b,Sum.elim_inr,hg] using hDiag (g i) u w hw
  have hc (i : Fin n) (s t : K) : (g i).app v+s • F i ≠ (g i).app w+t • F i := by
    intro he
    rw [←hg i] at he
    change (g i).val v+s • (g i).val u=(g i).val w+t • (g i).val u at he
    rw [←map_smul,←map_smul,←map_add,←map_add] at he
    have he' := (g i).val.injective he
    apply hvw (t-s)
    rw [sub_smul]
    calc
      v = (v+s • u)-s • u := by abel
      _ = (w+t • u)-s • u := by rw [he']
      _ = w+(t • u-s • u) := by abel
  have hsep : ∀ i j (s t : K), a i=a j → b i+s • a i=b j+t • a j → i=j := by
    rintro (i|i) (j|j) s t h₁ h₂
    · exact congrArg Sum.inl (F.injective h₁)
    · obtain rfl := F.injective h₁
      exact (hc i s t h₂).elim
    · obtain rfl := F.injective h₁
      exact (hc i t s h₂.symm).elim
    · exact congrArg Sum.inr (F.injective h₁)
  have h := encode_fibres hK n a b ha hb hShear hsep
  have hn : 6*n = 48*3^(finrank K W-3) := by dsimp only [n]; ring
  rw [hn] at h
  exact h

private theorem totally_singular_pair_two_fibres
    (hQ : (polarBilin Q).Nondegenerate) {P L L' : HypPair Q}
    (hPL : P.Orth L) (hPL' : P.Orth L') (hLL' : L.Orth L')
    (hDiag : ∀ (g : Gom Q) u v, S u v → S (g.app u) (g.app v))
    {u v : W} (hu : u ≠ 0) (hInd : ∀ c : K, v ≠ c • u)
    (hQu : Q u=0) (hPuv : polar Q u v=0)
    (hS : S u v) :
    ∃ x y : W, S P.e x ∧ S P.e y ∧ ∀ c : K, x ≠ y+c • P.e := by
  obtain ⟨g,hg,hgu⟩ := exists_mem_elementaryGroup_apply_eq hQ hPL hu P.e_ne_zero (hQu.trans P.Q_e.symm)
  let x := g v
  have hx : S P.e x := by simpa only [Gom.app,hgu] using hDiag (⟨g,hg⟩:Gom Q) u v hS
  have hPx : polar Q P.e x=0 := by
    rw [←hgu,show x=g v from rfl,polar_map_of_mem (elementaryGroup_le_orthogonalGroup Q hg),hPuv]
  have hLin (c : K) : x ≠ c • P.e := by
    intro he
    apply hInd c
    apply g.injective
    rw [map_smul,hgu]
    exact he
  let b := polar Q P.f x
  have hTail : x-b • P.e ∈ P.perp := HypPair.mem_perp.mpr (by
    constructor
    · rw [polar_sub_right,polar_smul_right_eq,hPx,P.polar_ee,mul_zero,sub_zero]
    · rw [polar_sub_right,polar_smul_right_eq,P.polar_fe,mul_one]
      exact sub_self _)
  let z : P.perp := ⟨x-b • P.e,hTail⟩
  have hxz : x=b • P.e+z.val := by
    change x=b • P.e+(x-b • P.e)
    abel
  have hz : z ≠ 0 := by
    intro hz
    apply hLin b
    rw [hxz,hz,Submodule.coe_zero,add_zero]
  let R := Q.restrict P.perp
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hLe : L.e ∈ P.perp := HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩
  have hLf : L.f ∈ P.perp := HypPair.mem_perp.mpr ⟨hPL.ef,hPL.ff⟩
  have hL'e : L'.e ∈ P.perp := HypPair.mem_perp.mpr ⟨hPL'.ee,hPL'.fe⟩
  have hL'f : L'.f ∈ P.perp := HypPair.mem_perp.mpr ⟨hPL'.ef,hPL'.ff⟩
  have hOpp := hLL'.restrict hLe hLf hL'e hL'f
  obtain ⟨t,ht,htz⟩ := exists_mem_elementaryGroup_apply_eq hR hOpp hz (neg_ne_zero.mpr hz)
    (R.map_neg z).symm
  obtain ⟨k,hk,hkW,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict ht
  have hkE : k P.e=P.e := hkFix P.e fun y hy => (HypPair.mem_perp.mp hy).1
  let y := b • P.e-z.val
  have hky : k x=y := by
    rw [hxz,map_add,map_smul,hkE,hkW,htz]
    simp only [y,Submodule.coe_neg,sub_eq_add_neg]
  have hy : S P.e y := by simpa only [Gom.app,hkE,hky] using hDiag (⟨k,hk⟩:Gom Q) P.e x hx
  refine ⟨x,y,hx,hy,fun c he => ?_⟩
  have hPz : polar Q P.f z.val=0 := (HypPair.mem_perp.mp z.property).2
  have hyb : polar Q P.f y=b := by
    dsimp only [y]
    rw [polar_sub_right,polar_smul_right_eq,P.polar_fe,hPz,mul_one,sub_zero]
  have heP := congrArg (polar Q P.f) he
  rw [polar_add_right,polar_smul_right_eq,P.polar_fe,mul_one,hyb] at heP
  have hc : c=0 := by
    change b=b+c at heP
    exact (add_left_cancel ((add_zero b).trans heP)).symm
  rw [hc,zero_smul,add_zero,hxz] at he
  have hz₁ : z.val = -z.val := add_left_cancel (by simpa only [y,sub_eq_add_neg] using he)
  have hz₂ : (2:K) • z.val=0 := by
    rw [two_smul]
    calc
      _ = z.val+(-z.val) := congrArg (fun w => z.val+w) hz₁
      _ = 0 := add_neg_cancel _
  exact hz (Subtype.ext ((smul_eq_zero.mp hz₂).resolve_left ((CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide))))

/-- The independent two-entry weight orbit contains six fibres over a
full two-chart shell at every finite field of order three. -/
theorem exists_rank_two_weight_embedding (hK : Nat.card K=3)
    (hQ : (polarBilin Q).Nondegenerate) {P L L' : HypPair Q}
    (hPL : P.Orth L) (hPL' : P.Orth L') (hLL' : L.Orth L')
    (hDiag : ∀ (g : Gom Q) u v, S u v → S (g.app u) (g.app v))
    (hRight : ∀ u v, S u v → ∀ c : K, S u (v+c • u))
    (hLeft : ∀ u v, S u v → ∀ c : K, S (u+c • v) v)
    {u v : W} (hu : u ≠ 0) (hInd : ∀ c : K, v ≠ c • u) (hS : S u v) :
    ∃ f : Fin (48*3^(finrank K W-3)) ↪ W×W, ∀ i, S (f i).1 (f i).2 := by
  have hv : v ≠ 0 := by simpa only [zero_smul] using hInd 0
  have hp : u+v ≠ 0 := fun he => hInd (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he))
  have hm : u-v ≠ 0 := fun he => hInd 1 (by rw [one_smul]; exact (sub_eq_zero.mp he).symm)
  have hpS : S (u+v) v := by simpa only [one_smul] using hLeft u v hS 1
  have hmS : S (u-v) v := by simpa only [neg_one_smul,sub_eq_add_neg] using hLeft u v hS (-1)
  have hvS : S v (-u) := by
    have h₁ := hRight (u+v) v hpS (-1)
    rw [neg_one_smul,show v+-(u+v)= -u by abel] at h₁
    have h₂ := hLeft (u+v) (-u) h₁ 1
    rwa [one_smul,show u+v+-u=v by abel] at h₂
  by_cases hvq : Q u=Q v
  · by_cases hpq : Q u=Q (u+v)
    · by_cases hmq : Q u=Q (u-v)
      · have hAdd := QuadraticMap.map_add Q u v
        have hSub := QuadraticMap.map_add Q u (-v)
        rw [←sub_eq_add_neg,QuadraticMap.map_neg,polar_neg_right] at hSub
        rw [←hpq,←hvq] at hAdd
        rw [←hmq,←hvq] at hSub
        have huQ : Q u=0 := (mul_eq_zero.mp (show (2:K)*Q u=0 by
          linear_combination -hAdd-hSub)).resolve_left ((CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide))
        have hpQ : polar Q u v=0 := by rw [huQ] at hAdd; linear_combination -hAdd
        obtain ⟨x,y,hx,hy,hxy⟩ := totally_singular_pair_two_fibres hQ hPL hPL' hLL'
          hDiag hu hInd huQ hpQ hS
        exact two_fibres_same_shell hK hQ hPL hDiag hRight P.e_ne_zero hx hy hxy
      · exact two_different_shell_fibres hK hQ hPL hDiag hRight hu hm hmq hS hmS
    · exact two_different_shell_fibres hK hQ hPL hDiag hRight hu hp hpq hS hpS
  · exact two_different_shell_fibres hK hQ hPL hDiag hRight hu hv hvq hS hvS

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalRankTwoWeightCount
