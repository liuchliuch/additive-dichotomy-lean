import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryPlaneBound
import Mathlib.SetTheory.Cardinal.NatCard

/-! For both binary even orthogonal signs, the actual point radicals
exclude both complex fourth-moment branches in rank at least eight.
The existing bounded-rank exclusion accounts for ranks below eight. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeCoprimeCentralRootLift NativeFiniteFourthMomentEvenOrthogonalWeights
open NativePauliTransitiveCore (binary_minus_outer_order_le_two)
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap Module
open CFSG.Timmesfeld.ClassicalOrders
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {K V : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

private def restrictOrthogonalHypPair (P L : HypPair Q) (h : P.Orth L) :
    HypPair (Q.restrict P.perp) :=
  L.restrict (HypPair.mem_perp.mpr ⟨h.ee,h.fe⟩) (HypPair.mem_perp.mpr ⟨h.ef,h.ff⟩)

private theorem restrictOrthogonalHypPair_orth (P L R : HypPair Q)
    (hPL : P.Orth L) (hPR : P.Orth R) (hLR : L.Orth R) :
    (restrictOrthogonalHypPair P L hPL).Orth (restrictOrthogonalHypPair P R hPR) :=
  hLR.restrict _ _ _ _

private theorem card_quadratic_level_le_nonzero_add_one (r : K) :
    Nat.card {x : V // Q x = r} ≤ Nat.card {x : V // x ≠ 0 ∧ Q x = r}+1 := by
  classical
  letI : Finite V := Module.finite_of_finite K
  let f (v : {x : V // Q x = r}) : Option {x : V // x ≠ 0 ∧ Q x = r} :=
    if hv : v.val = 0 then none else some ⟨v.val,hv,v.property⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    by_cases hv : v.val = 0 <;> by_cases hw : w.val = 0
    · exact hv.trans hw.symm
    · simp [f,hv,hw] at h
    · simp [f,hv,hw] at h
    · have he : (⟨v.val,hv,v.property⟩ : {x : V // x ≠ 0 ∧ Q x = r}) = ⟨w.val,hw,w.property⟩ := by
        simpa only [f, dif_neg hv,dif_neg hw,Option.some.injEq] using h
      exact congrArg (fun x : {x : V // x ≠ 0 ∧ Q x = r} => x.val) he
  simpa only [Finite.card_option] using Nat.card_le_card_of_injective f hf

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_binary_even_orthogonal_of_actual_frame
    (hK : Nat.card K = 2) (hQ : (polarBilin Q).Nondegenerate)
    {a : ℕ} (ha : 8 ≤ a) (hV : finrank K V = 2*a)
    (F : Fin 5 → HypPair Q) (hF : ∀ i j : Fin 5, i ≠ j → (F i).Orth (F j))
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (e : A.simpleSubgroup ≃* Gom Q)
    (hd : 3 ≤ Fintype.card ι)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hIndex : A.simpleSubgroup.index ≤ 2)
    (hLow : 3*2^(2*a-5) ≤ Fintype.card ι)
    (hUp : Fintype.card ι*(Fintype.card ι-1)-2 ≤ 6*2^(4*a-7))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  classical
  let R := F 0
  let P := F 1
  have hPR : P.Orth R := hF 1 0 (by decide)
  let W (i : Fin 4) := restrictOrthogonalHypPair R (F (i.succ))
    (hF 0 i.succ (by exact Fin.ne_of_val_ne (by simp)))
  have hW (i j : Fin 4) (hij : i ≠ j) : (W i).Orth (W j) :=
    restrictOrthogonalHypPair_orth _ _ _ _ _ (hF i.succ j.succ
      (fun he => hij (Fin.succ_injective _ he)))
  let L := W 0
  let L₁ (i : Fin 3) := restrictOrthogonalHypPair L (W i.succ)
    (hW 0 i.succ (by exact Fin.ne_of_val_ne (by simp)))
  have hL₁ (i j : Fin 3) (hij : i ≠ j) : (L₁ i).Orth (L₁ j) :=
    restrictOrthogonalHypPair_orth _ _ _ _ _ (hW i.succ j.succ
      (fun he => hij (Fin.succ_injective _ he)))
  let N := L₁ 0
  let N₁ (i : Fin 2) := restrictOrthogonalHypPair N (L₁ i.succ)
    (hL₁ 0 i.succ (by exact Fin.ne_of_val_ne (by simp)))
  let H := N₁ 0
  have hH : H.Orth (N₁ 1) := restrictOrthogonalHypPair_orth _ _ _ _ _
    (hL₁ 1 2 (by decide))
  let H' := restrictOrthogonalHypPair H (N₁ 1) hH
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker = (socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hCent : π.ker ≤ Subgroup.center (socleLift A) := by
    rw [hker]
    exact socleLiftProjection_ker_central A
  have hC : Nat.Coprime 2 (Nat.card π.ker) := by rw [hker]; exact Nat.coprime_two_left.mpr hOdd
  let σ := (MultiplicityBellForms.representation ρ).comp (socleLift A).subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let U := evenOrthogonalPointLift R π hπ hCent hC
  have hFixed (v : ι → ℂ) (hv : ∀ t, σ (U (Multiplicative.ofAdd t)) v = v) : v = 0 := by
    have hCard : Nat.card V = 2^(2*a) := by
      rw [Module.natCard_eq_pow_finrank (K := K),hK,hV]
    have hSmall : 2*(A.simpleSubgroup.index*Nat.card V) <
        Fintype.card ι*(Fintype.card ι-1)-2 := by
      rw [hCard]
      exact binary_point_index_lt_small_moment_degree (a := a) (by omega) hIndex hLow
    apply evenOrthogonalPointLift_fixed_eq_zero_of_fourthMoment hQ R ρ hρ A e
      (by omega) hd hOdd hSmall hm
    intro t ht ht2
    obtain ⟨u,hu⟩ := exists_pointRoot_parameter R (π t) ht
    have hU := evenOrthogonalPointLift_spec R π hπ hCent hC u
    have ht' : t = U (Multiplicative.ofAdd u) :=
      unique_pow_lift hCent hC ((hU.1.trans hu).symm) ht2 hU.2
    rw [ht']
    exact hv u
  let m : ℕ := 2^(2*a-4)
  let d := Fintype.card ι
  have hm32 : 32 ≤ m := (by decide : 32 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hUp' : d*(d-1)-2 ≤ 12*m^2 := by
    have he : 2^(4*a-7) = 2*m^2 := by
      dsimp [m]
      rw [show 4*a-7 = 1+(2*a-4)+(2*a-4) by omega,pow_add,pow_add,pow_one]
      ring
    calc
      d*(d-1)-2 ≤ 6*2^(4*a-7) := hUp
      _ = 12*m^2 := by rw [he]; ring
  have hDupper := binary_degree_lt_seven_halves_tail hm32 hUp'
  have hRCard : Nat.card R.perp = 4*m := by
    have hFin := R.finrank_perp_add_two_of_polar
    have he : finrank K R.perp = 2+(2*a-4) := by omega
    rw [Module.natCard_eq_pow_finrank (K := K),hK,he,pow_add]
    rfl
  have hMult (x : R.perp) (hx : x ≠ 0) :
      finrank ℂ (polarWeightSpace (σ.comp U) (Q.restrict R.perp) x) ≤ 1 := by
    let r := Q.restrict R.perp x
    let n := Nat.card {u : R.perp // u ≠ 0 ∧ Q.restrict R.perp u = r}
    have hlevel := (binary_quadratic_level_four_pair_bounds hK L N H H' r).1
    rw [hRCard] at hlevel
    have hcomp : Nat.card {u : R.perp // Q.restrict R.perp u = r} ≤ n+1 :=
      card_quadratic_level_le_nonzero_add_one r
    have hn : 15*m ≤ 8*(n+1) := by omega
    have hcount := pointRadical_weight_card_mul_finrank_le hQ R (hW 0 1 (by decide))
      π hπ hCent hC σ hx
    change n*finrank ℂ (polarWeightSpace (σ.comp U) (Q.restrict R.perp) x) ≤ _ at hcount
    rw [Module.finrank_fintype_fun_eq_card] at hcount
    by_contra! hh
    have he := (Nat.mul_le_mul_left n (show 2 ≤
      finrank ℂ (polarWeightSpace (σ.comp U) (Q.restrict R.perp) x) by omega)).trans hcount
    exact binary_shells_cannot_both_occur (by omega : 16 ≤ m) hDupper hn hn
      (by simpa only [Nat.mul_two] using he)
  let E (i : Fin 5) (hi : i ≠ 1) := restrictOrthogonalHypPair P (F i) (hF 1 i hi.symm)
  let R₀ := E 0 (by decide)
  let T := R₀.perp
  let A₀ := E 2 (by decide)
  let B₀ := E 3 (by decide)
  have hRA : R₀.Orth A₀ := restrictOrthogonalHypPair_orth _ _ _ _ _ (hF 0 2 (by decide))
  have hRB : R₀.Orth B₀ := restrictOrthogonalHypPair_orth _ _ _ _ _ (hF 0 3 (by decide))
  have hAB : A₀.Orth B₀ := restrictOrthogonalHypPair_orth _ _ _ _ _ (hF 2 3 (by decide))
  have hTT := restrictOrthogonalHypPair_orth R₀ A₀ B₀ hRA hRB hAB
  have hTdim : finrank K T = 2*a-4 := by
    have hPdim := P.finrank_perp_add_two_of_polar
    have hRdim := R₀.finrank_perp_add_two_of_polar
    change finrank K T+2 = finrank K P.perp at hRdim
    omega
  have hTge : 5 ≤ finrank K T := by rw [hTdim]; omega
  have hLast : finrank ℂ (ι → ℂ) < 2^(2*finrank K T-5) := by
    rw [Module.finrank_fintype_fun_eq_card,hTdim]
    have h4m : 4*m = 2^(2*a-2) := by
      dsimp [m]
      rw [show 2*a-2 = 2+(2*a-4) by omega,pow_add]
      rfl
    have hLess : Fintype.card ι < 4*m := by
      change 2*Fintype.card ι < 7*m at hDupper
      omega
    rw [h4m] at hLess
    exact hLess.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact no_binary_evenOrthogonal_of_point_radical_multiplicity_one hK hQ hPR
    (HypPair.mem_perp.mpr ⟨hPR.ee,hPR.fe⟩) (HypPair.mem_perp.mpr ⟨hPR.ef,hPR.ff⟩)
    hTT hTge π hπ hCent hC σ hσ hFixed hMult hLast

/-- Both actual even orthogonal signs over the binary field are
excluded in every rank at least eight. -/
theorem no_high_rank_binary_even_orthogonal_socle_of_fourthMoment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} {split : Bool}
    (ha : 8 ≤ a) (hd : 3 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hTag : (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .PSp ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaPlus ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaMinus := by
    cases split <;> simp
  have hBoundary :
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus,a,1) ∉
        [(.PSp,3,1),(.POmegaPlus,4,1)] := by
    cases split <;> simp [show a ≠ 4 by omega]
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  have hOdd := even_symplectic_orthogonal_perfect_central_kernel_odd_off_two_boundaries
    (socleLiftProjection A) (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    hTag hStd hBoundary
  have hLow : 3*2^(2*a-5) ≤ Fintype.card ι := by
    simpa using degree_lower_even_orthogonal_two_patches_of_actual_socle
      ρ hρ A (fun _ ha4 => by omega) hModel
  have hUp := binary_even_orthogonal_scaled_plane_moment ρ hρ A ha hd hModel hOdd hm
  cases split
  · have hI : A.simpleSubgroup.index ≤ 2 :=
      (Nat.le_of_dvd Nat.card_pos (index_dvd_card_outer A)).trans (binary_minus_outer_order_le_two hStd)
    obtain ⟨K,_,_,_,b,c,hK,_,hIrr,⟨e⟩⟩ := exists_mulEquiv_elementaryGroup_of_lieModel_POmegaMinus hModel
    let F (i : Fin 5) := minusPair K b c (Fin.castLE (show 5 ≤ a-1 by omega) i)
    have hF (i j : Fin 5) (hij : i ≠ j) : (F i).Orth (F j) :=
      minusPair_orth (fun h => hij (Fin.castLE_injective (show 5 ≤ a-1 by omega) h))
    exact no_binary_even_orthogonal_of_actual_frame (by simpa using hK)
      (nondegenerate_polarBilin_quadMinus_of_finite a K hIrr) ha
      (CFSG.GroupTheory.WeirSylow.finrank_quadMinus_space (by omega : 1 ≤ a))
      F hF ρ hρ A e hd hOdd hI hLow hUp hm
  · have hO := card_outer_dvd_of_pOmegaPlus A.simpleSubgroup hStd
    rw [gcd_four_eq_one (odd_two_pow_pow_sub_one (by decide : 1 ≤ (1:ℕ)) (by omega : 1 ≤ a)),
      if_neg (show a ≠ 4 by omega),one_mul,one_mul] at hO
    have hI : A.simpleSubgroup.index ≤ 2 := Nat.le_of_dvd (by decide)
      ((index_dvd_card_outer A).trans hO)
    obtain ⟨K,_,_,_,hK,_,⟨e⟩⟩ := OrthogonalSplit.exists_mulEquiv_elementaryGroup_of_lieModel hModel
    let F (i : Fin 5) := plusPair K (Fin.castLE (show 5 ≤ a by omega) i)
    have hF (i j : Fin 5) (hij : i ≠ j) : (F i).Orth (F j) :=
      plusPair_orth (fun h => hij (Fin.castLE_injective (show 5 ≤ a by omega) h))
    exact no_binary_even_orthogonal_of_actual_frame (by simpa using hK)
      (nondegenerate_polarBilin_quadPlus a K) ha
      (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin]; omega)
      F hF ρ hρ A e hd hOdd hI hLow hUp hm

/-- Above the explicit rank-seven cutoff, both signs of even
orthogonal socle are impossible in either complex fourth-moment branch. -/
theorem no_even_orthogonal_socle_of_fourthMoment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hd : max 10 (evenOrthogonalBoundedRankCutoff 7) ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  obtain ⟨hd₀,hd₁⟩ := max_le_iff.mp hd
  have hd₃ : 3 ≤ Fintype.card ι := (by decide : 3 ≤ 10).trans hd₀
  by_cases ha : 8 ≤ a
  · have hf : 1 ≤ f := by
      cases split
      · exact hModel.admissible.2.1
      · exact hModel.admissible.2.1
    by_cases hf₁ : f = 1
    · subst f
      exact no_high_rank_binary_even_orthogonal_socle_of_fourthMoment ρ hρ A ha hd₃ hModel hm
    · exact no_nonbinary_even_orthogonal_socle_of_fourthMoment ρ hρ A (by omega)
        (by omega) hd₃ hModel hm
  · exact no_bounded_rank_even_orthogonal_socle_of_fourthMoment ρ hρ A
      (by omega : a ≤ 7) (by omega) hd₁ hModel hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
