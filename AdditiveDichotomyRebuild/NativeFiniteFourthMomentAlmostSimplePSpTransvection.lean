import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpRestriction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpOrder
import CFSG.RankThree.PartOne.CTP.SeitzSpClosure
import CFSG.RankThree.PartOne.KC.SymplecticTorusWitness

/-! A single nontrivial symplectic transvection supplies a nonzero
trace-zero matrix. Its conjugates span under fourth moment two, giving
a uniform dimension bound from the size of the natural symplectic space. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Steinberg.CentralExt
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativePauliMomentOrbits NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialOperatorBasis FiniteMomentCommutant Representation Module
noncomputable section
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

private abbrev SpSpace (a : ℕ) (F : Type) := Fin a ⊕ Fin a → F

private abbrev transvection {a : ℕ} {F : Type} [Field F] (v : SpSpace a F) : StatedSp a F :=
  spTransvection v 1

private theorem conj_transvection {a : ℕ} {F : Type} [Field F]
    (g : StatedSp a F) (v : SpSpace a F) :
    g * transvection v * g⁻¹ = transvection (spEnd g v) :=
  CFSG.RankThree.PartOne.CTP.spTransvection_conj g v 1

private theorem transvection_apply {a : ℕ} {F : Type} [Field F]
    (v w : SpSpace a F) :
    spEnd (transvection v) w = w + spForm a F w v • v := by
  rw [transvection, spEnd_spTransvection, one_mul]

private theorem transvection_not_scalar {a : ℕ} {F : Type} [Field F]
    {v : SpSpace a F} (hv : v ≠ 0) :
    (transvection v : StatedProj (StatedSp a F)) ≠ 1 := by
  intro hs
  obtain ⟨c, hc⟩ := CFSG.RankThree.PartOne.KCSymplectic.exists_smul_of_proj_eq_one
    (show SymplecticFlag.proj a F (transvection v) = 1 from hs)
  have hact (w : SpSpace a F) : w + spForm a F w v • v = (c : F) • w := by
    rw [← transvection_apply, hc]
  have hc' : (c : F) = 1 := by
    apply smul_left_injective F hv
    simpa only [spForm_isAlt.self_eq_zero, zero_smul, add_zero, one_smul] using (hact v).symm
  apply hv (spForm_nondegenerate.2 v (fun w => ?_))
  have h := hact w
  rw [hc', one_smul, add_eq_left] at h
  exact (smul_eq_zero.mp h).resolve_right hv

private theorem finrank_le_card_of_orbit_in_range {G V I : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [Finite I]
    (σ : Representation ℂ G V) [IsIrreducible σ] {x : V} (hx : x ≠ 0)
    (f : I → V) (hf : ∀ g, σ g x ∈ Set.range f) : finrank ℂ V ≤ Nat.card I := by
  let S : Set V := Set.range fun g : G => σ g x
  let U : Subrepresentation σ := ⟨Submodule.span ℂ S, by
    intro g v hv
    refine Submodule.span_induction (p := fun w _ => σ g w ∈ Submodule.span ℂ S) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun c _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ c ha) hv
    rintro _ ⟨h, rfl⟩
    apply Submodule.subset_span
    exact ⟨g * h, by
      change σ (g * h) x = σ g (σ h x)
      rw [map_mul]
      rfl⟩⟩
  have hU : U ≠ ⊥ := by
    intro h
    apply hx
    have hxU : x ∈ U := Submodule.subset_span ⟨1, by
      change σ 1 x = x
      rw [map_one]
      rfl⟩
    rw [h] at hxU
    change x ∈ (⊥ : Submodule ℂ V) at hxU
    simpa using hxU
  have ht : U = ⊤ := (eq_bot_or_eq_top U).resolve_left hU
  have he : Submodule.span ℂ S = ⊤ := congrArg Subrepresentation.toSubmodule ht
  have := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  apply finrank_le_of_span_eq_top
  have hsub : S ⊆ Set.range f := by rintro _ ⟨g, rfl⟩; exact hf g
  apply top_unique
  rw [← he]
  exact Submodule.span_mono hsub

private def tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Mat ι) : TraceZero ι :=
  ⟨M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1, by
    change Matrix.trace (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]⟩

private theorem tracelessPart_conjugation {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ) (g x : G) :
    (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation g
      (tracelessPart (ρ x).val) = tracelessPart (ρ (g * x * g⁻¹)).val := by
  let u := matrixUnitHom ρ
  let L := conjugationRepresentation u g
  have hM : L (ρ x).val = (ρ (g * x * g⁻¹)).val := by
    change (u g : Mat ι) * (u x : Mat ι) * (↑(u g)⁻¹ : Mat ι) = (u (g * x * g⁻¹) : Mat ι)
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  have h1 : L 1 = 1 := by
    change (u g : Mat ι) * 1 * (↑(u g)⁻¹ : Mat ι) = 1
    rw [mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have htr : Matrix.trace (ρ (g * x * g⁻¹)).val = Matrix.trace (ρ x).val :=
    hM ▸ Matrix.trace_units_conj (u g) (ρ x).val
  apply Subtype.ext
  change L ((ρ x).val - (Matrix.trace (ρ x).val / (Fintype.card ι : ℂ)) • 1) = _
  rw [map_sub, map_smul, hM, h1]
  exact congrArg (fun t => (ρ (g * x * g⁻¹)).val - (t / (Fintype.card ι : ℂ)) • 1) htr.symm

private theorem tracelessPart_ne_zero {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) {x : G} (hx : x ∉ Subgroup.center G) :
    tracelessPart (ρ x).val ≠ (0 : TraceZero ι) := by
  intro h
  have hscalar : (ρ x).val = (Matrix.trace (ρ x).val / (Fintype.card ι : ℂ)) • 1 :=
    sub_eq_zero.mp (congrArg Subtype.val h)
  apply hx (Subgroup.mem_center_iff.mpr fun y => hρ (Subtype.ext ?_))
  rw [map_mul, map_mul]
  change (ρ y).val * (ρ x).val = (ρ x).val * (ρ y).val
  rw [hscalar, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

private theorem psp_higher_index_dvd_two {Q : Type*} [Group Q] [Finite Q]
    (A : AlmostSimpleData Q) {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5) (hK : LieModel K .PSp a p 1) :
    A.simpleSubgroup.index ∣ 2 := by
  apply (index_dvd_card_outer A).trans
  change Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) ∣ 2
  rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
  obtain ⟨-, -, -, -, h⟩ := symplectic_model_outer_two_part_bound K a p 1
    (hK.statedClassicalModel_of_ne_zero (by omega))
  have hh := h ha
  rcases hp with rfl | rfl <;> exact hh

/-- A symplectic transvection's conjugates bound the dimension of the
actual trace-zero module in the higher-rank, odd-prime families. -/
theorem psp_higher_moment_two_transvection_bound {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ) (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) : Fintype.card ι ^ 2 - 1 ≤ 2 * p ^ (2 * a) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, _, _, hF, u, b, -, hb, -, -⟩ := psp_higher_actual_perfect_lift A e ha hp hK
  let Q := G ⧸ Subgroup.center G
  let T := A.simpleSubgroup
  have : T.Normal := A.minimalNormal.1
  let π := QuotientGroup.mk' (Subgroup.center G)
  let q := QuotientGroup.mk' T
  let f := q.comp π
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective T).comp (QuotientGroup.mk'_surjective _)
  let s : Q ⧸ T → G := fun y => Classical.choose (hf y)
  have hs (y) : f (s y) = y := Classical.choose_spec (hf y)
  let β := (socleLift A).subtype.comp b
  let v₀ : SpSpace a F := Pi.single (Sum.inl ⟨0, by omega⟩) 1
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h' := congrFun h (Sum.inl ⟨0, by omega⟩)
    exact one_ne_zero (by simpa only [v₀, Pi.single_eq_same, Pi.zero_apply] using h')
  have hcomm (w : StatedSp a F) :
      u (socleLiftProjection A (b w)) = (w : StatedProj (StatedSp a F)) :=
    congrArg (fun m : StatedSp a F →* StatedProj (StatedSp a F) => m w) hb
  have hz : β (transvection v₀) ∉ Subgroup.center G := by
    intro h
    have hp' : socleLiftProjection A (b (transvection v₀)) = 1 :=
      Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h)
    have he := hcomm (transvection v₀)
    rw [hp', map_one] at he
    exact transvection_not_scalar hv₀ he.symm
  let σ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  have : IsIrreducible σ := traceZero_irreducible ρ hd hm
  let w (v : SpSpace a F) : TraceZero ι := tracelessPart (ρ (β (transvection v))).val
  let moments : (Q ⧸ T) × SpSpace a F → TraceZero ι := fun z => σ (s z.1) (w z.2)
  have horb (g : G) : σ g (w v₀) ∈ Set.range moments := by
    let g₀ := s (f g)
    let z := g₀⁻¹ * g
    have hzT : π z ∈ T := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f z = 1
      rw [map_mul, map_inv, show f g₀ = f g from hs _, inv_mul_cancel]
    let zT : T := ⟨π z, hzT⟩
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (SymplecticHigher.spScalars a F) (u zT)
    have hproj : π (β t) = π z := congrArg Subtype.val (u.injective ((hcomm t).trans ht))
    have hconj : z * β (transvection v₀) * z⁻¹ = β (t * transvection v₀ * t⁻¹) := by
      have h' := TorusLift.conj_eq_of_map_eq (π := π)
        (by rw [QuotientGroup.ker_mk']) hproj.symm (β (transvection v₀))
      rw [h', map_mul, map_mul, map_inv]
    refine ⟨(f g, spEnd t v₀), ?_⟩
    have hg : g = g₀ * z := by dsimp [z]; group
    change σ g₀ (w (spEnd t v₀)) = σ g (w v₀)
    rw [hg, map_mul, Module.End.mul_apply]
    congr 1
    change w (spEnd t v₀) = σ z (w v₀)
    rw [show σ z (w v₀) = tracelessPart (ρ (z * β (transvection v₀) * z⁻¹)).val
      from tracelessPart_conjugation ρ z _ , hconj, conj_transvection]
  have h := finrank_le_card_of_orbit_in_range σ (tracelessPart_ne_zero ρ hρ hz) moments horb
  have hindex : T.index ≤ 2 := Nat.le_of_dvd (by decide)
    (psp_higher_index_dvd_two A e ha hp hK)
  have hFd : finrank F (SpSpace a F) = 2 * a := by
    change finrank F (Fin a ⊕ Fin a → F) = 2 * a
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have hFcard : Nat.card (SpSpace a F) = p ^ (2 * a) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hFd, hF]
  change finrank ℂ (TraceZero ι) ≤ Nat.card ((Q ⧸ T) × SpSpace a F) at h
  rw [finrank_traceZero, Nat.card_prod, hFcard] at h
  exact h.trans (Nat.mul_le_mul_right _ hindex)

/-- PSp₆(3) is impossible in the original unitary dyadic moment-two
action of degree at least sixteen. -/
theorem no_psp_six_three_socle_of_moment_two {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) (hK : LieModel K .PSp 3 3 1) : False := by
  have h16 : 16 ≤ Fintype.card ι := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hb := psp_higher_moment_two_transvection_bound ρ hρ (by omega) hm A e le_rfl
    (Or.inl rfl) hK
  have hsmall : j ≤ 5 := by
    by_contra! hn
    have hpow : (2 : ℕ) ^ 6 ≤ Fintype.card ι := by
      rw [hd]
      exact Nat.pow_le_pow_right (by decide) hn
    have he := Nat.pow_le_pow_left hpow 2
    norm_num at he hb
    omega
  have hmdiv := psp_higher_moment_two_degree_divisibility ρ (by omega) hm A e le_rfl
    (Or.inl rfl) hK
  rw [hd] at hmdiv
  interval_cases j
  all_goals exact (by decide : ¬ (_ ∣ _)) hmdiv

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
