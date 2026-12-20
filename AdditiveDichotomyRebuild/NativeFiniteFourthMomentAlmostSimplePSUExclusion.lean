import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUExtraspecial

/-! The original unitary moment-two representation in dyadic dimension
at least sixteen cannot have a PSU_n(2) socle. Its extraspecial axis
kernel lifts into the original group and forces the contradictory
degree bound d ≥ 2^(n−2). -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint NativeResidualAlmostSimple Representation Module
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

/-- A finite 2-subgroup in the image lifts injectively through a finite
surjection whose kernel has odd order, by the actual Sylow subgroup of
its full preimage. -/
theorem exists_injective_lift_of_odd_kernel {P E K : Type*}
    [Group P] [Finite P] [Group E] [Finite E] [Group K]
    (hP : IsPGroup 2 P) (f : E →* K) (hf : Function.Surjective f)
    (hc : Nat.Coprime 2 (Nat.card f.ker)) (a : P →* K) (ha : Function.Injective a) :
    ∃ b : P →* E, Function.Injective b ∧ f.comp b = a := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := a.range
  let u := f.subgroupComap L
  have hu : Function.Surjective u := f.subgroupComap_surjective L hf
  let S : Sylow 2 (L.comap f) := Classical.choice Sylow.nonempty
  let PP : Subgroup (L.comap f) := S
  let b₀ := (L.comap f).subtype.comp PP.subtype
  have hb₀ : Function.Injective b₀ := Subtype.val_injective.comp Subtype.val_injective
  have hfin := injective_comp_of_coprime_two S.isPGroup' b₀ hb₀ f hc
  let v := u.comp PP.subtype
  have hv : Function.Injective v := fun x y h => hfin (congrArg Subtype.val h)
  let T := S.mapSurjective hu
  have htop : IsPGroup 2 (⊤ : Subgroup L) :=
    ((hP.of_equiv (MonoidHom.ofInjective ha)).to_subgroup ⊤)
  have hmap : PP.map u = ⊤ := top_unique (htop.le_sylow_of_normal T)
  have hv' : Function.Surjective v := by
    intro y
    have hy : y ∈ PP.map u := hmap ▸ Subgroup.mem_top y
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let e := MulEquiv.ofBijective v ⟨hv, hv'⟩
  let c := MonoidHom.ofInjective ha
  let b := b₀.comp (e.symm.toMonoidHom.comp c.toMonoidHom)
  refine ⟨b, hb₀.comp (e.symm.injective.comp c.injective), MonoidHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (c x))

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The original faithful action detects the actual unitary axis kernel
in its quasisimple lift, giving its complex dimension lower bound. -/
theorem psu_two_original_faithful_degree_lower
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {n : ℕ} (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) :
    2 ^ (n - 2) ≤ Fintype.card ι := by
  have hcop := socleLiftProjection_kernel_coprime_psu_two A e hn hK
  obtain ⟨P, _, _, hP, hcard, a, ha⟩ := psu_two_has_extraspecial_axis (by omega) hK
  let a' := e.symm.toMonoidHom.comp a
  obtain ⟨b, hb, -⟩ := exists_injective_lift_of_odd_kernel hP.1 (socleLiftProjection A)
    (socleLiftProjection_surjective A) hcop a' (e.symm.injective.comp ha)
  let f := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp f
  have hσ : Function.Injective σ := by
    intro x y heq
    apply hb
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective heq
  have hdeg := extraspecial_two_faithful_finrank_lower hP hcard σ hσ
  simpa only [Module.finrank_fintype_fun_eq_card] using hdeg

/-- Full exclusion of the actual `PSU_n(2)` alternative in the dyadic
moment-two case, with the original faithful representation as input. -/
theorem no_psu_two_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {n : ℕ} (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1) : False := by
  have hrank := twice_width_le_psu_two_rank_of_moment_two ρ hm hj hd A e hn hK
  have hdeg := psu_two_original_faithful_degree_lower ρ hρ A e (by omega) hK
  rw [hd] at hdeg
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hdeg
  omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
