import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerCentralizer
import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimeTransfer
import CFSG.RankThree.OrthogonalInvolutions.Basic
import Mathlib.GroupTheory.IsPerfect
import CFSG.Quasithin.SteinbergCGA7ListedActorSupport
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! A primitive-period element two dimensions short of full degree has
an irreducible moving space and a two-dimensional fixed space. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Submodule
open NativePauliTransitiveCore (primitive_binary_isIrreducible primitive_binary_order)
open CFSG.Timmesfeld CFSG.LinearAlgebra
open CFSG.Quasithin.G11 (restrictHom restrictHom_eq_one_iff)
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.RankThree.OrthogonalInvolutions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
private theorem preserves_commSpace {g c : V ≃ₗ[ZMod 2] V} (h : Commute c g)
    {v : V} (hv : v ∈ commSpace g) : c v ∈ commSpace g := by
  obtain ⟨w,rfl⟩ := mem_commSpace.mp hv
  have hc := congrArg (fun a : V ≃ₗ[ZMod 2] V => a w) h.eq
  exact mem_commSpace.mpr ⟨c w,by rw [map_sub,show c (g w) = g (c w) from hc]⟩

omit [FiniteDimensional (ZMod 2) V] in
private theorem preserves_fixSpace {g c : V ≃ₗ[ZMod 2] V} (h : Commute c g)
    {v : V} (hv : v ∈ fixSpace g) : c v ∈ fixSpace g := by
  have hc := congrArg (fun a : V ≃ₗ[ZMod 2] V => a v) h.eq
  change c (g v) = g (c v) at hc
  exact mem_fixSpace.mpr (hc.symm.trans (congrArg c (mem_fixSpace.mp hv)))

private def cRestrict (g : V ≃ₗ[ZMod 2] V) :
    Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) →*
      (commSpace g ≃ₗ[ZMod 2] commSpace g) :=
  restrictHom _ _ fun _ hc _ hv => preserves_commSpace
    (Subgroup.mem_centralizer_singleton_iff.mp hc) hv

private def fRestrict (g : V ≃ₗ[ZMod 2] V) :
    Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) →*
      (fixSpace g ≃ₗ[ZMod 2] fixSpace g) :=
  restrictHom _ _ fun _ hc _ hv => preserves_fixSpace
    (Subgroup.mem_centralizer_singleton_iff.mp hc) hv

private theorem moving_finrank_period {g : V ≃ₗ[ZMod 2] V} {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hg : g ^ r = 1) :
    r ∣ 2 ^ finrank (ZMod 2) (commSpace g) - 1 := by
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fact r.Prime := ⟨hr⟩
  have hP : IsPGroup r (Subgroup.zpowers g) := by
    rintro ⟨x,k,rfl⟩
    refine ⟨1,Subtype.ext ?_⟩
    change (g ^ k) ^ r ^ 1 = 1
    rw [pow_one,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hg,one_zpow]
  have hfix : MulAction.fixedPoints (Subgroup.zpowers g) V = (fixSpace g : Set V) := by
    ext v
    rw [MulAction.mem_fixedPoints,SetLike.mem_coe,mem_fixSpace]
    refine ⟨fun h => h ⟨g,Subgroup.mem_zpowers g⟩,?_⟩
    rintro h ⟨x,hx⟩
    have hg' : g ∈ MulAction.stabilizer (V ≃ₗ[ZMod 2] V) v := h
    exact Subgroup.zpowers_le.mpr hg' hx
  have hcong := hP.card_modEq_card_fixedPoints V
  rw [hfix] at hcong
  change Nat.card V ≡ Nat.card (fixSpace g) [MOD r] at hcong
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := fixSpace g),
    ← finrank_commSpace_add_finrank_fixSpace g,Nat.card_zmod] at hcong
  have hle : 2 ^ finrank (ZMod 2) (fixSpace g) ≤
      2 ^ (finrank (ZMod 2) (commSpace g) + finrank (ZMod 2) (fixSpace g)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hh := (Nat.modEq_iff_dvd' hle).mp hcong.symm
  rw [pow_add,mul_comm,← Nat.mul_sub_one] at hh
  exact (((hr.coprime_iff_not_dvd.mpr (fun h => hr2
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))).pow_right _).dvd_of_dvd_mul_left hh)

omit [FiniteDimensional (ZMod 2) V] in
private theorem moving_inf_fixed_eq_bot {g : V ≃ₗ[ZMod 2] V} {r : ℕ}
    (hr : Odd r) (hg : g ^ r = 1) : commSpace g ⊓ fixSpace g = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨hvM,hvF⟩ := Submodule.mem_inf.mp hv
  obtain ⟨w,rfl⟩ := mem_commSpace.mp hvM
  have hfix := mem_fixSpace.mp hvF
  have he (k : ℕ) : (g ^ k) w = w + k • (g w - w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',LinearEquiv.mul_apply,ih,map_add,map_nsmul,hfix,succ_nsmul]
      abel
  have hz : r • (g w - w) = 0 := by simpa [hg] using (he r).symm
  obtain ⟨x,rfl⟩ := hr
  rw [succ_nsmul,mul_nsmul,two_nsmul,ZModModule.add_self,nsmul_zero,zero_add] at hz
  exact hz

private theorem nearSinger_facts {d r : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d))
    (hV : finrank (ZMod 2) V = 2*d+2) {g : V ≃ₗ[ZMod 2] V} (hg : orderOf g = r) :
    finrank (ZMod 2) (commSpace g) = 2*d ∧ finrank (ZMod 2) (fixSpace g) = 2 ∧
      commSpace g ⊔ fixSpace g = ⊤ ∧
      orderOf (cRestrict g ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩) = r := by
  have hgpow : g^r = 1 := hg ▸ pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := fun h => hr.prime.ne_one (hg.symm.trans (h ▸ orderOf_one))
  have hr2 := hr.ne_two (by omega)
  have hdiv := (hr.dvd_sub_one_iff (by omega) _).mp
    (moving_finrank_period hr.prime hr2 hgpow)
  have hpos := one_le_finrank_commSpace hg1
  have hsum := finrank_commSpace_add_finrank_fixSpace g
  rw [hV] at hsum
  have hD : finrank (ZMod 2) (commSpace g) = 2*d := by
    obtain ⟨k,hk⟩ := hdiv
    have hk1 : k = 1 := by
      by_contra hn
      have hk2 : 2 ≤ k := by
        have : k ≠ 0 := by
          intro he
          exact (Nat.ne_of_gt hpos) (by simpa [he] using hk)
        omega
      have h2 := Nat.mul_le_mul_left (2*d) hk2
      simp only [Nat.mul_two, ← hk] at h2
      omega
    simpa only [hk1,mul_one] using hk
  have hbot : commSpace g ⊓ fixSpace g = ⊥ :=
    moving_inf_fixed_eq_bot
      (hr.prime.odd_of_ne_two hr2) hgpow
  have htop : commSpace g ⊔ fixSpace g = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hzero : finrank (ZMod 2) ↥(commSpace g ⊓ fixSpace g) = 0 := by
      rw [hbot,finrank_bot]
    have ht := Submodule.finrank_sup_add_finrank_inf_eq (commSpace g) (fixSpace g)
    rw [hzero,add_zero] at ht
    exact ht.trans (hsum.trans hV.symm)
  let g' : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) :=
    ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let : Fact r.Prime := ⟨hr.prime⟩
  have hpow : (cRestrict g g')^r = 1 := by
    rw [← map_pow,show g'^r = 1 from Subtype.ext hgpow,map_one]
  have hne : cRestrict g g' ≠ 1 := by
    intro he
    have hle : commSpace g ≤ fixSpace g := fun v hv =>
      mem_fixSpace.mpr (restrictHom_eq_one_iff.mp he v hv)
    rw [inf_eq_left.mpr hle] at hbot
    rw [hbot,finrank_bot] at hD
    omega
  exact ⟨hD,by omega,htop,orderOf_eq_prime hpow hne⟩

private theorem order_dvd_moving_field_of_commutes {d r : ℕ}
    (hd : 3 ≤ d) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hV : finrank (ZMod 2) V = 2*d+2) {g : V ≃ₗ[ZMod 2] V} (hg : orderOf g = r)
    (c : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V))) :
    orderOf (cRestrict g c) ∣ 2^(2*d)-1 := by
  obtain ⟨hD,_,_,hg'⟩ := nearSinger_facts hd hr hV hg
  let W := commSpace g
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) W
  let a := e.symm (cRestrict g ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩)
  let b := e.symm (cRestrict g c)
  have ha : orderOf a = r := (MulEquiv.orderOf_eq _ _).trans hg'
  have hab : Commute a b := by
    apply Commute.map _ (e.symm.toMonoidHom.comp (cRestrict g))
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
  have hb : b ∈ Subgroup.centralizer (Subgroup.zpowers a : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨k,rfl⟩
    exact (hab.zpow_left k).eq
  let : Fact r.Prime := ⟨hr.prime⟩
  obtain ⟨-,j,hj,hjd,_,hbj,-⟩ := irreducible_binary_linear_centralizer_field_degree_bound
    (by omega : 1 ≤ 2*d) hD (Subgroup.zpowers a)
    (primitive_binary_isIrreducible (by omega) hr hD ha) b hb
  change orderOf (e.symm (cRestrict g c)) ∣ _ at hbj
  rw [MulEquiv.orderOf_eq] at hbj
  exact hbj.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hjd)

/-- No prime of period incompatible with the large moving space, and
too large for the two-dimensional fixed space, centralizes this element. -/
theorem no_commuting_nearSinger_prime {d r q k : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hq : IsPrimitivePrimeDivisor q k)
    (hk : 2 < k) (hkd : ¬ k ∣ 2*d)
    (hV : finrank (ZMod 2) V = 2*d+2) {g c : V ≃ₗ[ZMod 2] V}
    (hg : orderOf g = r) (hc : orderOf c = q) (hComm : Commute g c) : False := by
  obtain ⟨_,hF,htop,_⟩ := nearSinger_facts hd hr hV hg
  let c' : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) :=
    ⟨c,Subgroup.mem_centralizer_singleton_iff.mpr hComm.eq.symm⟩
  let : Fact q.Prime := ⟨hq.prime⟩
  have hqpow : c'^q = 1 := Subtype.ext (hc ▸ pow_orderOf_eq_one c)
  have hUp : (cRestrict g c')^q = 1 := by rw [← map_pow,hqpow,map_one]
  have hFp : (fRestrict g c')^q = 1 := by rw [← map_pow,hqpow,map_one]
  have hU : cRestrict g c' = 1 := by
    by_contra h
    exact hkd ((hq.dvd_sub_one_iff (by omega) _).mp
      (orderOf_eq_prime hUp h ▸ order_dvd_moving_field_of_commutes hd hr hV hg c'))
  have hF' : fRestrict g c' = 1 := by
    by_contra h
    let : Finite (fixSpace g) := Module.finite_of_finite (ZMod 2)
    have hineq := orderOf_two_le_finrank_of_orderOf (hq.ne_two (by omega))
      (orderOf_eq_prime hFp h)
    rw [primitive_binary_order (by omega) hq,hF] at hineq
    omega
  have hOne : c = 1 := by
    have hW : commSpace g ≤ fixSpace c := fun v hv =>
      mem_fixSpace.mpr (restrictHom_eq_one_iff.mp hU v hv)
    have hT : fixSpace g ≤ fixSpace c := fun v hv =>
      mem_fixSpace.mpr (restrictHom_eq_one_iff.mp hF' v hv)
    have he := sup_le hW hT
    rw [htop] at he
    apply LinearEquiv.ext
    intro v
    exact mem_fixSpace.mp (he (Submodule.mem_top : v ∈ ⊤))
  rw [hOne,orderOf_one] at hc
  exact hq.prime.ne_one hc.symm

/-- In degree two above its period, no element with that primitive
period centralizes a normal simple subgroup with an involution and no
nonzero common fixed vector. -/
theorem no_normal_simple_commutes_nearSinger {d r : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hV : finrank (ZMod 2) V = 2*d+2)
    {g : V ≃ₗ[ZMod 2] V} (hg : orderOf g = r)
    {N : Type} [Group N] [IsSimpleGroup N] (ρ : N →* (V ≃ₗ[ZMod 2] V))
    (hρ : Function.Injective ρ) (h₂ : 2 ∣ Nat.card N)
    (hfix : ∀ v : V, (∀ x, ρ x v = v) → v = 0)
    (hComm : ∀ x, Commute g (ρ x)) : False := by
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite N := Finite.of_injective ρ hρ
  let C := Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V))
  let f : N →* C := ρ.codRestrict C fun x => Subgroup.mem_centralizer_singleton_iff.mpr (hComm x).eq.symm
  let φ := (cRestrict g).comp f
  have hnt : φ.ker ≠ ⊤ := by
    intro he
    have hbot : commSpace g = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      exact hfix v fun x => by
        have hx : x ∈ φ.ker := he.symm ▸ Subgroup.mem_top x
        exact restrictHom_eq_one_iff.mp (show cRestrict g (f x) = 1 from hx) v hv
    have hD := (nearSinger_facts hd hr hV hg).1
    rw [hbot,finrank_bot] at hD
    omega
  have hinj := (MonoidHom.ker_eq_bot_iff φ).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hnt)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 h₂
  have hxφ : orderOf (φ x) = 2 := (orderOf_injective φ hinj x).trans hx
  have hdiv := order_dvd_moving_field_of_commutes hd hr hV hg (f x)
  change orderOf (φ x) ∣ _ at hdiv
  rw [hxφ] at hdiv
  have hbad := Nat.dvd_sub (dvd_pow_self 2 (by omega : 2*d ≠ 0)) hdiv
  rw [Nat.sub_sub_self Nat.one_le_two_pow] at hbad
  exact (by decide : ¬ 2 ∣ (1:ℕ)) hbad

/-- The moving-space restriction of the binary centralizer of a near-Singer
element is abelian. -/
private theorem commute_moving_restrictions {d r : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hV : finrank (ZMod 2) V = 2*d+2)
    {g : V ≃ₗ[ZMod 2] V} (hg : orderOf g = r)
    (a b : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V))) :
    Commute (cRestrict g a) (cRestrict g b) := by
  let W := commSpace g
  obtain ⟨hD,_,_,hg'⟩ := nearSinger_facts hd hr hV hg
  let : Finite W := Module.finite_of_finite (ZMod 2)
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by
    change 0 < finrank (ZMod 2) (commSpace g)
    omega)
  let : Fact r.Prime := ⟨hr.prime⟩
  let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) W).symm
  let x := cRestrict g ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let X := Subgroup.zpowers x
  have hI : CFSG.QuasithinUnique.Setup.Offender.IsIrrAct X := by
    intro U hU
    apply primitive_binary_isIrreducible (by omega) hr hD ((E.orderOf_eq x).trans hg') U
    rintro _ ⟨j,rfl⟩ w hw
    have hmap : E (x^j) = E x ^ j := map_zpow E x j
    change ((E x)^j).val w ∈ U
    rw [← hmap]
    exact hU (x^j) ⟨j,rfl⟩ w hw
  obtain ⟨F,_,_,_,_,_,hComm,_,_,_⟩ :=
    CFSG.QuasithinUnique.Setup.Offender.finite_irreducible_endomorphism_field_core X hI
  have hScalar (y : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V))) :
      ∃ c : F, ∀ w : W, cRestrict g y w = c • w := by
    apply (hComm (cRestrict g y).toLinearMap).mp
    have hy : Commute x (cRestrict g y) := by
      apply Commute.map _ (cRestrict g)
      apply Subtype.ext
      exact (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm
    rintro _ ⟨j,rfl⟩ w
    exact congrArg (fun e : W ≃ₗ[ZMod 2] W => e w) (hy.zpow_left j).eq.symm
  obtain ⟨ca,ha⟩ := hScalar a
  obtain ⟨cb,hb⟩ := hScalar b
  apply LinearEquiv.ext
  intro w
  change cRestrict g a (cRestrict g b w) = cRestrict g b (cRestrict g a w)
  rw [ha,hb,hb,ha,smul_smul,smul_smul,mul_comm ca cb]

/-- A perfect group in a near-Singer centralizer acts trivially. The
action on the moving space has abelian image, and the fixed space has
binary dimension two with solvable linear group. -/
theorem perfect_group_centralizing_nearSinger_eq_one {d r : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hV : finrank (ZMod 2) V = 2*d+2)
    {g : V ≃ₗ[ZMod 2] V} (hg : orderOf g = r) {N : Type} [Group N] [Group.IsPerfect N]
    (ρ : N →* (V ≃ₗ[ZMod 2] V))
    (hComm : ∀ x, Commute g (ρ x)) (x : N) : ρ x = 1 := by
  let C := Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V))
  let f : N →* C := ρ.codRestrict C fun x =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hComm x).eq.symm
  let φ := (cRestrict g).comp f
  let ψ := (fRestrict g).comp f
  obtain ⟨_,hF,htop,_⟩ := nearSinger_facts hd hr hV hg
  let : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  let : IsMulCommutative φ.range := IsMulCommutative.of_comm (by
    rintro ⟨_,y,rfl⟩ ⟨_,z,rfl⟩
    exact Subtype.ext (commute_moving_restrictions hd hr hV hg (f y) (f z)).eq)
  have hφ : φ x = 1 :=
    congrArg Subtype.val (show φ.rangeRestrict x = 1 from
      Group.IsPerfect.subsingleton_of_isMulCommutative.elim _ _)
  obtain ⟨e⟩ := CFSG.Quasithin.SteinbergCG.nonempty_mulEquiv_perm_three (V := fixSpace g) hF
  let : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  let : Group.IsSolvable (fixSpace g ≃ₗ[ZMod 2] fixSpace g) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  let : Group.IsPerfect ψ.range := Group.IsPerfect.range ψ
  have hs : Subsingleton ψ.range := not_nontrivial_iff_subsingleton.mp
    (fun h => @Group.IsPerfect.not_isSolvable _ _ h inferInstance inferInstance)
  have hψ : ψ x = 1 := congrArg Subtype.val (hs.elim (ψ.rangeRestrict x) 1)
  have hM : commSpace g ≤ fixSpace (ρ x) := fun v hv =>
    mem_fixSpace.mpr (restrictHom_eq_one_iff.mp
      (show cRestrict g (f x) = 1 from hφ) v hv)
  have hFix : fixSpace g ≤ fixSpace (ρ x) := fun v hv =>
    mem_fixSpace.mpr (restrictHom_eq_one_iff.mp
      (show fRestrict g (f x) = 1 from hψ) v hv)
  have hWhole : ⊤ ≤ fixSpace (ρ x) := htop ▸ sup_le hM hFix
  exact LinearEquiv.ext fun v => mem_fixSpace.mp (hWhole (mem_top : v ∈ ⊤))

/-- A commuting prime with period equal to the moving half-dimension
would violate the norm-one order in the moving symplectic space. -/
theorem no_commuting_nearSinger_isometry_pair {d r q : ℕ} (hd : 3 ≤ d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (hq : IsPrimitivePrimeDivisor q d)
    (hV : finrank (ZMod 2) V = 2*d+2) {g c : V ≃ₗ[ZMod 2] V}
    (hg : orderOf g = r) (hc : orderOf c = q) (hComm : Commute g c)
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate)
    (hSym : ∀ x y, B x y = B y x)
    (hgB : ∀ x y, B (g x) (g y) = B x y)
    (hcB : ∀ x y, B (c x) (c y) = B x y) : False := by
  let W := commSpace g
  let U := fixSpace g
  obtain ⟨hW,hU,htop,hg'⟩ := nearSinger_facts hd hr hV hg
  let g' : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) :=
    ⟨g,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let c' : Subgroup.centralizer ({g} : Set (V ≃ₗ[ZMod 2] V)) :=
    ⟨c,Subgroup.mem_centralizer_singleton_iff.mpr hComm.eq.symm⟩
  let : Fact q.Prime := ⟨hq.prime⟩
  let : Fact r.Prime := ⟨hr.prime⟩
  have hqPow : c'^q = 1 := Subtype.ext (hc ▸ pow_orderOf_eq_one c)
  have hPowU : (fRestrict g c')^q = 1 := by rw [← map_pow,hqPow,map_one]
  have hFix : fRestrict g c' = 1 := by
    by_contra h
    let : Finite U := Module.finite_of_finite (ZMod 2)
    have hlarge := orderOf_two_le_finrank_of_orderOf (hq.ne_two (by omega))
      (orderOf_eq_prime hPowU h)
    rw [primitive_binary_order (by omega) hq,hU] at hlarge
    omega
  have hMov : cRestrict g c' ≠ 1 := by
    intro h
    have hWc : W ≤ fixSpace c := fun v hv =>
      mem_fixSpace.mpr (restrictHom_eq_one_iff.mp h v hv)
    have hUc : U ≤ fixSpace c := fun v hv =>
      mem_fixSpace.mpr (restrictHom_eq_one_iff.mp hFix v hv)
    have hWhole : ⊤ ≤ fixSpace c := htop ▸ sup_le hWc hUc
    have hOne : c = 1 := LinearEquiv.ext fun v =>
      mem_fixSpace.mp (hWhole (mem_top : v ∈ ⊤))
    exact hq.prime.ne_one (hc.symm.trans (hOne ▸ orderOf_one))
  have hPowW : (cRestrict g c')^q = 1 := by rw [← map_pow,hqPow,map_one]
  have hCWOrder : orderOf (cRestrict g c') = q := orderOf_eq_prime hPowW hMov
  have hOrth (w u : V) (hw : w ∈ W) (hu : u ∈ U) : B w u = 0 := by
    obtain ⟨v,rfl⟩ := mem_commSpace.mp hw
    have hgU := mem_fixSpace.mp hu
    rw [B.map_sub,LinearMap.sub_apply]
    have he : B (g v) u = B v u := by
      calc
        B (g v) u = B (g v) (g u) := by rw [hgU]
        _ = B v u := hgB v u
    rw [he,sub_self]
  let BW := B.restrict W
  have hBW : BW.Nondegenerate := by
    have hLeft (w : W) (hw : ∀ z : W, BW w z = 0) : w = 0 := by
      apply Subtype.ext
      apply hB.1
      intro v
      have hv : v ∈ W ⊔ U := htop.symm ▸ (mem_top : v ∈ ⊤)
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
      change B w.val (x+y) = 0
      rw [LinearMap.map_add,show B w.val x = 0 from hw ⟨x,hx⟩,hOrth _ _ w.property hy,add_zero]
    exact ⟨hLeft,fun w hw => hLeft w fun z => (hSym w.val z.val).trans (hw z)⟩
  let E := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) W
  let a := E.symm (cRestrict g g')
  let b := E.symm (cRestrict g c')
  have ha : orderOf a = r := (E.symm.orderOf_eq _).trans hg'
  have hb : orderOf b = q := (E.symm.orderOf_eq _).trans hCWOrder
  have hab : Commute a b := by
    apply Commute.map _ (E.symm.toMonoidHom.comp (cRestrict g))
    exact Subtype.ext hComm.eq
  have hdvd := NativePauliTransitiveCore.order_dvd_norm_one_of_commutes_primitive
    (by omega) hr hW ha hab BW hBW
    (fun x y => hgB x.val y.val) (fun x y => hcB x.val y.val)
  rw [hb] at hdvd
  exact ((hq.dvd_add_one_iff (by omega) d).mp hdvd).2 dvd_rfl

/-- A faithful group commuting with an irreducible binary action and a
primitive period two below the dimension has order dividing three. -/
theorem card_dvd_three_of_centralizing_irreducible_with_nearSinger
    {d r : ℕ} (hd : 3 ≤ d) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hV : finrank (ZMod 2) V = 2*d+2) {N C : Type*} [Group N] [Group C] [Finite C]
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (φ : C →* (V ≃ₗ[ZMod 2] V)) (hφ : Function.Injective φ)
    (hI : ∀ W : Submodule (ZMod 2) V, (∀ n v, v ∈ W → ρ n v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hComm : ∀ c n, Commute (φ c) (ρ n)) (g : N) (hg : orderOf (ρ g) = r) :
    Nat.card C ∣ 3 := by
  classical
  let : Finite V := Module.finite_of_finite (ZMod 2)
  obtain ⟨_,hF,_,_⟩ := nearSinger_facts hd hr hV hg
  let F := fixSpace (ρ g)
  let X := {v : F // v ≠ 0}
  have hX : Nat.card X = 3 := by
    rw [NativePauliTransitiveCore.card_nonzero_binary_space (d := 1) (by simpa using hF)]
    decide
  let f : C →* (F ≃ₗ[ZMod 2] F) := (fRestrict (ρ g)).comp
    (φ.codRestrict _ fun c => Subgroup.mem_centralizer_singleton_iff.mpr (hComm c g).eq)
  let act (c : C) (x : X) : X :=
    ⟨f c x.val,fun h => x.property ((f c).injective (h.trans (map_zero (f c)).symm))⟩
  let : MulAction C X :=
    { smul := act
      one_smul := fun x => Subtype.ext (by change f 1 x.val = x.val; rw [map_one]; rfl)
      mul_smul := fun c h x => Subtype.ext (by
        change f (c*h) x.val = f c (f h x.val)
        rw [map_mul]; rfl) }
  have hFree (c : C) (x : X) (hc : c • x = x) : c = 1 := by
    have hx : φ c x.val.val = x.val.val := congrArg (fun y : X => y.val.val) hc
    let W := fixSpace (φ c)
    have hW : W = ⊤ := (hI W (fun n v hv => mem_fixSpace.mpr (by
      have he := congrArg (fun a : V ≃ₗ[ZMod 2] V => a v) (hComm c n).eq
      change φ c (ρ n v) = ρ n (φ c v) at he
      simpa only [mem_fixSpace.mp hv] using he))).resolve_left (fun he => by
      have hxW : x.val.val ∈ W := mem_fixSpace.mpr hx
      rw [he, Submodule.mem_bot] at hxW
      exact x.property (Subtype.ext hxW))
    apply hφ
    rw [map_one]
    apply LinearEquiv.ext
    intro v
    have hv : v ∈ W := by rw [hW]; exact Submodule.mem_top
    exact mem_fixSpace.mp hv
  obtain ⟨x⟩ : Nonempty X := Finite.card_pos_iff.mp (by rw [hX]; decide)
  have hSmall := Nat.card_le_card_of_injective (fun c : C => c • x) (fun c t h => by
    change c • x = t • x at h
    have hFix : (t⁻¹*c) • x = x := by rw [mul_smul,h,inv_smul_smul]
    exact (inv_mul_eq_one.mp (hFree (t⁻¹*c) x hFix)).symm)
  rw [hX] at hSmall
  have hNotTwo : Nat.card C ≠ 2 := by
    intro hTwo
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hTwo)
    obtain ⟨y,hy⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hX]; decide)
    have hOne (c : C) : c = 1 := hFree c y (MulAction.mem_fixedPoints.mp hy c)
    let : Subsingleton C := ⟨fun a b => (hOne a).trans (hOne b).symm⟩
    have hcard : Nat.card C = 1 := Nat.card_unique
    omega
  have hpos : 0 < Nat.card C := Nat.card_pos
  have hCard : Nat.card C = 1 ∨ Nat.card C = 3 := by omega
  rcases hCard with h | h <;> simp [h]

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
