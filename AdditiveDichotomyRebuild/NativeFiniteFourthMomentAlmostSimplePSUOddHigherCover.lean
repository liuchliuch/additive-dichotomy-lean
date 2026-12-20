import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.LieType.Steinberg.CentralExt.SUOddClosed
import CFSG.LieType.Steinberg.CentralExt.SUThreeField
import CFSG.LieType.Steinberg.CentralExt.PSUMultiplier
import Mathlib.Algebra.Group.Shrink

/-! The perfect layer over the odd higher unitary socle is a quotient of the standard SU. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple CFSG.Blueprint CFSG.Open CFSG.Open.StatedAPI
open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.CoprimeSplit
open scoped commutatorElement
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

private theorem surj_of_perfect_central_lift {S E Q : Type*} [Group S] [Group E] [Group Q]
    [Group.IsPerfect E] (π : E →* Q) (hπ : π.ker ≤ Subgroup.center E)
    (a : S →* E) (ha : Function.Surjective (π.comp a)) : Function.Surjective a := by
  have hdecomp (x : E) : ∃ s, x * (a s)⁻¹ ∈ Subgroup.center E := by
    obtain ⟨s,hs⟩ := ha (π x)
    refine ⟨s,hπ ?_⟩
    change π (a s) = π x at hs
    rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]
  have hcomm : commutator E ≤ a.range := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨s,hs⟩ := hdecomp x
    obtain ⟨t,ht⟩ := hdecomp y
    have he := commutatorElement_mul_mul_of_mem_center hs ht (a s) (a t)
    rw [inv_mul_cancel_right,inv_mul_cancel_right] at he
    rw [he,← map_commutatorElement]
    exact ⟨_,rfl⟩
  intro x
  exact hcomm (by rw [Group.IsPerfect.commutator_eq_top]; exact Subgroup.mem_top x)

section Cover

variable {F : Type} [Field F] [Finite F] {p f n : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F = (p^f)^2)

/-- The actual antidiagonal special unitary model projects onto the stated PSU. -/
def standardProjective :
    SU (unitaryInvolution F p f) n →* StatedProj (StatedSU n (p^f) F) :=
  (QuotientGroup.mk' ((StatedScalars (Fin n) F).subgroupOf (StatedSU n (p^f) F))).comp
    (equivStatedSU hF n).toMonoidHom

theorem standardProjective_surjective :
    Function.Surjective (standardProjective (n := n) hF) :=
  (QuotientGroup.mk'_surjective _).comp (equivStatedSU hF n).surjective

include hF in
theorem prime_coprime_card_units (hf : 1 ≤ f) :
    Nat.Coprime p (Nat.card Fˣ) := by
  have hp := (Fact.out : p.Prime)
  rw [hp.coprime_iff_not_dvd,Nat.card_units]
  intro hd
  have hpp : p ∣ Nat.card F := by rw [hF,← pow_mul]; exact dvd_pow_self _ (by omega)
  have he := Nat.dvd_sub hpp hd
  rw [Nat.sub_sub_self Nat.card_pos] at he
  exact hp.ne_one (Nat.dvd_one.mp he)

theorem pow_card_units_eq_one_of_projective (x : SU (unitaryInvolution F p f) n)
    (hx : standardProjective hF x = 1) :
    x ^ Nat.card Fˣ = 1 := by
  let S := equivStatedSU hF n
  let Z := (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p^f) F)
  have hS : S x ∈ Z := (QuotientGroup.eq_one_iff (N := Z) (S x)).mp hx
  obtain ⟨c,hc⟩ : ∃ c : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = (S x).val := hS
  apply S.injective
  rw [map_pow,map_one]
  apply Subtype.ext
  change (S x).val ^ Nat.card Fˣ = 1
  rw [← hc,← map_pow,pow_card_eq_one',map_one]

/-- The Axiom central-section theorems give a lift into the original perfect layer. -/
theorem exists_actual_unitary_cover_of_field_ge_three {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU n (p^f) F))
    (hf : 1 ≤ f) (hq3 : 3 ≤ p^f) (hn : 4 ≤ n) (hexc : (n,p^f) ≠ (4,3)) :
    ∃ b : SU (unitaryInvolution F p f) n →* socleLift A, Function.Surjective b ∧
      e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF := by
  let T := StatedSU n (p^f) F
  let Z := (StatedScalars (Fin n) F).subgroupOf T
  let E := socleLift A
  let π := socleLiftProjection A
  let q : T →* StatedProj T := QuotientGroup.mk' Z
  let φ := e.toMonoidHom.comp π
  have hφ : Function.Surjective φ := e.surjective.comp (socleLiftProjection_surjective A)
  have hφker : φ.ker = π.ker := by
    ext x
    exact e.map_eq_one_iff
  have hφc : φ.ker ≤ Subgroup.center E := by
    rw [hφker]
    exact socleLiftProjection_ker_central A
  let L := pullback q φ
  let η := pullbackFst q φ
  have hη := pullbackFst_surjective (β := q) hφ
  have hηc := ker_pullbackFst_le_center (β := q) hφc
  letI : Fintype L := Fintype.ofFinite L
  letI : Small.{0} L := small_map (Fintype.equivFin L)
  let κ : Shrink.{0} L ≃* L := Shrink.mulEquiv
  letI : Finite (Shrink.{0} L) := Finite.of_injective κ κ.injective
  let η₀ : Shrink.{0} L →* T := η.comp κ.toMonoidHom
  have hη₀ : Function.Surjective η₀ := hη.comp κ.surjective
  have hη₀c : η₀.ker ≤ Subgroup.center (Shrink.{0} L) := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply κ.injective
    simp only [map_mul]
    exact Subgroup.mem_center_iff.mp (hηc (show κ x ∈ η.ker from hx)) (κ y)
  have hprime := (Fact.out : p.Prime)
  obtain ⟨a₀,ha₀⟩ : ∃ a₀ : T →* Shrink.{0} L, ∀ g, η₀ (a₀ g) = g := by
    by_cases he : Even n
    · by_cases h3 : p^f = 3
      · have hp : p = 3 := by
          have hpp : p ∣ 3 := by
            rw [← h3]
            exact dvd_pow_self p (by omega)
          exact ((Nat.dvd_prime Nat.prime_three).mp hpp).resolve_left hprime.ne_one
        subst p
        have hf1 : f = 1 := by
          by_contra h
          have hle : 3^2 ≤ 3^f := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        subst f
        have hn6 : 6 ≤ n := by
          obtain ⟨k,hk⟩ := he
          have hn4 : n ≠ 4 := fun h => hexc (by simp [h])
          omega
        exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_three_exists_section_of_central
          hF he hn6 hη₀ hη₀c
      · exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_exists_section_of_central
          hF he hn (by omega) hη₀ hη₀c
    · exact CFSG.LieType.Steinberg.CentralExt.SUOdd.statedSU_odd_exists_section_of_central
        hF hf (by omega) he (fun h => by have := congrArg Prod.fst h; omega) hη₀ hη₀c
  let a : T →* L := κ.toMonoidHom.comp a₀
  have ha (g : T) : η (a g) = g := ha₀ g
  let b₀ : T →* E := (MonoidHom.snd T E).comp (L.subtype.comp a)
  have hb₀ (s : T) : φ (b₀ s) = q s := by
    have he := (mem_pullback.mp (a s).property).symm
    change φ (b₀ s) = q ((a s : L).val.1) at he
    rwa [show (a s : L).val.1 = s from ha s] at he
  have : Group.IsPerfect E := socleLift_perfect A
  have hsurj := surj_of_perfect_central_lift φ hφc
    b₀ (fun y => by
      obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective Z y
      exact ⟨s,hb₀ s⟩)
  let b := b₀.comp (equivStatedSU hF n).toMonoidHom
  exact ⟨b,hsurj.comp (equivStatedSU hF n).surjective,
    MonoidHom.ext (fun s => hb₀ (equivStatedSU hF n s))⟩

/-- The odd-characteristic specialization of the standard covering map. -/
theorem exists_actual_unitary_cover {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU n (p^f) F))
    (hf : 1 ≤ f) (hp2 : p ≠ 2) (hn : 4 ≤ n) (hexc : (n,p^f) ≠ (4,3)) :
    ∃ b : SU (unitaryInvolution F p f) n →* socleLift A, Function.Surjective b ∧
      e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF := by
  have hp := (Fact.out : p.Prime)
  have hap : 3 ≤ p := by have := hp.two_le; omega
  have hq : 3 ≤ p^f := hap.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  exact exists_actual_unitary_cover_of_field_ge_three hF A e hf hq hn hexc

/-- The actual perfect layer has defining-coprime scalar kernel wherever
the standard covering group is centrally closed. -/
theorem actual_unitary_cover_kernel_coprime {G : Type*} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU n (p^f) F))
    (hf : 1 ≤ f) (b : SU (unitaryInvolution F p f) n →* socleLift A)
    (hsurj : Function.Surjective b)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  let H := (socleLiftProjection A).ker
  have hp := (Fact.out : p.Prime)
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdiv
  obtain ⟨x,hx⟩ := hsurj z.val
  have hπ : standardProjective hF x = 1 := by
    rw [← hb]
    change e (socleLiftProjection A (b x)) = 1
    rw [hx,show socleLiftProjection A z.val = 1 from z.property,map_one]
  have hxp := pow_card_units_eq_one_of_projective hF x hπ
  have hzp : z ^ Nat.card Fˣ = 1 := by
    apply Subtype.ext
    change (z.val : socleLift A) ^ Nat.card Fˣ = 1
    rw [← hx,← map_pow,hxp,map_one]
  have hpd := orderOf_dvd_of_pow_eq_one hzp
  rw [hz] at hpd
  exact (hp.coprime_iff_not_dvd.mp (prime_coprime_card_units hF hf)) hpd

end Cover
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
