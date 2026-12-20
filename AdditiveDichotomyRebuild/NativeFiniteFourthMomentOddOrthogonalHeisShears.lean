import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeisFixed

/-! Actual simple shears of the singular two-plane act on the
commuting tail radicals modulo their literal long-root center. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeCoprimeCentralRootLift NativeFiniteFourthMomentOddOrthogonalWeights
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {K V E : Type} [Field K] [Finite K] [CharP K 3]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group E]
variable {Q : QuadraticForm K V}

private theorem cubic_product_of_central_interchange {T : Type*} [Group T]
    (a b z : T) (hba : b*a=z*a*b) (hza : Commute z a) (hzb : Commute z b)
    (ha : a^3=1) (hb : b^3=1) (hz : z^3=1) : (a*b)^3=1 := by
  have h₂ : (a*b)^2=z*a^2*b^2 := calc
    _ = a*(b*a)*b := by simp only [pow_two,mul_assoc]
    _ = (a*z)*a*b^2 := by rw [hba]; simp only [pow_two,mul_assoc]
    _ = _ := by rw [hza.symm.eq]; simp only [pow_two,mul_assoc]
  have hba₂ : b^2*a=z^2*a*b^2 := calc
    _ = b*(b*a) := by simp only [pow_two,mul_assoc]
    _ = (b*z)*(a*b) := by rw [hba]; group
    _ = z*(b*a)*b := by rw [hzb.symm.eq]; group
    _ = _ := by rw [hba]; simp only [pow_two,mul_assoc]
  calc
    _ = z*a^2*(b^2*a)*b := by rw [pow_succ,h₂]; group
    _ = z*(a^2*z^2)*a*b^3 := by rw [hba₂]; group
    _ = z^3*a^3*b^3 := by rw [((hza.pow_left 2).pow_right 2).symm.eq]; group
    _ = 1 := by rw [ha,hb,hz,mul_one,mul_one]

theorem cubic_product_of_tail_commutator {T : Type*} [Group T]
    (a b z : T) (hc : ⁅b⁻¹,a⁆=z) (hza : Commute z a) (hzb : Commute z b)
    (ha : a^3=1) (hb : b^3=1) (hz : z^3=1) : (a*b)^3=1 := by
  have he : a*b=z*(b*a) := calc
    _ = b*⁅b⁻¹,a⁆*a := by simp only [commutatorElement_def]; group
    _ = _ := by rw [hc,hzb.symm.eq]; group
  have hba : b*a=z⁻¹*a*b := calc
    _ = z⁻¹*(z*(b*a)) := by group
    _ = _ := by rw [←he]; group
  exact cubic_product_of_central_interchange a b z⁻¹ hba hza.inv_left hzb.inv_left ha hb
    (by rw [inv_pow,hz,inv_one])

private theorem eichler_swap_singular (u v : V) (hu : Q u=0) (hv : Q v=0)
    (h : polar Q u v=0) (c : K) :
    eichler Q v (c • u)=eichler Q u ((-c) • v) := by
  have h' := (polar_comm Q v u).trans h
  apply LinearEquiv.ext
  intro x
  rw [eichler_apply hv (by rw [polar_smul_right_eq,h',mul_zero]),
    eichler_apply hu (by rw [polar_smul_right_eq,h,mul_zero])]
  simp only [polar_smul_right_eq,QuadraticMap.map_smul,hu,hv,smul_zero,zero_mul,add_zero]
  module

/-- The mixed first argument has the expected product of pure tail
roots, with its exact quadratic central correction. -/
theorem eichler_add_direction (u v w : V) (hu : Q u=0) (hv : Q v=0)
    (huv : polar Q u v=0) (huw : polar Q u w=0) (hvw : polar Q v w=0) (c : K) :
    eichler Q (u+c • v) w =
      eichler Q u ((-c*Q w) • v)*(eichler Q u w*eichler Q v (c • w)) := by
  have hvu := (polar_comm Q v u).trans huv
  have hwu := (polar_comm Q w u).trans huw
  have hwv := (polar_comm Q w v).trans hvw
  have huu := polar_self_eq_zero hu
  have hvv := polar_self_eq_zero hv
  have hww : polar Q w w=2*Q w := polar_self_eq_two_mul Q w
  have hmix : Q (u+c • v)=0 := by
    rw [QuadraticMap.map_add Q u (c • v),QuadraticMap.map_smul,hu,hv,smul_zero,
      polar_smul_right_eq,huv,mul_zero,add_zero,add_zero]
  have hmixW : polar Q (u+c • v) w=0 := by
    rw [polar_add_left,polar_smul_left_eq,huw,hvw,mul_zero,zero_add]
  have hvcw : polar Q v (c • w)=0 := by rw [polar_smul_right_eq,hvw,mul_zero]
  have huvc : polar Q u ((-c*Q w) • v)=0 := by rw [polar_smul_right_eq,huv,mul_zero]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.mul_apply,eichler_apply hmix hmixW,eichler_apply hu huvc,
    eichler_apply hu huw,eichler_apply hv hvcw,polar_add_right,polar_add_left,polar_sub_left,
    polar_smul_left_eq,polar_smul_right_eq,QuadraticMap.map_smul,smul_eq_mul,
    huv,hvu,huw,hwu,hvw,hwv,huu,hvv,hww,hv,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  module

private theorem eichler_mixed_center (u v : V) (hu : Q u=0) (hv : Q v=0)
    (huv : polar Q u v=0) (c s : K) :
    eichler Q (u+c • v) (s • v)=eichler Q u (s • v) := by
  have hvv := polar_self_eq_zero hv
  have hmix : Q (u+c • v)=0 := by
    rw [QuadraticMap.map_add Q u (c • v),QuadraticMap.map_smul,hu,hv,smul_zero,
      polar_smul_right_eq,huv,mul_zero,add_zero,add_zero]
  have hmixW : polar Q (u+c • v) (s • v)=0 := by
    rw [polar_smul_right_eq,polar_add_left,polar_smul_left_eq,huv,hvv,mul_zero,add_zero,mul_zero]
  apply LinearEquiv.ext
  intro x
  rw [eichler_apply hmix hmixW,eichler_apply hu (by rw [polar_smul_right_eq,huv,mul_zero])]
  simp only [polar_smul_right_eq,polar_add_right,QuadraticMap.map_smul,hv,smul_zero,zero_mul,add_zero]
  module

variable (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
variable (hpC : Nat.Coprime 3 (Nat.card π.ker))
variable (P L : HypPair Q) (hPL : P.Orth L)

local notation "β" => longCenter π hπ hC Nat.prime_three hpC P L hPL
local notation "A" => tailPoint π hπ hC Nat.prime_three hpC P (tail P L) inf_le_left
local notation "B" => tailPoint π hπ hC Nat.prime_three hpC L (tail P L) inf_le_right

include hPL in
private theorem product_tail_cube (x y : tail P L) :
    (A (Multiplicative.ofAdd x)*B (Multiplicative.ofAdd y))^3=1 := by
  let z := polar Q x.val y.val
  have hpair := longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL
  exact cubic_product_of_tail_commutator _ _ _
    (tailPoint_commutator π hπ hC Nat.prime_three hpC P L hPL x y)
    (hpair z x).1 (hpair z y).2
    (tailPoint_spec π hπ hC Nat.prime_three hpC P _ inf_le_left x).2
    (tailPoint_spec π hπ hC Nat.prime_three hpC L _ inf_le_right y).2
    (longCenter_spec π hπ hC Nat.prime_three hpC P L hPL z).2

/-- A lift of a simple shear which adds the second point direction to
the first. It fixes the long centre and the second tail point group. -/
theorem exists_lift_first_direction_shear (c : K) :
    ∃ t : E,
      (∀ s : K, t*β (Multiplicative.ofAdd s)*t⁻¹=β (Multiplicative.ofAdd s)) ∧
      (∀ x : tail P L, t*B (Multiplicative.ofAdd x)*t⁻¹=B (Multiplicative.ofAdd x)) ∧
      ∀ x : tail P L,
        t*A (Multiplicative.ofAdd x)*t⁻¹ =
          β (Multiplicative.ofAdd (-c*Q x.val))*
            (A (Multiplicative.ofAdd x)*B (Multiplicative.ofAdd (c • x))) := by
  let g := eichler Q L.e ((-c) • P.f)
  have hG : g ∈ elementaryGroup Q := eichler_mem_elementaryGroup Q _ _
  obtain ⟨t,ht⟩ := hπ ⟨g,hG⟩
  have hgP : g P.e=P.e+c • L.e := by
    have h := (polar_comm Q L.e P.f).trans hPL.fe
    change eichler Q L.e ((-c) • P.f) P.e = _
    rw [eichler_apply L.Q_e (by rw [polar_smul_right_eq,h,mul_zero]),
      hPL.ee,polar_smul_right_eq,P.polar_ef]
    simp
  have hgL : g L.e=L.e := eichler_apply_self _ _
  have hgW (x : tail P L) : g x.val=x.val := by
    have hxP := (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).1).2
    have hxL := (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).2).1
    exact eichler_apply_of_polar_eq_zero ((polar_comm Q _ _).trans hxL)
      (by rw [polar_smul_right_eq,polar_comm Q x.val P.f,hxP,mul_zero])
  have hConj (a : E) (ha : a^3=1) : (t*a*t⁻¹)^3=1 := by
    calc
      _ = t*a^3*t⁻¹ := conj_pow
      _ = 1 := by rw [ha,mul_one,mul_inv_cancel]
  have ho := elementaryGroup_le_orthogonalGroup Q hG
  refine ⟨t,?_,?_,?_⟩
  · intro s
    have hs := longCenter_spec π hπ hC Nat.prime_three hpC P L hPL s
    apply unique_pow_lift hC hpC ?_ (hConj _ hs.2) hs.2
    rw [map_mul π,map_mul π,map_inv π,ht]
    apply Subtype.ext
    change g*(π (β (Multiplicative.ofAdd s))).val*g⁻¹=(π (β (Multiplicative.ofAdd s))).val
    rw [hs.1,eichler_conj ho,hgP,map_smul,hgL,eichler_mixed_center _ _ P.Q_e L.Q_e hPL.ee]
  · intro x
    have hx := tailPoint_spec π hπ hC Nat.prime_three hpC L _ inf_le_right x
    apply unique_pow_lift hC hpC ?_ (hConj _ hx.2) hx.2
    rw [map_mul π,map_mul π,map_inv π,ht]
    apply Subtype.ext
    change g*(π (B (Multiplicative.ofAdd x))).val*g⁻¹=(π (B (Multiplicative.ofAdd x))).val
    rw [hx.1,eichler_conj ho,hgL,hgW]
  · intro x
    let s := -c*Q x.val
    have hz := longCenter_spec π hπ hC Nat.prime_three hpC P L hPL s
    have ha := tailPoint_spec π hπ hC Nat.prime_three hpC P _ inf_le_left x
    have hb := tailPoint_spec π hπ hC Nat.prime_three hpC L _ inf_le_right (c • x)
    have hpair := longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL
    have hPow : (β (Multiplicative.ofAdd s) *
        (A (Multiplicative.ofAdd x)*B (Multiplicative.ofAdd (c • x))))^3=1 := by
      rw [((hpair s x).1.mul_right (hpair s (c • x)).2).mul_pow,
        hz.2,product_tail_cube π hπ hC hpC P L hPL,mul_one]
    apply unique_pow_lift hC hpC ?_ (hConj _ ha.2) hPow
    rw [map_mul π,map_mul π,map_inv π,ht,map_mul π,map_mul π]
    apply Subtype.ext
    change g*(π (A (Multiplicative.ofAdd x))).val*g⁻¹=
      (π (β (Multiplicative.ofAdd s))).val*
        ((π (A (Multiplicative.ofAdd x))).val*(π (B (Multiplicative.ofAdd (c • x)))).val)
    rw [ha.1,hb.1,hz.1,eichler_conj ho,hgP,hgW]
    exact eichler_add_direction _ _ _ P.Q_e L.Q_e hPL.ee
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).1).1
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).2).1 c


private theorem longCenter_reverse (s : K) :
    longCenter π hπ hC Nat.prime_three hpC L P hPL.symm (Multiplicative.ofAdd s) =
      β (Multiplicative.ofAdd (-s)) := by
  have hL := longCenter_spec π hπ hC Nat.prime_three hpC L P hPL.symm s
  have hP := longCenter_spec π hπ hC Nat.prime_three hpC P L hPL (-s)
  apply unique_pow_lift hC hpC ?_ hL.2 hP.2
  apply Subtype.ext
  rw [hL.1,hP.1]
  exact eichler_swap_singular _ _ P.Q_e L.Q_e hPL.ee s

/-- A lift of the opposite shear, with the same actual long center. -/
theorem exists_lift_second_direction_shear (c : K) :
    ∃ t : E,
      (∀ s : K, t*β (Multiplicative.ofAdd s)*t⁻¹=β (Multiplicative.ofAdd s)) ∧
      (∀ x : tail P L, t*A (Multiplicative.ofAdd x)*t⁻¹=A (Multiplicative.ofAdd x)) ∧
      ∀ x : tail P L,
        t*B (Multiplicative.ofAdd x)*t⁻¹ =
          β (Multiplicative.ofAdd (c*Q x.val))*
            (B (Multiplicative.ofAdd x)*A (Multiplicative.ofAdd (c • x))) := by
  let xrev (x : tail P L) : tail L P := ⟨x.val,x.property.2,x.property.1⟩
  obtain ⟨t,hz,hA,hB⟩ := exists_lift_first_direction_shear π hπ hC hpC L P hPL.symm c
  refine ⟨t,fun s => ?_,fun x => hA (xrev x),fun x => ?_⟩
  · simpa only [longCenter_reverse π hπ hC hpC P L hPL,neg_neg] using hz (-s)
  · have hx := hB (xrev x)
    rw [longCenter_reverse π hπ hC hpC P L hPL] at hx
    change t*B (Multiplicative.ofAdd x)*t⁻¹ =
      β (Multiplicative.ofAdd (-(-c*Q x.val)))*
        (B (Multiplicative.ofAdd x)*A (Multiplicative.ofAdd (c • x))) at hx
    simpa only [neg_mul,neg_neg] using hx

/-- Tail orthogonal transformations lift to simultaneous conjugations
of the two literal point groups, fixing the long center. -/
theorem exists_lift_diagonal_tail
    (g : Gom (Q.restrict (tail P L))) :
    ∃ t : E,
      (∀ s : K, t*β (Multiplicative.ofAdd s)*t⁻¹=β (Multiplicative.ofAdd s)) ∧
      (∀ x : tail P L, t*A (Multiplicative.ofAdd x)*t⁻¹=A (Multiplicative.ofAdd (g.val x))) ∧
      ∀ x : tail P L, t*B (Multiplicative.ofAdd x)*t⁻¹=B (Multiplicative.ofAdd (g.val x)) := by
  obtain ⟨G,hG,hTail,hFix⟩ := exists_extend_of_mem_elementaryGroup_restrict g.property
  have hGP : G P.e=P.e := hFix _ fun x hx =>
    (HypPair.mem_perp.mp (Submodule.mem_inf.mp hx).1).1
  have hGL : G L.e=L.e := hFix _ fun x hx =>
    (HypPair.mem_perp.mp (Submodule.mem_inf.mp hx).2).1
  obtain ⟨t,ht⟩ := hπ ⟨G,hG⟩
  have ho := elementaryGroup_le_orthogonalGroup Q hG
  have hConj (a : E) (ha : a^3=1) : (t*a*t⁻¹)^3=1 := by
    calc
      _ = t*a^3*t⁻¹ := conj_pow
      _ = 1 := by rw [ha,mul_one,mul_inv_cancel]
  refine ⟨t,?_,?_,?_⟩
  · intro s
    have hs := longCenter_spec π hπ hC Nat.prime_three hpC P L hPL s
    apply unique_pow_lift hC hpC ?_ (hConj _ hs.2) hs.2
    rw [map_mul π,map_mul π,map_inv π,ht]
    apply Subtype.ext
    change G*(π (β (Multiplicative.ofAdd s))).val*G⁻¹=(π (β (Multiplicative.ofAdd s))).val
    rw [hs.1,eichler_conj ho,hGP,map_smul,hGL]
  · intro x
    have h1 := tailPoint_spec π hπ hC Nat.prime_three hpC P _ inf_le_left x
    have h2 := tailPoint_spec π hπ hC Nat.prime_three hpC P _ inf_le_left (g.val x)
    apply unique_pow_lift hC hpC ?_ (hConj _ h1.2) h2.2
    rw [map_mul π,map_mul π,map_inv π,ht]
    apply Subtype.ext
    change G*(π (A (Multiplicative.ofAdd x))).val*G⁻¹=
      (π (A (Multiplicative.ofAdd (g.val x)))).val
    rw [h1.1,h2.1,eichler_conj ho,hGP,hTail]
  · intro x
    have h1 := tailPoint_spec π hπ hC Nat.prime_three hpC L _ inf_le_right x
    have h2 := tailPoint_spec π hπ hC Nat.prime_three hpC L _ inf_le_right (g.val x)
    apply unique_pow_lift hC hpC ?_ (hConj _ h1.2) h2.2
    rw [map_mul π,map_mul π,map_inv π,ht]
    apply Subtype.ext
    change G*(π (B (Multiplicative.ofAdd x))).val*G⁻¹=
      (π (B (Multiplicative.ofAdd (g.val x)))).val
    rw [h1.1,h2.1,eichler_conj ho,hGL,hTail]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis
