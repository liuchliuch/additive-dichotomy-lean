import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalWeights
import CFSG.SignalizerFunctorTheorem.NonLocal.OrthRat

/-! The actual lifted Heisenberg radicals commute on the fixed space
of their long-root center. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.SignalizerFunctorTheorem.NonLocal.Orth
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeCoprimeCentralRootLift NativeFiniteFourthMomentOddOrthogonalWeights
open NativeFiniteFourthMomentEvenOrthogonalWeights
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {p : ℕ} {K V E M : Type} [Field K] [Finite K] [CharP K p]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group E] [AddCommGroup M] [Module ℂ M]
variable {Q : QuadraticForm K V}

theorem commute_p_lift_of_commute_image
    (π : E →* Gom Q) (hC : π.ker ≤ Subgroup.center E)
    (hpC : Nat.Coprime p (Nat.card π.ker)) {a b : E}
    (ha : a^p=1) (hπ : Commute (π a) (π b)) : Commute a b := by
  have he : b*a*b⁻¹=a := by
    apply unique_pow_lift hC hpC ?_ ?_ ha
    · rw [map_mul,map_mul,map_inv,hπ.symm.eq,mul_inv_cancel_right]
    · calc
        (b*a*b⁻¹)^p=b*a^p*b⁻¹ := conj_pow
        _ = 1 := by rw [ha,mul_one,mul_inv_cancel]
  exact ((mul_inv_eq_iff_eq_mul).mp he).symm

/-- The common orthogonal tail of the two hyperbolic directions. -/
abbrev tail (P L : HypPair Q) : Submodule K V := P.perp ⊓ L.perp

def pointParameter (P : HypPair Q) (W : Submodule K V) (hW : W ≤ P.perp) :
    Multiplicative W →* Multiplicative P.perp where
  toFun w := Multiplicative.ofAdd (Submodule.inclusion hW w.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (map_zero (Submodule.inclusion hW))
  map_mul' w z := congrArg Multiplicative.ofAdd (map_add (Submodule.inclusion hW) w.toAdd z.toAdd)

variable (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
variable (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))

/-- The common tail agrees with the consecutive two hyperbolic
restrictions, hence has the expected rank and nondegenerate polar form. -/
theorem tail_nonDegenerate_and_finrank
    (hQ : (polarBilin Q).Nondegenerate) (P L : HypPair Q) (hPL : P.Orth L) :
    (polarBilin (Q.restrict (tail P L))).Nondegenerate ∧
      finrank K (tail P L)+4=finrank K V := by
  let L' : HypPair (Q.restrict P.perp) :=
    L.restrict (HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩)
      (HypPair.mem_perp.mpr ⟨hPL.ef,hPL.ff⟩)
  let e : tail P L ≃ₗ[K] L'.perp :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,HypPair.mem_perp.mpr
        (HypPair.mem_perp.mp x.property.2)⟩
      invFun := fun x => ⟨x.val.val,x.val.property,HypPair.mem_perp.mpr
        (HypPair.mem_perp.mp x.property)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl)
      map_add' := fun x y => Subtype.ext (Subtype.ext rfl)
      map_smul' := fun c x => Subtype.ext (Subtype.ext rfl) }
  have hP : (polarBilin (Q.restrict P.perp)).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hL : (polarBilin ((Q.restrict P.perp).restrict L'.perp)).Nondegenerate :=
    nondegenerate_polarBilin_restrict (L'.polarNondegOn_perp hP)
  have hB (x y : tail P L) :
      polar (Q.restrict (tail P L)) x y = polar ((Q.restrict P.perp).restrict L'.perp) (e x) (e y) := by
    rw [polar_restrict,polar_restrict,polar_restrict]
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    apply e.injective
    rw [map_zero]
    apply hL.1
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact (hB x z).symm.trans (hx z)
  · intro y hy
    apply e.injective
    rw [map_zero]
    apply hL.2
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    exact (hB z y).symm.trans (hy z)
  · rw [e.finrank_eq]
    have h₁ := P.finrank_perp_add_two_of_polar
    have h₂ := L'.finrank_perp_add_two_of_polar
    omega

/-- Inclusion of one actual point radical on the common tail. -/
def tailPoint (P : HypPair Q) (W : Submodule K V) (hW : W ≤ P.perp) :
    Multiplicative W →* E :=
  (orthogonalPointLift P π hπ hC hp hpC).comp (pointParameter P W hW)

/-- The actual order-(p) center of the common-tail Heisenberg group. -/
def longCenter (P L : HypPair Q) (hPL : P.Orth L) : Multiplicative K →* E :=
  (orthogonalPointLift P π hπ hC hp hpC).comp
    (scalarParameterLine (⟨L.e,HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩⟩ : P.perp))

theorem tailPoint_spec (P : HypPair Q) (W : Submodule K V) (hW : W ≤ P.perp) (x : W) :
    ((π (tailPoint π hπ hC hp hpC P W hW (Multiplicative.ofAdd x))).val =
      eichler Q P.e x.val) ∧ tailPoint π hπ hC hp hpC P W hW (Multiplicative.ofAdd x)^p=1 := by
  have h := orthogonalPointLift_spec P π hπ hC hp hpC (Submodule.inclusion hW x)
  exact ⟨congrArg Subtype.val h.1,h.2⟩

theorem longCenter_spec (P L : HypPair Q) (hPL : P.Orth L) (a : K) :
    ((π (longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a))).val =
      eichler Q P.e (a • L.e)) ∧ longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a)^p=1 := by
  have h := orthogonalPointLift_spec P π hπ hC hp hpC
    (a • (⟨L.e,HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩⟩ : P.perp))
  exact ⟨congrArg Subtype.val h.1,h.2⟩

private theorem commute_longCenter_of_fixes
    (P L : HypPair Q) (hPL : P.Orth L) (a : K) (g : E)
    (hP : (π g).val P.e=P.e) (hL : (π g).val L.e=L.e) :
    Commute (longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a)) g := by
  let z := longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a)
  have hz := longCenter_spec π hπ hC hp hpC P L hPL a
  apply commute_p_lift_of_commute_image π hC hpC hz.2
  have ho : (π g).val ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
    elementaryGroup_le_orthogonalGroup Q (π g).property
  have he : (π g).val*(π z).val*(π g).val⁻¹=(π z).val := by
    rw [hz.1,eichler_conj ho,hP,map_smul,hL]
  exact ((mul_inv_eq_iff_eq_mul.mp (Subtype.ext he : π g*π z*(π g)⁻¹=π z))).symm

theorem tail_fixes_two_point_lines
    (P L : HypPair Q) (hPL : P.Orth L) (x : tail P L) :
    (∀ y ∈ ({P.e,L.e} : Set V), eichler Q P.e x.val y=y) ∧
      (∀ y ∈ ({P.e,L.e} : Set V), eichler Q L.e x.val y=y) := by
  have h₁ := (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).1).1
  have h₂ := (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).2).1
  constructor
  · intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact eichler_apply_self _ _
    · exact eichler_apply_of_polar_eq_zero ((polar_comm Q _ _).trans hPL.ee) h₂
  · intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact eichler_apply_of_polar_eq_zero hPL.ee h₁
    · exact eichler_apply_self _ _

theorem longCenter_commutes_tailPoints
    (P L : HypPair Q) (hPL : P.Orth L) (a : K) (x : tail P L) :
    Commute (longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a))
      (tailPoint π hπ hC hp hpC P (tail P L) inf_le_left (Multiplicative.ofAdd x)) ∧
    Commute (longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd a))
      (tailPoint π hπ hC hp hpC L (tail P L) inf_le_right (Multiplicative.ofAdd x)) := by
  have hx := tail_fixes_two_point_lines P L hPL x
  constructor
  · apply commute_longCenter_of_fixes π hπ hC hp hpC P L hPL a
    · rw [(tailPoint_spec π hπ hC hp hpC P _ inf_le_left x).1]
      exact hx.1 _ (by simp)
    · rw [(tailPoint_spec π hπ hC hp hpC P _ inf_le_left x).1]
      exact hx.1 _ (by simp)
  · apply commute_longCenter_of_fixes π hπ hC hp hpC P L hPL a
    · rw [(tailPoint_spec π hπ hC hp hpC L _ inf_le_right x).1]
      exact hx.2 _ (by simp)
    · rw [(tailPoint_spec π hπ hC hp hpC L _ inf_le_right x).1]
      exact hx.2 _ (by simp)

theorem tailPoint_commutator
    (P L : HypPair Q) (hPL : P.Orth L) (x y : tail P L) :
    let a := tailPoint π hπ hC hp hpC P (tail P L) inf_le_left (Multiplicative.ofAdd x)
    let b := tailPoint π hπ hC hp hpC L (tail P L) inf_le_right (Multiplicative.ofAdd y)
    ⁅b⁻¹,a⁆ = longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd (polar Q x.val y.val)) := by
  dsimp only
  let a := tailPoint π hπ hC hp hpC P (tail P L) inf_le_left (Multiplicative.ofAdd x)
  let b := tailPoint π hπ hC hp hpC L (tail P L) inf_le_right (Multiplicative.ofAdd y)
  let z := longCenter π hπ hC hp hpC P L hPL (Multiplicative.ofAdd (polar Q x.val y.val))
  have ha := tailPoint_spec π hπ hC hp hpC P _ inf_le_left x
  have hb := tailPoint_spec π hπ hC hp hpC L _ inf_le_right y
  have hz := longCenter_spec π hπ hC hp hpC P L hPL (polar Q x.val y.val)
  have hImg : π ⁅b⁻¹,a⁆=π z := by
    rw [map_commutatorElement,map_inv]
    apply Subtype.ext
    change ⁅((π b).val)⁻¹,(π a).val⁆=(π z).val
    rw [ha.1,hb.1,hz.1]
    exact commutator_eichler_heis L.Q_e hPL.ee
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).1).1
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp x.property).2).1
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp y.property).1).1
      (HypPair.mem_perp.mp (Submodule.mem_inf.mp y.property).2).1
  have hcb : Commute z b := (longCenter_commutes_tailPoints π hπ hC hp hpC P L hPL
    (polar Q x.val y.val) y).2
  have hk : ⁅b⁻¹,a⁆*z⁻¹ ∈ Subgroup.center E := by
    apply hC
    rw [MonoidHom.mem_ker,map_mul,map_inv,hImg,mul_inv_cancel]
  have hB : Commute b⁻¹ ⁅b⁻¹,a⁆ := by
    have h : Commute b⁻¹ (⁅b⁻¹,a⁆*z⁻¹) := Subgroup.mem_center_iff.mp hk b⁻¹
    have he := Commute.mul_right h hcb.symm.inv_left
    simpa only [inv_mul_cancel_right] using he
  have hPow : ⁅b⁻¹,a⁆^p=1 := by
    rw [hB.commutatorElement_pow_left,inv_pow,hb.2,inv_one,commutatorElement_one_left]
  exact unique_pow_lift hC hpC hImg hPow hz.2

/-- A fixed space for a literal homomorphism, without passing to a
projective centre. -/
def centerFixedSpace {J : Type} [Group J] (β : J →* E) (σ : Representation ℂ E M) :
    Submodule ℂ M where
  carrier := {x | ∀ z, σ (β z) x=x}
  zero_mem' := fun z => map_zero _
  add_mem' hx hy z := by rw [map_add,hx z,hy z]
  smul_mem' c x hx z := by rw [map_smul,hx z]

theorem centerFixedSpace_stable {J : Type} [Group J] (β : J →* E)
    (σ : Representation ℂ E M) {g : E} (hg : ∀ z, Commute (β z) g)
    (x : centerFixedSpace β σ) : σ g x.val ∈ centerFixedSpace β σ := by
  intro z
  have h := DFunLike.congr_fun ((hg z).map σ).eq x.val
  change σ (β z) (σ g x.val)=σ g (σ (β z) x.val) at h
  rw [x.property z] at h
  exact h

def centerFixedOperator {J : Type} [Group J] (β : J →* E)
    (σ : Representation ℂ E M) (g : E) (hg : ∀ z, Commute (β z) g) :
    Module.End ℂ (centerFixedSpace β σ) :=
  ((σ g).comp (centerFixedSpace β σ).subtype).codRestrict _ (centerFixedSpace_stable β σ hg)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis
