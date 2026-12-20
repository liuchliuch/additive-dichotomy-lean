import AdditiveDichotomyRebuild.NativeTetrahedralOddBlockSupport
import AdditiveDichotomyRebuild.NativeWeilFusionCentralSupports

/-! Intrinsic modular supports of the physical tetrahedral block
cores, in coordinates chosen by the ambient permutation action. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open Representation NativeWeilFusionCentralSupports
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F I : Type} [Field F] [CharP F 2] [Fintype I] [DecidableEq I]
variable {G : Type} [Group G]

def blockDisplacementSpace (ρ : Representation F G (I → F)) : Submodule F (I → F) :=
  Submodule.span F {y | ∃ (g : G) (x : I → F), ρ g x - x = y}

/-- An actual normalizer of the block group preserves the span of its
displacements. This characterization makes the block support intrinsic. -/
theorem blockDisplacementSpace_stable_of_normalizes
    (ρ : Representation F G (I → F)) (C : (I → F) ≃ₗ[F] (I → F))
    (hC : ∀ g, ∃ g', ∀ x, C (ρ g x) = ρ g' (C x))
    {x : I → F} (hx : x ∈ blockDisplacementSpace ρ) :
    C x ∈ blockDisplacementSpace ρ := by
  have hP : blockDisplacementSpace ρ ≤ (blockDisplacementSpace ρ).comap C.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨g,v,rfl⟩
    obtain ⟨g',hg'⟩ := hC g
    change C (ρ g v - v) ∈ blockDisplacementSpace ρ
    rw [map_sub,hg']
    exact Submodule.subset_span ⟨g',C v,rfl⟩
  exact hP hx

def wireSwapLinear (a b : I) : (I → F) ≃ₗ[F] (I → F) :=
  LinearEquiv.funCongrLeft F F (Equiv.swap a b)

@[simp] theorem wireSwapLinear_apply (a b : I) (x : I → F) (i : I) :
    wireSwapLinear (F := F) a b x i = x (Equiv.swap a b i) := rfl

/-- The cubic center and the actual permutation anchor identify the
block support. A single nontrivial internal three-cycle in the perfect
block gives the nontrivial action on the support. -/
theorem blockDisplacementSpace_eq_supportedSumZero
    (ρ : Representation F G (I → F)) (z : G) (hz : z ∈ Subgroup.center G) (hz₃ : z^3 = 1)
    (hfix : ∀ g x, ρ z x = x → ρ g x = x)
    (S : Finset I) (hdim : Module.finrank F (cubicMoving (ρ z)) = S.card - 1)
    (hNormal : ∀ a ∈ S, ∀ b ∈ S, ∀ g, ∃ g', ∀ x,
      wireSwapLinear a b (ρ g x) = ρ g' (wireSwapLinear a b x))
    (hCycle : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ g,
      ρ g ≠ 1 ∧ ∀ x, ρ g x = wireSwapLinear a b (wireSwapLinear b c x)) :
    blockDisplacementSpace ρ = supportedSumZero S := by
  let D : Module.End F (I → F) := ρ z
  let U := blockDisplacementSpace ρ
  have hD : D^3 = 1 := by rw [← map_pow,hz₃,map_one]
  have hU : U = cubicMoving D := displacement_span_eq_cubic_moving ρ z hz hz₃ hfix
  change U = supportedSumZero S
  apply eq_supportedSumZero_of_internal_swap_action S U (hU.symm ▸ hdim)
  · intro a ha b hb x hx
    exact blockDisplacementSpace_stable_of_normalizes ρ (wireSwapLinear a b)
      (hNormal a ha b hb) hx
  · obtain ⟨a,ha,b,hb,c,hc,g,hg,hcycle⟩ := hCycle
    by_contra hTrivial
    have ht (i j : I) (hi : i ∈ S) (hj : j ∈ S) (v : I → F) (hv : v ∈ U) :
        wireSwapLinear i j v = v := by
      by_contra h
      exact hTrivial ⟨i,hi,j,hj,v,hv,h⟩
    apply hg
    apply LinearMap.ext
    intro x
    have hX : x ∈ D.eigenspace 1 ⊔ cubicMoving D := by
      rw [cubic_fixed_sup_moving_eq_top D hD]; trivial
    obtain ⟨s,hs,t,htm,rfl⟩ := Submodule.mem_sup.mp hX
    have hs' : D s = s := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hs
    have htu : t ∈ U := hU.symm ▸ htm
    rw [map_add,hfix g s hs',hcycle t,ht b c hb hc t htu,ht a b ha hb t htu,Module.End.one_apply]

/-- The same intrinsic argument identifies all block supports
simultaneously once the ambient permutation anchor is chosen. -/
theorem cubicMoving_eq_tetrahedral_block
    (ρ : Representation F G (I → F)) (z : G) (hz : z ∈ Subgroup.center G) (hz₃ : z^3 = 1)
    (hfix : ∀ g x, ρ z x = x → ρ g x = x)
    (S : Finset I) (hdim : Module.finrank F (cubicMoving (ρ z)) = S.card - 1)
    (hNormal : ∀ a ∈ S, ∀ b ∈ S, ∀ g, ∃ g', ∀ x,
      wireSwapLinear a b (ρ g x) = ρ g' (wireSwapLinear a b x))
    (hCycle : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ g,
      ρ g ≠ 1 ∧ ∀ x, ρ g x = wireSwapLinear a b (wireSwapLinear b c x)) :
    cubicMoving (ρ z) = supportedSumZero S :=
  (displacement_span_eq_cubic_moving ρ z hz hz₃ hfix).symm.trans
    (blockDisplacementSpace_eq_supportedSumZero ρ z hz hz₃ hfix S hdim hNormal hCycle)

/-- The standard coordinate Hermitian form, used as an additive
pairing in each variable for the actual block and its fixed space. -/
def wireHermitian (bar : F ≃+* F) : (I → F) →+ ((I → F) →+ F) where
  toFun x :=
    { toFun y := ∑ i, bar (x i) * y i
      map_zero' := by simp
      map_add' y z := by
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    change (∑ i, bar ((x+y) i) * z i) =
      (∑ i, bar (x i) * z i) + ∑ i, bar (y i) * z i
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,AddMonoidHom.add_apply]

@[simp] theorem wireHermitian_apply_wireRoot (bar : F ≃+* F) (a b : I) (y : I → F) :
    wireHermitian bar (wireRoot a b) y = y a + y b := by
  change ∑ i, bar (wireRoot a b i) * y i = _
  simp only [wireRoot,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  have h (j : I) : ∑ i, bar ((Pi.single j 1 : I → F) i) * y i = y j := by
    simp [Pi.single_apply,apply_ite,Finset.sum_ite_eq']
  rw [h,h]

/-- A fixed vector is constant on the chosen block, and for an odd
block every such vector lies in the literal fixed space. -/
theorem fixed_cubic_on_tetrahedral_block_iff (D : Module.End F (I → F)) (hD : D^3 = 1)
    (bar : F ≃+* F) (hB : ∀ x y, wireHermitian bar (D x) (D y) = wireHermitian bar x y)
    (S : Finset I) (hS : Odd S.card) (hU : cubicMoving D = supportedSumZero S)
    (v : I → F) :
    D v = v ↔ ∀ a ∈ S, ∀ b ∈ S, v a = v b := by
  have hConst (x : I → F) (hx : D x = x) : ∀ a ∈ S, ∀ b ∈ S, x a = x b := by
    intro a ha b hb
    have hroot : wireRoot (F := F) a b ∈ cubicMoving D :=
      hU.symm ▸ root_mem_supportedSumZero ha hb
    have h := cubic_moving_orthogonal_of_isometry D (wireHermitian bar) hB hroot hx
    rw [wireHermitian_apply_wireRoot] at h
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h
  refine ⟨hConst v,fun hconst => ?_⟩
  have hV : v ∈ D.eigenspace 1 ⊔ cubicMoving D := by
    rw [cubic_fixed_sup_moving_eq_top D hD]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hV
  have hx' : D x = x := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hx
  have hxy (a b : I) (ha : a ∈ S) (hb : b ∈ S) : y a = y b := by
    have he := hconst a ha b hb
    change x a + y a = x b + y b at he
    rw [hConst x hx' a ha b hb] at he
    exact add_left_cancel he
  obtain ⟨hSum,hOff⟩ := mem_supportedSumZero.mp (hU ▸ hy)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < S.card by obtain ⟨k,hk⟩ := hS; omega)
  have hSum' : ∑ i ∈ S, y i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hOff j hj)]
    exact hSum
  have hYa : y a = 0 := by
    have he : ∑ i ∈ S, y i = ∑ _ ∈ S, y a :=
      Finset.sum_congr rfl (fun i hi => hxy i a hi ha)
    have hCard : (S.card:F) = 1 :=
      natCast_eq_one_of_odd_of_two_eq_zero hS CharTwo.two_eq_zero
    rw [he,Finset.sum_const,nsmul_eq_mul,hCard,one_mul] at hSum'
    exact hSum'
  have hy₀ : y = 0 := by
    funext i
    by_cases hi : i ∈ S
    · exact (hxy i a hi ha).trans hYa
    · exact hOff i hi
  rw [hy₀,add_zero]
  exact hx'

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
