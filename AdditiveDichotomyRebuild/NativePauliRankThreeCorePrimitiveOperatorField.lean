import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionPrimitive
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOperatorField
import Mathlib.LinearAlgebra.Pi

/-! The actual commutative operator algebra of an abelian normal
subgroup in the binary rank-three action is a field. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap NativeBinaryQuadraticLevels
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

/-- A minimal nonzero operator generates a genuine permuted system if
its range is proper. The binary level transitivity excludes this system. -/
theorem rank_three_normal_operatorAlgebra_isField
    (A : QuadraticForm (ZMod 2) V) (hA : PolarNondeg A)
    (hd : 5 ≤ finrank (ZMod 2) V)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hcom : ∀ g ∈ T, ∀ h ∈ T, g * h = h * g)
    (hT : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : U, (g.val : End₂) x = y) : IsField (operatorAlgebra T) := by
  classical
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite End₂ := Module.finite_of_finite (ZMod 2)
  let F := operatorAlgebra T
  let : Finite F := Subtype.finite
  let B := operatorConjHom (conj_mem_of_subgroupOf_normal hTU hTn)
  let act : U →* (V ≃ₗ[ZMod 2] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).toMonoidHom.comp U.subtype
  let ρ : Representation (ZMod 2) U V := (Units.coeHom End₂).comp U.subtype
  have hcomm (x y : F) : (x : End₂) * (y : End₂) = (y : End₂) * (x : End₂) :=
    mul_comm_of_mem_operatorAlgebra hcom x.property y.property
  have h01 : (0 : F) ≠ 1 := by
    intro h
    exact zero_ne_one (congrArg (fun x : F => (x : End₂)) h)
  let D (n : ℕ) := ∃ x : F, x ≠ 0 ∧ finrank (ZMod 2) (x : End₂).range = n
  have hD : ∃ n, D n := ⟨_,1,h01.symm,rfl⟩
  obtain ⟨a,ha,haD⟩ := Nat.find_spec hD
  have hmin (x : F) (hx : x ≠ 0) :
      finrank (ZMod 2) (a : End₂).range ≤ finrank (ZMod 2) (x : End₂).range := by
    rw [haD]
    exact Nat.find_min' hD ⟨x,hx,rfl⟩
  let c (g : U) : F := B g a
  let R (g : U) : Submodule (ZMod 2) V := (c g : End₂).range
  have hca : c 1 = a := by simp [c]
  have hc (g : U) : c g ≠ 0 := fun h => ha ((B g).injective (h.trans (map_zero _).symm))
  have hmove (g h : U) (x : V) :
      (act g) ((c h : End₂) x) = (c (g*h) : End₂) ((act g) x) := by
    have hgh : c (g*h) = B g (c h) := by
      dsimp only [c]
      rw [map_mul]
      rfl
    rw [hgh]
    exact operatorConjHom_apply_apply (conj_mem_of_subgroupOf_normal hTU hTn) g (c h) x
  have hRmap (g h : U) : (R h).map (act g).toLinearMap = R (g*h) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨act g x,(hmove g h x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := (act g).surjective x
      exact ⟨(c h : End₂) z,⟨z,rfl⟩,hmove g h z⟩
  have hRd (g : U) : finrank (ZMod 2) (R g) = finrank (ZMod 2) (a : End₂).range := by
    have h := (act g).submoduleMap (R 1) |>.finrank_eq
    rw [hRmap, mul_one] at h
    change finrank (ZMod 2) (c 1 : End₂).range = finrank (ZMod 2) (R g) at h
    rw [hca] at h
    exact h.symm
  have hProd (g h : U) (hne : c g*c h ≠ 0) :
      ((c g*c h : F) : End₂).range = R g ∧ ((c g*c h : F) : End₂).range = R h := by
    have hle : ((c g*c h : F) : End₂).range ≤ R g :=
      LinearMap.range_comp_le_range _ _
    have hle' : ((c g*c h : F) : End₂).range ≤ R h := by
      change ((c g : End₂) * (c h : End₂)).range ≤ _
      rw [hcomm]
      exact LinearMap.range_comp_le_range _ _
    have hm := hmin (c g*c h) hne
    exact ⟨Submodule.eq_of_le_of_finrank_le hle ((hRd g).le.trans hm),
      Submodule.eq_of_le_of_finrank_le hle' ((hRd h).le.trans hm)⟩
  have hRne (g : U) : R g ≠ ⊥ := fun h =>
    hc g (Subtype.ext (LinearMap.range_eq_bot.mp h))
  have hTop : (⨆ g, R g) = ⊤ := by
    apply (invariant_eq_bot_or_top hA (by omega) ρ hT _ ?_).resolve_left
    · intro h
      exact hRne 1 (le_bot_iff.mp (h ▸ le_iSup R 1))
    · intro g x hx
      have hg : (⨆ h, R h).map (act g).toLinearMap ≤ ⨆ h, R h := by
        rw [Submodule.map_iSup]
        exact iSup_le fun h => (hRmap g h).symm ▸ le_iSup R (g*h)
      exact hg ⟨x,hx,rfl⟩
  have haSq : c 1 * c 1 ≠ 0 := by
    intro hz
    have hkill (g : U) : R g ≤ (c 1 : End₂).ker := by
      intro y hy
      obtain ⟨x,rfl⟩ := hy
      change ((c 1*c g : F) : End₂) x = 0
      by_cases h : c 1*c g = 0
      · rw [h]; rfl
      · have he := (hProd 1 g h).1.symm.trans (hProd 1 g h).2
        have hy : (c g : End₂) x ∈ R 1 := he.symm ▸ ⟨x,rfl⟩
        obtain ⟨y,hy⟩ := hy
        change (c 1 : End₂) ((c g : End₂) x) = 0
        rw [← hy]
        exact congrArg (fun t : F => (t : End₂) y) hz
    have he : (c 1 : End₂).ker = ⊤ :=
      top_le_iff.mp (hTop ▸ iSup_le hkill)
    exact hc 1 (Subtype.ext (LinearMap.ker_eq_top.mp he))
  have hSquare (g : U) : c g * c g ≠ 0 := by
    have ha' : a*a ≠ 0 := by simpa only [hca] using haSq
    simpa only [c,map_mul] using (fun h : B g (a*a) = 0 =>
      ha' ((B g).injective (h.trans (map_zero _).symm)))
  have hRepInject (g : U) :
      Function.Injective (fun x : R g => (c g : End₂) x.val) := by
    let f : R g → R g := fun x => ⟨(c g : End₂) x.val,⟨x.val,rfl⟩⟩
    have hs : Function.Surjective f := by
      intro y
      have hy : y.val ∈ ((c g*c g : F) : End₂).range :=
        (hProd g g (hSquare g)).1.symm ▸ y.property
      obtain ⟨x,hx⟩ := hy
      exact ⟨⟨(c g : End₂) x,⟨x,rfl⟩⟩,Subtype.ext hx⟩
    have hi := Finite.injective_iff_surjective.mpr hs
    exact fun x y h => hi (Subtype.ext h)
  have hRtop : R 1 = ⊤ := by
    by_contra hbad
    let I := Set.range R
    let W (i : I) : Submodule (ZMod 2) V := i.val
    let r (i : I) : U := Classical.choose i.property
    have hir (i : I) : R (r i) = W i := Classical.choose_spec i.property
    let q (i : I) : End₂ := c (r i)
    have hRange (i : I) : (q i).range = W i := hir i
    let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
      (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
    let : Fintype I := Fintype.ofFinite I
    have hI : 1 < Fintype.card I := by
      by_contra! he
      let : Subsingleton I := ⟨Fintype.card_le_one_iff.mp he⟩
      have h (g : U) : R g = R 1 :=
        congrArg Subtype.val (Subsingleton.elim (⟨R g,⟨g,rfl⟩⟩ : I) (⟨R 1,⟨1,rfl⟩⟩ : I))
      apply hbad
      simpa only [h,iSup_const] using hTop
    let : ∀ i : I, Nontrivial (W i) := fun i =>
      Submodule.nontrivial_iff_ne_bot.mpr (hir i ▸ hRne (r i))
    have hWi : (⨆ i : I, W i) = ⊤ := by
      apply top_unique
      rw [← hTop]
      exact iSup_le fun g => le_iSup W (⟨R g,⟨g,rfl⟩⟩ : I)
    have hkill (i j : I) (hij : i ≠ j) (x : W j) : q i x.val = 0 := by
      have hzero : c (r i)*c (r j) = 0 := by
        by_contra h
        apply hij
        apply Subtype.ext
        exact (hir i).symm.trans (((hProd _ _ h).1.symm.trans (hProd _ _ h).2).trans (hir j))
      obtain ⟨y,hy⟩ : x.val ∈ (q j).range := (hRange j).symm ▸ x.property
      rw [← hy]
      exact congrArg (fun t : F => (t : End₂) y) hzero
    have hInj (i : I) : Function.Injective (fun x : W i => q i x.val) := by
      intro x y h
      apply Subtype.ext
      let x' : R (r i) := ⟨x.val,(hir i).symm ▸ x.property⟩
      let y' : R (r i) := ⟨y.val,(hir i).symm ▸ y.property⟩
      exact congrArg (fun z : R (r i) => z.val) (hRepInject (r i) (show
        (c (r i) : End₂) x'.val = (c (r i) : End₂) y'.val from h))
    let L : (∀ i : I, W i) →ₗ[ZMod 2] V :=
      LinearMap.lsum (ZMod 2) (fun i : I => W i) (ZMod 2) (fun i => (W i).subtype)
    have hdiag (i : I) (x : ∀ i : I, W i) : q i (L x) = q i (x i).val := by
      change q i ((LinearMap.lsum (ZMod 2) (fun i : I => W i) (ZMod 2)
        (fun i => (W i).subtype)) x) = _
      simp only [LinearMap.lsum_apply,LinearMap.sum_apply,LinearMap.comp_apply,
        LinearMap.proj_apply,Submodule.coe_subtype,map_sum]
      exact Finset.sum_eq_single i (fun j _ hji => hkill i j hji.symm (x j)) (by simp)
    have hLin : Function.Injective L := by
      intro x y h
      funext i
      apply hInj i
      change q i (x i).val = q i (y i).val
      rw [← hdiag i x,← hdiag i y,h]
    have hLsurj : Function.Surjective L := by
      apply LinearMap.range_eq_top.mp
      apply top_unique
      rw [← hWi]
      apply iSup_le
      intro i x hx
      exact ⟨Pi.single i ⟨x,hx⟩,LinearMap.lsum_piSingle _ _ _ _ _ _⟩
    let e := (LinearEquiv.ofBijective L ⟨hLin,hLsurj⟩).symm
    have he (x : V) (i : I) : e x i = 0 ↔ q i x = 0 := by
      have h := hdiag i (e x)
      change q i (e.symm (e x)) = _ at h
      rw [LinearEquiv.symm_apply_apply] at h
      rw [h,← (q i).map_zero]
      exact ⟨fun h => congrArg (fun z : W i => q i z.val) h,
        fun h => hInj i (show q i (e x i).val = q i (0 : W i).val from h)⟩
    have hperm (g : U) : ∃ σ : Equiv.Perm I, ∀ x i,
        e (act g x) (σ i) = 0 ↔ e x i = 0 := by
      let s : I → I := fun i => ⟨(W i).map (act g).toLinearMap,
        ⟨g*r i,by rw [← hRmap,hir]⟩⟩
      have hs : Function.Injective s := by
        intro i j h
        apply Subtype.ext
        exact Submodule.map_injective_of_injective (act g).injective (congrArg Subtype.val h)
      let σ := Equiv.ofBijective s ⟨hs,Finite.surjective_of_injective hs⟩
      refine ⟨σ,fun x i => ?_⟩
      rw [he,he]
      let j := σ i
      let b : F := c (g*r i)
      have hbr : (b : End₂).range = W j := by
        change R (g*r i) = (W i).map (act g).toLinearMap
        rw [← hRmap,hir]
      have hqbr (v : V) : q j v = 0 ↔ (b : End₂) v = 0 := by
        have hcb := congrArg (fun f : End₂ => f v) (hcomm (c (r j)) b)
        change q j ((b : End₂) v) = (b : End₂) (q j v) at hcb
        constructor
        · intro h
          have hv : (b : End₂) v ∈ W j := hbr ▸ ⟨v,rfl⟩
          have hh := hInj j (a₁ := ⟨(b : End₂) v,hv⟩) (a₂ := 0) (by
            change q j ((b : End₂) v) = q j 0
            rw [hcb,h,map_zero,map_zero])
          exact congrArg Subtype.val hh
        · intro h
          have hv : q j v ∈ R (g*r i) := by
            change q j v ∈ (b : End₂).range
            rw [hbr,← hRange j]
            exact ⟨v,rfl⟩
          have hh := hRepInject (g*r i) (a₁ := ⟨q j v,hv⟩) (a₂ := 0) (by
            change (b : End₂) (q j v) = (b : End₂) 0
            rw [← hcb,h,map_zero,map_zero])
          exact congrArg Subtype.val hh
      change q j (act g x) = 0 ↔ q i x = 0
      rw [hqbr,← hmove]
      exact ⟨fun h => (act g).injective (h.trans (map_zero _).symm),
        fun h => by rw [h,map_zero]⟩
    exact no_permuted_block_decomposition A act hT e hd hI hperm
  have hall (x : F) (hx : x ≠ 0) : Function.Injective (x : End₂) := by
    have haRank : finrank (ZMod 2) (a : End₂).range = finrank (ZMod 2) V := by
      change (c 1 : End₂).range = ⊤ at hRtop
      rw [hca] at hRtop
      rw [hRtop,finrank_top]
    have hfull := Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_le (x : End₂).range).antisymm (haRank ▸ hmin x hx))
    exact Finite.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hfull)
  refine ⟨⟨0,1,h01⟩,fun x y => Subtype.ext (hcomm x y),fun {x} hx => ?_⟩
  have hi : Function.Injective (fun y : F => x*y) := by
    intro y z h
    apply Subtype.ext
    ext v
    exact hall x hx (congrArg (fun t : F => (t : End₂) v) h)
  exact Finite.surjective_of_injective hi 1

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
