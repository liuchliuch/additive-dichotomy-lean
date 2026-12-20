import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorPeriod
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePerfectMinimal
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreNearSinger
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualPerfectMinimal
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSingularDivisor

/-! Transfer the large orbit prime to an actual intrinsic perfect
factor and detect simplicity when it is an inner prime. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NativeBinaryGLCocycle NativePauliTransitiveCore
open NativeCentralFittingResidualSocle NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativePhysicalV4Sector NativeParitySubdirect
open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Timmesfeld CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A split near-Singer prime in the normal subgroup's own order
precludes two distinct perfect direct factors in the original action. -/
theorem simple_of_perfect_minimal_nearSinger_period {d q : ℕ} (hd : 4 ≤ d)
    (hq : IsPrimitivePrimeDivisor q (2*(d-1)))
    (Q : Subgroup (HyperbolicLinear d)) (N : Subgroup Q)
    [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N) (hqn : q ∣ Nat.card N) :
    IsSimpleGroup N := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*(d-1)+2 := by
    rw [Module.finrank_prod]
    simp only [BinarySpace, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change d+d = 2*(d-1)+2
    omega
  obtain ⟨r,S,hr,_,hS,_,_,e,he⟩ :=
    CFSG.LocalCores.minimal_normal_simple_factors (G := Q) inferInstance hmin.2.1 hmin.2.2
  have hprod : q ∣ ∏ i : Fin r, Nat.card (S i) := by
    rw [← Nat.card_pi,Nat.card_congr e.toEquiv]
    exact hqn
  obtain ⟨i,_,hqi⟩ := ((Nat.prime_iff.mp hq.prime).dvd_finsetProd_iff _).mp hprod
  let : Fact q.Prime := ⟨hq.prime⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := S i) q hqi
  have hx' : orderOf x.val.val = q := by rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,hx]
  have hSingle (j : Fin r) (v : S j) : (e (Pi.mulSingle j v)).val = v.val := by
    rw [he j _ (fun k hk => by simp [Pi.mulSingle_eq_of_ne hk]),Pi.mulSingle_eq_same]
  have hOnly (j : Fin r) : j = i := by
    by_contra hji
    let f := (Pi.evalMonoidHom (fun j => S j) j).comp e.symm.toMonoidHom
    have hf : Function.Surjective f := fun w =>
      ⟨e (Pi.mulSingle j w),by
        change e.symm (e (Pi.mulSingle j w)) j = w
        rw [e.symm_apply_apply,Pi.mulSingle_eq_same]⟩
    let : Group.IsPerfect (S j) := Group.IsPerfect.ofSurjective hf
    let : Nontrivial (S j) := (hS j).toNontrivial
    obtain ⟨y,hy⟩ := exists_ne (1 : S j)
    let ρ := Q.subtype.comp (S j).subtype
    have hComm (w : S j) : Commute x.val.val (ρ w) := by
      have hC := (Pi.mulSingle_commute (Ne.symm hji) x w).map e.toMonoidHom
      have hEq := congrArg (fun g : N => g.val.val) hC.eq
      change (e (Pi.mulSingle i x)).val.val * (e (Pi.mulSingle j w)).val.val =
        (e (Pi.mulSingle j w)).val.val * (e (Pi.mulSingle i x)).val.val at hEq
      change x.val.val * w.val.val = w.val.val * x.val.val
      simpa only [hSingle] using hEq
    have h := perfect_group_centralizing_nearSinger_eq_one (by omega : 3 ≤ d-1)
      hq hV hx' ρ hComm y
    apply hy
    apply Q.subtype_injective.comp (S j).subtype_injective
    change ρ y = ρ 1
    simpa only [map_one] using h
  have hrOne : r = 1 := by
    have hcard : Fintype.card (Fin r) = 1 := Fintype.card_eq_one_iff.mpr ⟨i,hOnly⟩
    simpa only [Fintype.card_fin] using hcard
  subst r
  let E : ((i : Fin 1) → S i) ≃* S 0 :=
    { toEquiv := Equiv.piUnique (fun i => S i)
      map_mul' _ _ := rfl }
  let : IsSimpleGroup (S 0) := hS 0
  exact (e.symm.trans E).isSimpleGroup

/-- The split orbit supplies an actual near-Singer element of prime
order, by the ordinary orbit-stabilizer and Cauchy theorems. -/
theorem exists_nearSinger_element_of_split_rank_three {d : ℕ} (hd : 16 ≤ d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor q (2*(d-1)) ∧ ∃ g : Q, orderOf g = q := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let : Fintype Q := Fintype.ofFinite Q
  have hStd : IsStdSpace true A (d-1+1) := by rwa [show d-1+1=d by omega]
  have h := exists_primitive_divisor_of_singular_transitive (by omega : 4 ≤ d-1)
    (by omega : d-1 ≠ 6) hStd Q.subtype
    (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x)
    (fun x y hx hy hAx hAy => hT x y hx hy (hAx.trans hAy.symm))
    (MonoidHom.id Q) Function.injective_id
  obtain ⟨q,hq,hQ⟩ := h
  have hp : IsPrimitivePrimeDivisor q (2*(d-1)) := hq
  let : Fact q.Prime := ⟨hp.prime⟩
  exact ⟨q,hp,exists_prime_orderOf_dvd_card' (G := Q) q hQ⟩

/-- The near-Singer element fixes the intrinsic simple factors and acts
nontrivially on at least one of them. -/
theorem nearSinger_prime_divides_some_factor_aut {d q : ℕ} (hd : 4 ≤ d)
    (hq : IsPrimitivePrimeDivisor q (2*(d-1)))
    (Q : Subgroup (HyperbolicLinear d)) (N : Subgroup Q)
    [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (g : Q) (hg : orderOf g = q) :
    ∃ i : Factor N, q ∣ Nat.card (MulAut i.val) := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun u : HyperbolicLinear d => (u : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let : Fact q.Prime := ⟨hq.prime⟩
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hmin.2.1
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hc := simple_factor_count_le_binary_half hF ρ hρ
  change Fintype.card (Factor N) ≤ d at hc
  have hqLarge := primitive_prime_gt_binary_dimension (d := d-1) (by omega) hq
  let α : MulAut N := (MulAut.conjNormal : Q →* MulAut N) g
  have hαpow : α^q = 1 := by
    dsimp only [α]
    rw [← map_pow,← hg,pow_orderOf_eq_one,map_one]
  have hαne : α ≠ 1 := by
    intro h
    have hC (x : N) : Commute g.val (ρ x) := by
      have hx := congrArg (fun a : MulAut N => (a x).val.val) h
      change g.val * x.val.val * g.val⁻¹ = x.val.val at hx
      exact mul_inv_eq_iff_eq_mul.mp hx
    have hg' : orderOf g.val = q := (Subgroup.orderOf_coe g).trans hg
    have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*(d-1)+2 := by
      rw [Module.finrank_prod]
      simp only [BinarySpace, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one]
      change d+d = 2*(d-1)+2
      omega
    obtain ⟨x,hx⟩ := exists_ne (1 : N)
    have hy := perfect_group_centralizing_nearSinger_eq_one (by omega : 3 ≤ d-1)
      hq hV hg' ρ hC x
    exact hx (hρ (by simpa only [map_one] using hy))
  have hfix := factorPermutation_eq_one_of_large_prime (by omega) α hαpow
  have hInv (i : Factor N) : i.val.map α.toMonoidHom = i.val :=
    congrArg Subtype.val (congrArg (fun u : Equiv.Perm (Factor N) => u i) hfix)
  let β (i : Factor N) : MulAut i.val := (α.subgroupMap i.val).trans (MulEquiv.subgroupCongr (hInv i))
  have hβ (i : Factor N) (x : i.val) : (β i x).val = α x.val := rfl
  have hNontriv : ∃ i, β i ≠ 1 := by
    by_contra! h
    apply hαne
    have hSup : (⨆ i : Factor N, i.val) = ⊤ := by
      rw [factor_iSup_eq_socle]
      exact NativeSocleSimpleFactorsBasic.socle_eq_top (fun A hA => by
        let : A.Characteristic := hA
        exact minimal_normal_characteristic_simple N hmin A)
    have hle (i : Factor N) : i.val ≤ α.toMonoidHom.eqLocus (MonoidHom.id N) := by
      intro y hy
      have he := congrArg Subtype.val (congrArg (fun f : MulAut i.val => f ⟨y,hy⟩) (h i))
      exact he
    have hTop : ⊤ ≤ α.toMonoidHom.eqLocus (MonoidHom.id N) := hSup ▸ iSup_le hle
    exact MulEquiv.ext fun x => hTop (Subgroup.mem_top x)
  obtain ⟨i,hi⟩ := hNontriv
  have hβp (j : ℕ) (x : i.val) : ((β i^j) x).val = (α^j) x.val := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [pow_succ',MulAut.mul_apply,hβ,ih]
  have hp : β i^q = 1 := by
    apply MulEquiv.ext
    intro x
    exact Subtype.ext (by rw [hβp,hαpow]; rfl)
  exact ⟨i, (orderOf_eq_prime hp hi) ▸ orderOf_dvd_natCard (β i)⟩

/-- Recognition of the actual simple normal subgroup, conditional on
excluding the large split orbit prime from the outer orders of the
intrinsic factors. -/
theorem simple_of_split_perfect_minimal_no_nearSinger_outer {d : ℕ} (hd : 16 ≤ d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hmin : MinimalNormal N)
    (hOuter : ∀ (i : Factor N) q, IsPrimitivePrimeDivisor q (2*(d-1)) →
      ¬ q ∣ Nat.card (Outer i.val)) : IsSimpleGroup N ∧
        Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨q,hq,g,hg⟩ := exists_nearSinger_element_of_split_rank_three hd A hA Q hO hT
  obtain ⟨i,hi⟩ := nearSinger_prime_divides_some_factor_aut (by omega) hq Q N hmin g hg
  have hqI := outer_prime_in_group hq.prime (hOuter i q hq) hi
  have hqN := hqI.trans (Subgroup.card_dvd_of_injective i.val.subtype Subtype.val_injective)
  exact ⟨simple_of_perfect_minimal_nearSinger_period (by omega) hq Q N hmin hqN,
    rank_three_normal_restriction_irreducible_of_large_period
      (by omega) A hA Q hT N (by omega) hq hqN⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
