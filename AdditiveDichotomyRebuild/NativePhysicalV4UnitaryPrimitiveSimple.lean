import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryPrimitivePeriod
import AdditiveDichotomyRebuild.NativeCentralFittingResidualProjective

/-! A perfect minimal normal subgroup meeting the largest primitive
period of the actual binary action is simple. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open CFSG.Timmesfeld CFSG.QuasithinUnique.Setup.Offender
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Once a period-`2d` primitive prime occurs in the minimal normal
subgroup itself, there can be only one simple direct factor. -/
theorem simple_of_perfect_minimal_normal_of_primitive_period {d q : ℕ}
    (hd : 0 < d) (hq : IsPrimitivePrimeDivisor q (2*d))
    (Q : Subgroup (HyperbolicLinear d)) (N : Subgroup Q)
    [N.Normal] [Group.IsPerfect N] (hne : N ≠ ⊥)
    (hmin : ∀ A : Subgroup Q, A.Normal → A ≤ N → A = ⊥ ∨ A = N)
    (hqn : q ∣ Nat.card N) : IsSimpleGroup N := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨r,S,hr,_,hS,_,_,e,he⟩ :=
    CFSG.LocalCores.minimal_normal_simple_factors (G := Q) inferInstance hne hmin
  have hprod : q ∣ ∏ i : Fin r, Nat.card (S i) := by
    rw [← Nat.card_pi, Nat.card_congr e.toEquiv]
    exact hqn
  obtain ⟨i,_,hqi⟩ := ((Nat.prime_iff.mp hq.prime).dvd_finsetProd_iff _).mp hprod
  let : Fact q.Prime := ⟨hq.prime⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := S i) q hqi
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
    apply Group.IsPerfect.not_isMulCommutative (S j)
    apply IsMulCommutative.of_comm
    intro y z
    have hx' : orderOf x.val.val = q := by rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,hx]
    have hComm (w : S j) : Commute x.val.val w.val.val := by
      have hC := (Pi.mulSingle_commute (Ne.symm hji) x w).map e.toMonoidHom
      have hEq := congrArg (fun g : N => g.val.val) hC.eq
      change (e (Pi.mulSingle i x)).val.val * (e (Pi.mulSingle j w)).val.val =
        (e (Pi.mulSingle j w)).val.val * (e (Pi.mulSingle i x)).val.val at hEq
      change x.val.val * w.val.val = w.val.val * x.val.val
      simpa only [hSingle] using hEq
    apply Subtype.ext
    apply Subtype.ext
    exact commute_of_primitive_centralizer hd hq x.val.val hx' y.val.val z.val.val (hComm y) (hComm z)
  have hrOne : r = 1 := by
    have hcard : Fintype.card (Fin r) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨i,hOnly⟩
    simpa only [Fintype.card_fin] using hcard
  subst r
  let E : ((i : Fin 1) → S i) ≃* S 0 :=
    { toEquiv := Equiv.piUnique (fun i => S i)
      map_mul' _ _ := rfl }
  let : IsSimpleGroup (S 0) := hS 0
  exact (e.symm.trans E).isSimpleGroup

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
