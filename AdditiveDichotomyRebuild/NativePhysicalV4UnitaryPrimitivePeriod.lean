import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerCentralizer
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommutant
import AdditiveDichotomyRebuild.NativeBinaryGLCocycleSwap

/-! In the binary unitary fourth-moment action, a primitive-period
element acts nontrivially on each nonabelian normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativePauliTransitiveCore Module
open CFSG.Timmesfeld CFSG.QuasithinUnique.Setup.Offender

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- A transitive binary label action contains a genuine element of
prime order with multiplicative period equal to the binary dimension. -/
theorem exists_primitive_period_element_of_transitive {d : ℕ} (hd : 3 < d)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor q (2*d) ∧ ∃ g : Q, orderOf g = q := by
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = 2*d
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : V → V)) DFunLike.coe_injective
  let X := {x : V // x ≠ 0}
  let : MulAction Q X :=
    { smul := fun g x => ⟨g.val x.val,fun h => x.property
        (g.val.injective (h.trans (map_zero g.val).symm))⟩
      one_smul := fun _ => Subtype.ext rfl
      mul_smul := fun _ _ _ => Subtype.ext rfl }
  let : MulAction.IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g,hg⟩ := hTrans x.val y.val x.property y.property
    exact ⟨g,Subtype.ext hg⟩⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let a : X := ⟨x,hx⟩
  have hCard := (MulAction.stabilizer Q a).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive Q a,card_nonzero_binary_space hV] at hCard
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  let : Fact q.Prime := ⟨hq.prime⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := Q) q (hq.dvd.trans hCard)
  exact ⟨q,hq,g,hg⟩

/-- The binary linear centralizer of a primitive-period element in its
minimal faithful dimension is commutative. -/
theorem commute_of_primitive_centralizer {d q : ℕ} (hd : 0 < d)
    [Fact q.Prime] (hq : IsPrimitivePrimeDivisor q (2*d))
    (g : HyperbolicLinear d) (hg : orderOf g = q)
    (x y : HyperbolicLinear d) (hx : Commute g x) (hy : Commute g y) : Commute x y := by
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = 2*d
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).symm
  have hE : orderOf (E g) = q := by rw [MulEquiv.orderOf_eq,hg]
  let P := Subgroup.zpowers g
  have hI : IsIrrAct P := by
    intro W hW
    apply primitive_binary_isIrreducible hd hq hV hE W
    intro s hs w hw
    obtain ⟨k,rfl⟩ := hs
    change (((E g)^k : LinearMap.GeneralLinearGroup (ZMod 2) V) :
      Module.End (ZMod 2) V) w ∈ W
    rw [← map_zpow]
    exact hW (g^k) (Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) k) w hw
  obtain ⟨F,hF,_,_,hModule,_,hComm,_,_,_⟩ :=
    finite_irreducible_endomorphism_field_core P hI
  let : Field F := hF
  let : Module F V := hModule
  have hScalar (z : HyperbolicLinear d) (hz : Commute g z) :
      ∃ c : F, ∀ v : V, z v = c • v := by
    apply (hComm z.toLinearMap).mp
    intro p hp v
    obtain ⟨m,rfl⟩ := hp
    exact congrArg (fun e : HyperbolicLinear d => e v) (hz.zpow_left m).eq.symm
  obtain ⟨a,ha⟩ := hScalar x hx
  obtain ⟨b,hb⟩ := hScalar y hy
  apply LinearEquiv.ext
  intro v
  change x (y v) = y (x v)
  rw [ha,hb,hb,ha,smul_smul,smul_smul,mul_comm a b]

/-- A primitive prime for the whole binary dimension divides the
automorphism order of each nonabelian normal subgroup. This only uses
conjugation by the single primitive-period element. -/
theorem primitive_period_divides_normal_aut_of_transitive {d : ℕ} (hd : 3 < d)
    (Q : Subgroup (HyperbolicLinear d))
    (hTrans : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ q : Q, q.val x = y)
    (N : Subgroup Q) [N.Normal] (hNA : ¬ IsMulCommutative N) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor q (2*d) ∧ q ∣ Nat.card (MulAut N) := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  obtain ⟨q,hq,g,hg⟩ := exists_primitive_period_element_of_transitive hd Q hTrans
  let : Fact q.Prime := ⟨hq.prime⟩
  have hgv : orderOf g.val = q := by rw [Subgroup.orderOf_coe,hg]
  let f : Q →* MulAut N := MulAut.conjNormal
  have hf : f g ≠ 1 := by
    intro h
    apply hNA
    have hcentral (z : N) : Commute g.val z.val.val := by
      have he : g.val * z.val.val * g.val⁻¹ = z.val.val :=
        congrArg (fun u : MulAut N => (u z).val.val) h
      exact (mul_inv_eq_iff_eq_mul).mp he
    apply IsMulCommutative.of_comm
    intro z w
    apply Subtype.ext
    apply Subtype.ext
    exact commute_of_primitive_centralizer (by omega) hq g.val hgv z.val.val w.val.val
      (hcentral z) (hcentral w)
  have hOrder : orderOf (f g) = q := by
    apply orderOf_eq_prime _ hf
    rw [← map_pow,← hg,pow_orderOf_eq_one,map_one]
  exact ⟨q,hq,hOrder ▸ orderOf_dvd_natCard (f g)⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
