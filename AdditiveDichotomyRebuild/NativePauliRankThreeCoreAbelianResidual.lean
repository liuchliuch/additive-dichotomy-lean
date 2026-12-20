import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimitiveOperatorField
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreResidualScalars
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinear
import AdditiveDichotomyRebuild.NativeCentralFittingResidualSocle

/-! A rank-two involution bounds abelian normal operator fields. Perfect
subgroups in prime half-rank contain none of their nontrivial scalars. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap NativeBinaryQuadraticLevels
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open NativePauliTransitiveCore (extension_degree_dvd_two_of_rank_two)
open NativeCentralFittingResidualSocle

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

private def operatorUnit (T : Subgroup GL₂) : T →* (operatorAlgebra T)ˣ where
  toFun a :=
    { val := ⟨a.val.val,Algebra.subset_adjoin ⟨a.val,a.property,rfl⟩⟩
      inv := ⟨a.val.inv,Algebra.subset_adjoin ⟨a.val⁻¹,T.inv_mem a.property,rfl⟩⟩
      val_inv := Subtype.ext a.val.val_inv
      inv_val := Subtype.ext a.val.inv_val }
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

omit [FiniteDimensional (ZMod 2) V] in
private theorem operatorUnit_injective (T : Subgroup GL₂) : Function.Injective (operatorUnit T) :=
  fun _ _ h => Subtype.ext (Units.ext (congrArg (fun a : (operatorAlgebra T)ˣ => (a.val : End₂)) h))

/-- In the actual binary rank-three action, a normal abelian subgroup
inside a perfect subgroup is trivial when a rank-two involution is present. -/
theorem rank_three_abelian_normal_in_perfect_eq_bot
    (A : QuadraticForm (ZMod 2) V) (hA : PolarNondeg A)
    {d : ℕ} (hd : 2 < d) (h3 : ¬ 3 ∣ d) (hV : finrank (ZMod 2) V = 2*d)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hcom : ∀ g ∈ T, ∀ h ∈ T, g * h = h * g)
    (hT : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : U, (g.val : End₂) x = y)
    (g : U) (hgs : g^2 = 1) (hgRank : finrank (ZMod 2) (g.val.val - LinearMap.id).range = 2)
    (R : Subgroup U) [Group.IsPerfect R] (hTR : T.subgroupOf U ≤ R) : T.subgroupOf U = ⊥ := by
  classical
  let F := operatorAlgebra T
  have hF := rank_three_normal_operatorAlgebra_isField A hA (by omega) hTU hTn hcom hT
  let : Field F := hF.toField
  let : Module F V := Module.compHom V ((operatorAlgebra T).val : F →+* End₂)
  let : IsScalarTower (ZMod 2) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : FiniteDimensional F V := Module.Finite.of_finite
  let : Finite End₂ := Module.finite_of_finite (ZMod 2)
  let : Finite F := Subtype.finite
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  let σ : F ≃+* F := operatorConjHom (conj_mem_of_subgroupOf_normal hTU hTn) g
  have hσ (c : F) (v : V) : g.val.toLinearEquiv (c • v) = σ c • g.val.toLinearEquiv v :=
    operatorConjHom_apply_apply (conj_mem_of_subgroupOf_normal hTU hTn) g c v
  have hInv : Function.Involutive g.val.toLinearEquiv := by
    intro x
    have he := congrArg (fun a : U => (a.val : End₂) x) hgs
    rw [pow_two] at he
    exact he
  have hfd := (extension_degree_dvd_two_of_rank_two g.val.toLinearEquiv hInv σ hσ hd hV hgRank).2
  rcases (Nat.dvd_prime Nat.prime_two).mp hfd with hfd | hfd
  · have hcard : Nat.card F = 2 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hfd,pow_one]
    have hu : Nat.card Fˣ = 1 := by rw [Nat.card_units,hcard]
    have hTcard := Subgroup.card_dvd_of_injective (operatorUnit T) (operatorUnit_injective T)
    change Nat.card T ∣ Nat.card Fˣ at hTcard
    rw [hu] at hTcard
    have hbot := Subgroup.card_eq_one.mp (Nat.dvd_one.mp hTcard)
    rw [hbot,Subgroup.bot_subgroupOf]
  · have hcard : Nat.card F = 4 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hfd]
      decide
    rw [eq_bot_of_le_perfect_of_operator_field_four hTU hTn hF hcard hV h3 R hTR,
      Subgroup.bot_subgroupOf]

/-- The actual quadratic label group has a perfect nonabelian minimal
normal subgroup inside any nontrivial perfect normal subgroup. -/
theorem rank_three_exists_perfect_minimal_in_residual
    (A : QuadraticForm (ZMod 2) V) (hA : PolarNondeg A)
    {d : ℕ} (hd : 2 < d) (h3 : ¬ 3 ∣ d) (hV : finrank (ZMod 2) V = 2*d)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (hT : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (g : Q) (hgs : g^2 = 1) (hgRank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2)
    (R : Subgroup Q) [R.Normal] [Group.IsPerfect R] (hR : R ≠ ⊥) :
    ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧ ¬ IsMulCommutative N := by
  classical
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  obtain ⟨N,hN,hNR⟩ := exists_minimal_normal_le R hR
  let : N.Normal := hN.1
  let J := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).symm
  let U := Q.map J.toMonoidHom
  let j := Q.equivMapOfInjective J.toMonoidHom J.injective
  let R' := R.map j.toMonoidHom
  let : Group.IsPerfect R' := Group.IsPerfect.ofSurjective
    (j.toMonoidHom.subgroupMap_surjective R)
  have hNA : ¬ IsMulCommutative N := by
    intro hcom
    let T := N.map (U.subtype.comp j.toMonoidHom)
    have hTU : T ≤ U := by
      rintro _ ⟨x,_,rfl⟩
      exact (j x).property
    have hEq : T.subgroupOf U = N.map j.toMonoidHom := by
      change (N.map (U.subtype.comp j.toMonoidHom)).comap U.subtype = _
      rw [← Subgroup.map_map,Subgroup.comap_map_eq_self_of_injective U.subtype_injective]
    have hTn : (T.subgroupOf U).Normal := hEq.symm ▸ hN.1.map _ j.surjective
    have hcom' : ∀ a ∈ T, ∀ b ∈ T, a*b=b*a := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact congrArg (fun x : N => (U.subtype.comp j.toMonoidHom) x.val)
        ((isMulCommutative_iff.mp hcom) (⟨a,ha⟩ : N) ⟨b,hb⟩)
    have htrans (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : A x = A y) :
        ∃ u : U, (u.val : End₂) x = y := by
      obtain ⟨u,hu⟩ := hT x y hx hy hxy
      exact ⟨j u,hu⟩
    have hs : (j g)^2 = 1 := by rw [← map_pow,hgs,map_one]
    have hTR : T.subgroupOf U ≤ R' := hEq.symm ▸ Subgroup.map_mono hNR
    have hz := rank_three_abelian_normal_in_perfect_eq_bot A hA hd h3 hV
      hTU hTn hcom' htrans (j g) hs hgRank R' hTR
    rw [hEq] at hz
    exact hN.2.1 ((Subgroup.map_eq_bot_iff_of_injective _ j.injective).mp hz)
  have hPerf : Group.IsPerfect N := Group.isPerfect_def.mpr
    ((minimal_normal_characteristic_simple N hN (commutator N)).resolve_left
      (fun h => hNA ((commutator_eq_bot_iff N).mp h)))
  exact ⟨N,hN,hPerf,hNA⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
