import AdditiveDichotomyRebuild.NativePauliRankThreeCoreLargePeriodRestriction
import AdditiveDichotomyRebuild.NativeSocleSimpleFactors

/-! The large period from a split rank-three orbit, when present in an
actual minimal normal subgroup, forces that subgroup to be perfect. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NativeBinaryGLCocycle NativeParitySubdirect
open NativeCentralFittingResidualSocle NativeSocleSimpleFactors
open CFSG.LinearAlgebra CFSG.Timmesfeld
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A binary irreducible abelian subgroup can carry only primitive
periods dividing the dimension. -/
theorem binary_period_dvd_dimension_of_irreducible_abelian
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (T : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) V))
    (hI : ∀ W : Submodule (ZMod 2) V,
      (∀ t ∈ T, ∀ v ∈ W, (t : Module.End (ZMod 2) V) v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hT : IsMulCommutative T) {r k : ℕ} (hk : 0 < k)
    (hr : IsPrimitivePrimeDivisor r k) (hd : 0 < finrank (ZMod 2) V)
    (g : T) (hg : orderOf g = r) : k ∣ finrank (ZMod 2) V := by
  have hc : g.val ∈ Subgroup.centralizer (T : Set _) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    exact congrArg Subtype.val ((isMulCommutative_iff.mp hT) (⟨t,ht⟩ : T) g)
  obtain ⟨-,j,_,hj,_,hord,-⟩ :=
    irreducible_binary_linear_centralizer_field_degree_bound hd rfl T hI g.val hc
  have ho : orderOf g.val = r := (Subgroup.orderOf_coe g).trans hg
  exact ((hr.dvd_sub_one_iff hk j).mp (ho ▸ hord)).trans hj

/-- On the literal binary quadratic labels, a nondividing large
period in a minimal normal subgroup makes its restriction irreducible and
constructs its perfect, centerless product of nonabelian simple factors. -/
theorem rank_three_perfect_minimal_of_large_period
    {d : ℕ} (hd : 3 ≤ d) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) (hMin : MinimalNormal N) {r k : ℕ} (hk : d < k)
    (hr : IsPrimitivePrimeDivisor r k) (hN : r ∣ Nat.card N) (hkd : ¬ k ∣ 2*d) :
    IsIrreducible ((labelRepresentation Q).comp N.subtype) ∧ Group.IsPerfect N ∧
      Subgroup.center N = ⊥ ∧ Factorization N := by
  let : N.Normal := hMin.1
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hMin.2.1
  let : Finite N := Subtype.finite
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let ρ := (labelRepresentation Q).comp N.subtype
  let : IsIrreducible ρ :=
    rank_three_normal_restriction_irreducible_of_large_period hd A hA Q hT N hk hr hN
  let e := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (HyperbolicSpace d)).symm
  let f := e.toMonoidHom.comp (Q.subtype.comp N.subtype)
  have hf : Function.Injective f := e.injective.comp
    (Q.subtype_injective.comp N.subtype_injective)
  let T := f.range
  let t := MonoidHom.ofInjective hf
  have hI (W : Submodule (ZMod 2) (HyperbolicSpace d))
      (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Module.End (ZMod 2) (HyperbolicSpace d)) v ∈ W) :
      W = ⊥ ∨ W = ⊤ := by
    let W' : Subrepresentation ρ :=
      ⟨W,fun x _ hv => hW (f x) ⟨x,rfl⟩ _ hv⟩
    exact (eq_bot_or_eq_top W').imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  have hNA : ¬ IsMulCommutative N := by
    intro hcom
    let : IsMulCommutative T := (isMulCommutative_iff.mpr
      (fun x y => by
        obtain ⟨a,rfl⟩ := t.surjective x
        obtain ⟨b,rfl⟩ := t.surjective y
        rw [← map_mul,← map_mul,(isMulCommutative_iff.mp hcom) a b]))
    let : Fact r.Prime := ⟨hr.prime⟩
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := N) r hN
    have ha := binary_period_dvd_dimension_of_irreducible_abelian T hI inferInstance
      (by omega) hr (by omega) (t g) ((orderOf_injective t.toMonoidHom t.injective g).trans hg)
    exact hkd (hV ▸ ha)
  have hP : Group.IsPerfect N := Group.isPerfect_def.mpr
    ((minimal_normal_characteristic_simple N hMin (commutator N)).resolve_left
      (fun h => hNA ((commutator_eq_bot_iff N).mp h)))
  have hZ : Subgroup.center N = ⊥ :=
    (minimal_normal_characteristic_simple N hMin (Subgroup.center N)).resolve_right
      (fun h => hNA (Subgroup.center_eq_top_iff.mp h))
  exact ⟨inferInstance,hP,hZ,factorization (fun H hH => by
    let : H.Characteristic := hH
    exact minimal_normal_characteristic_simple N hMin H) hZ⟩

/-- The actual split singular orbit contributes period 2(d−1). If its
primitive prime occurs in the chosen minimal normal subgroup, that group
has the full irreducible perfect structure on the original labels. -/
theorem split_rank_three_perfect_minimal_of_singular_period
    {d : ℕ} (hd : 3 ≤ d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) (hMin : MinimalNormal N) {r : ℕ}
    (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hN : r ∣ Nat.card N) :
    IsIrreducible ((labelRepresentation Q).comp N.subtype) ∧ Group.IsPerfect N ∧
      Subgroup.center N = ⊥ ∧ Factorization N := by
  apply rank_three_perfect_minimal_of_large_period hd A hA Q hT N hMin (by omega) hr hN
  intro h
  have htwo := Nat.dvd_sub (show 2*(d-1) ∣ 2*d from h) (dvd_refl (2*(d-1)))
  rw [show 2*d-2*(d-1) = 2 by omega] at htwo
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) htwo

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
