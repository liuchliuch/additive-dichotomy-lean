import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldCenterWeights
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import CFSG.FeitThompson.Representations.CoprimeAbelianWeightDecomposition

/-! Central weights of the actual odd unitary point radical. The field
scalar action makes all nontrivial central weight spaces equidimensional. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Representation Module
open scoped DirectSum BigOperators commutatorElement

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℂ V]
variable (σ : Representation ℂ G V) (R : Subgroup G) [Finite R]

local instance (H : Subgroup G) : CommGroup (Subgroup.center H) :=
  IsMulCommutative.instCommGroup

private abbrev centralRootRep : Representation ℂ (Subgroup.center R) V :=
  (σ.comp R.subtype).comp (Subgroup.center R).subtype

private abbrev centralWeight (χ : Subgroup.center R →* ℂˣ) : Submodule ℂ V :=
  CFSG.FeitThompson.Representation.characterSpace (centralRootRep σ R) χ

private theorem mem_centralWeight (χ : Subgroup.center R →* ℂˣ) (v : V) :
    v ∈ centralWeight σ R χ ↔ ∀ z : Subgroup.center R, σ ((z : R) : G) v = (χ z : ℂ) • v :=
  CFSG.FeitThompson.Representation.mem_characterSpace_iff (centralRootRep σ R)

private def centralWeightRep (χ : Subgroup.center R →* ℂˣ) :
    Subrepresentation (σ.comp R.subtype) where
  toSubmodule := centralWeight σ R χ
  apply_mem_toSubmodule x v hv := by
    change σ (x : G) v ∈ centralWeight σ R χ
    rw [mem_centralWeight] at hv ⊢
    intro z
    have he : Commute ((z : R) : G) (x : G) :=
      Commute.map (show Commute (z : R) x from
        (Subgroup.mem_center_iff.mp z.property x).symm) R.subtype
    change σ ((z : R) : G) (σ (x : G) v) = _
    rw [← Module.End.mul_apply, ← map_mul, he.eq, map_mul, Module.End.mul_apply, hv z, map_smul]

private theorem centralWeight_finrank_dvd {q m : ℕ}
    (hcard : Nat.card R = q ^ (1 + 2*m)) (hZ : Nat.card (Subgroup.center R) = q)
    (hcomm : ∀ x ∉ Subgroup.center R, ∀ z : Subgroup.center R, ∃ y : R, ⁅y,x⁆ = z.val)
    {χ : Subgroup.center R →* ℂˣ} (hχ : χ ≠ 1) : q^m ∣ finrank ℂ (centralWeight σ R χ) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun z => h z)
  let τ := (centralWeightRep σ R χ).toRepresentation
  obtain ⟨k, S, hbij, hirr⟩ := CFSG.FeitThompson.exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') τ
  have he : (∑ i : Fin k, finrank ℂ (S i).toSubmodule) =
      finrank ℂ (centralWeight σ R χ) := by
    have h := (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
    rwa [Module.finrank_directSum] at h
  rw [← he]
  refine Finset.dvd_sum fun i _ => ?_
  haveI : (S i).toRepresentation.IsIrreducible := hirr i
  haveI := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible
    (S i).toRepresentation (hirr i)
  have hdetect : (S i).toRepresentation z.val ≠ 1 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : (S i).toSubmodule)
    have hv0 : v.val.val ≠ 0 := fun hh => hv (Subtype.ext (Subtype.ext hh))
    have h₁ : σ ((z : R) : G) v.val.val = v.val.val :=
      congrArg (fun w : (S i).toSubmodule => w.val.val) (LinearMap.congr_fun h v)
    have h₂ := (mem_centralWeight σ R _ _).mp v.val.property z
    apply hz
    apply Units.ext
    exact smul_left_injective ℂ hv0
      (h₂.symm.trans (h₁.trans (one_smul ℂ v.val.val).symm))
  rw [radical_irreducible_degree_of_nontrivial_center hcard hZ hcomm
    (S i).toRepresentation hdetect]

private theorem centralWeight_finrank_le_of_conj
    (χ ψ : Subgroup.center R →* ℂˣ) (g : G)
    (hg : ∀ z : Subgroup.center R, ∃ z' : Subgroup.center R,
      g⁻¹ * ((z : R) : G) * g = ((z' : R) : G) ∧ χ z' = ψ z) :
    finrank ℂ (centralWeight σ R χ) ≤ finrank ℂ (centralWeight σ R ψ) := by
  let E : centralWeight σ R χ →ₗ[ℂ] centralWeight σ R ψ :=
    ((σ g).comp (centralWeight σ R χ).subtype).codRestrict _ fun v => by
      change σ g v.val ∈ centralWeight σ R ψ
      refine (mem_centralWeight σ R _ _).mpr fun z => ?_
      obtain ⟨z', hz', hzψ⟩ := hg z
      have he : ((z : R) : G) * g = g * ((z' : R) : G) := by
        rw [← hz']
        group
      change σ ((z : R) : G) (σ g v.val) = _
      rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
        (mem_centralWeight σ R _ _).mp v.property z', map_smul]
      rw [hzψ]
  apply LinearMap.finrank_le_finrank_of_injective (f := E)
  intro v w h
  apply Subtype.ext
  have he := congrArg (fun x : centralWeight σ R ψ => σ g⁻¹ x.val) h
  change (σ g⁻¹ * σ g) v.val = (σ g⁻¹ * σ g) w.val at he
  rwa [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he

section Field

variable {K : Type*} [Field K] [Finite K]
variable (e : Subgroup.center R ≃* Multiplicative K)

private def fieldScaledChar (χ : Subgroup.center R →* ℂˣ) (u : Kˣ) :
    Subgroup.center R →* ℂˣ where
  toFun z := χ (e.symm (Multiplicative.ofAdd ((u : K) * (e z).toAdd)))
  map_one' := by rw [map_one, toAdd_one, mul_zero, ofAdd_zero,
    map_one, map_one]
  map_mul' z t := by rw [map_mul e, toAdd_mul, mul_add,
    ofAdd_add, map_mul, map_mul]

private theorem fieldScaledChar_ne (χ : Subgroup.center R →* ℂˣ) (hχ : χ ≠ 1) (u : Kˣ) :
    fieldScaledChar R e χ u ≠ 1 := by
  intro h
  apply hχ
  apply MonoidHom.ext
  intro z
  have hu : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 :=
    congrArg (fun a : Kˣ => (a : K)) (mul_inv_cancel u)
  have hz := DFunLike.congr_fun h
    (e.symm (Multiplicative.ofAdd (((u⁻¹ : Kˣ) : K) * (e z).toAdd)))
  change χ (e.symm (Multiplicative.ofAdd ((u : K) *
    (e (e.symm (Multiplicative.ofAdd (((u⁻¹ : Kˣ) : K) * (e z).toAdd)))).toAdd))) = 1 at hz
  rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, ← mul_assoc, hu, one_mul,
    ofAdd_toAdd, MulEquiv.symm_apply_apply] at hz
  exact hz

private theorem fieldScaledChar_injective (χ : Subgroup.center R →* ℂˣ) (hχ : χ ≠ 1) :
    Function.Injective (fieldScaledChar R e χ) := by
  intro u v hv
  by_contra hne
  have hsub : (u : K) - (v : K) ≠ 0 := sub_ne_zero.mpr fun h => hne (Units.ext h)
  apply hχ
  apply MonoidHom.ext
  intro z
  let t : K := ((u : K) - (v : K))⁻¹ * (e z).toAdd
  have ht : (u : K)*t = (v : K)*t + (e z).toAdd := by
    rw [← sub_eq_iff_eq_add', ← sub_mul]
    simp [t, ← mul_assoc, hsub]
  have he := DFunLike.congr_fun hv (e.symm (Multiplicative.ofAdd t))
  change χ (e.symm (Multiplicative.ofAdd ((u : K) *
    (e (e.symm (Multiplicative.ofAdd t))).toAdd))) =
    χ (e.symm (Multiplicative.ofAdd ((v : K) *
      (e (e.symm (Multiplicative.ofAdd t))).toAdd))) at he
  simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd] at he
  rw [ht, ofAdd_add, map_mul, map_mul, ofAdd_toAdd,
    MulEquiv.symm_apply_apply] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

private theorem fieldScaledChar_transitive (χ ψ : Subgroup.center R →* ℂˣ)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) : ∃ u : Kˣ, fieldScaledChar R e χ u = ψ := by
  classical
  let C := Subgroup.center R →* ℂˣ
  let D := {χ : C // χ ≠ 1}
  letI : Finite C := Finite.of_equiv _ ((CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Subgroup.center R) ℂ).some.toEquiv).symm
  letI : Fintype D := Fintype.ofFinite D
  letI : Fintype Kˣ := Fintype.ofFinite Kˣ
  let F : Kˣ → D := fun u => ⟨fieldScaledChar R e χ u, fieldScaledChar_ne R e χ hχ u⟩
  letI : Fintype C := Fintype.ofFinite C
  have hcOne : Fintype.card {c : C // c = 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, rfl⟩, fun c => Subtype.ext c.property⟩
  have hcCard : Fintype.card C = Nat.card K := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Subgroup.center R →* ℂˣ) = Nat.card K
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_congr e.toEquiv
  have hcard : Fintype.card Kˣ = Fintype.card D := by
    rw [← Nat.card_eq_fintype_card (α := Kˣ), Nat.card_units]
    change Nat.card K - 1 = Fintype.card {c : C // ¬ c = 1}
    rw [Fintype.card_subtype_compl (fun c : C => c = 1), hcOne, hcCard]
  obtain ⟨u, hu⟩ := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨fun u v h => fieldScaledChar_injective R e χ hχ (congrArg Subtype.val h), hcard⟩).surjective
    (⟨ψ, hψ⟩ : D)
  exact ⟨u, congrArg Subtype.val hu⟩

/-- The actual point-radical restriction has one common positive multiplicity
for every nontrivial central weight. Each such weight is itself a sum of
irreducibles of degree `q^m`. -/
theorem odd_psu_radical_weight_data {q m : ℕ}
    (hcard : Nat.card R = q ^ (1 + 2*m)) (hZ : Nat.card (Subgroup.center R) = q)
    (hcomm : ∀ x ∉ Subgroup.center R, ∀ z : Subgroup.center R, ∃ y : R, ⁅y,x⁆ = z.val)
    (hscale : ∀ u : Kˣ, ∃ g : G, ∀ z : Subgroup.center R,
      g⁻¹ * ((z : R) : G) * g =
        (((e.symm (Multiplicative.ofAdd ((u : K) * (e z).toAdd))) : R) : G))
    (hn : ∃ z : Subgroup.center R, σ ((z : R) : G) ≠ 1) :
    (q-1)*q^m ≤ finrank ℂ V ∧
      ∃ b : ℕ, 0 < b ∧ q^m ∣ b ∧
        finrank ℂ V = finrank ℂ (invariants ((σ.comp R.subtype).comp (Subgroup.center R).subtype))
          + (q-1)*b := by
  classical
  let C := Subgroup.center R →* ℂˣ
  letI : Finite C := Finite.of_equiv _ ((CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Subgroup.center R) ℂ).some.toEquiv).symm
  letI : Fintype C := Fintype.ofFinite C
  let W := centralWeight σ R
  have hI : DirectSum.IsInternal W :=
    CFSG.FeitThompson.Representation.directSum_characterSpace (centralRootRep σ R)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hb₀ : W 1 = invariants ((σ.comp R.subtype).comp (Subgroup.center R).subtype) := by
    ext v
    change v ∈ centralWeight σ R 1 ↔ ∀ z : Subgroup.center R, σ ((z : R) : G) v = v
    simp only [mem_centralWeight, MonoidHom.one_apply, Units.val_one, one_smul]
  obtain ⟨z, hz⟩ := hn
  obtain ⟨χ, hχ, hW⟩ : ∃ χ : C, χ ≠ 1 ∧ W χ ≠ ⊥ := by
    by_contra! h
    have hle : (⨆ η : C, W η) ≤ LinearMap.ker (σ ((z : R) : G) - 1) := by
      refine iSup_le fun η v hv => ?_
      by_cases hη : η = 1
      · rw [hη, hb₀] at hv
        change σ ((z : R) : G) v - v = 0
        exact sub_eq_zero.mpr (hv z)
      · rw [h η hη] at hv
        have hv0 : v = 0 := hv
        simp [hv0]
    rw [hI.submodule_iSup_eq_top] at hle
    apply hz
    apply LinearMap.ext
    intro v
    change σ ((z : R) : G) v = v
    exact sub_eq_zero.mp (hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))
  let b := finrank ℂ (W χ)
  have hb : 0 < b := by
    exact Nat.pos_of_ne_zero (fun h0 => hW (Submodule.finrank_eq_zero.mp h0))
  have hd := centralWeight_finrank_dvd σ R hcard hZ hcomm hχ
  have hu (ψ : C) (hψ : ψ ≠ 1) : finrank ℂ (W ψ) = b := by
    have hle (a c : C) (ha : a ≠ 1) (hc : c ≠ 1) :
        finrank ℂ (W a) ≤ finrank ℂ (W c) := by
      obtain ⟨u, hu⟩ := fieldScaledChar_transitive R e a c ha hc
      obtain ⟨g, hg⟩ := hscale u
      refine centralWeight_finrank_le_of_conj σ R a c g fun z => ⟨_, hg z, ?_⟩
      exact DFunLike.congr_fun hu z
    exact le_antisymm (hle ψ χ hψ hχ) (hle χ ψ hχ hψ)
  have hsum : (∑ ψ : C, finrank ℂ (W ψ)) = finrank ℂ V := by
    have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hI).finrank_eq
    rwa [Module.finrank_directSum] at he
  have hh : ∑ ψ ∈ (Finset.univ : Finset C).erase 1, finrank ℂ (W ψ) = (q-1)*b := by
    rw [Finset.sum_congr rfl (fun ψ hψ => hu ψ (Finset.mem_erase.mp hψ).1),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    change (Nat.card (Subgroup.center R →* ℂˣ) - 1) * b = _
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hZ]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : C)), hh, hb₀, add_comm] at hsum
  have hle : (q-1)*b ≤ finrank ℂ V := by
    rw [← hsum]
    omega
  exact ⟨(Nat.mul_le_mul_left (q-1) (Nat.le_of_dvd hb hd)).trans hle, b, hb, hd, hsum.symm⟩

end Field

/-- Odd dimension over an odd field, or failure of divisibility by the
nonlinear degree, forces the central root subgroup to have a fixed vector. -/
theorem odd_psu_center_invariants_ne_bot_of_weight_data {q m b : ℕ}
    (hb : q^m ∣ b)
    (hd : finrank ℂ V =
      finrank ℂ (invariants ((σ.comp R.subtype).comp (Subgroup.center R).subtype))
        + (q-1)*b)
    (h : (Odd q ∧ Odd (finrank ℂ V)) ∨ ¬ q^m ∣ finrank ℂ V) :
    invariants ((σ.comp R.subtype).comp (Subgroup.center R).subtype) ≠ ⊥ := by
  intro hbot
  rw [hbot, finrank_bot, zero_add] at hd
  rcases h with ⟨hq, hdOdd⟩ | hnd
  · obtain ⟨k, hk⟩ := hq
    have he : q-1 = 2*k := by omega
    apply (Nat.not_even_iff_odd.mpr hdOdd)
    rw [hd, he, mul_assoc, even_iff_two_dvd]
    exact dvd_mul_right 2 (k*b)
  · apply hnd
    rw [hd, mul_comm]
    exact hb.trans (dvd_mul_right _ _)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
