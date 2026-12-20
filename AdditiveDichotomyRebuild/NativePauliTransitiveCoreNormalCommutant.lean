import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimeNormal
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinearDegreeTwo

/-! The physical rank-two involution and transitivity also control the
endomorphism field of every irreducible normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.LocalAnalysis.ComponentInitial
open CFSG.QuasithinUnique.Setup.Offender

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V
local notation "GLₗ" => (V ≃ₗ[ZMod 2] V)

/-- Normality makes the ambient action semilinear over the endomorphism
field. The rank-two involution and odd half-dimension force binary scalars. -/
theorem normal_commutant_binary_of_rank_two {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hd : 2 < d) (hodd : Odd d)
    (hV : finrank (ZMod 2) V = 2*d)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hirr : ∀ W : Submodule (ZMod 2) V, OrbitStable T W → W = ⊥ ∨ W = ⊤)
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2) :
    (∀ f : End₂, (∀ t ∈ T, ∀ v, f (t.val v) = t.val (f v)) →
      ∃ a : ZMod 2, ∀ v, f v = a • v) ∧
    Submodule.span (ZMod 2) (Set.range (fun t : T => t.val.val)) = ⊤ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V
  let X := T.map e.toMonoidHom
  have hX : IsIrrAct X := fun W hW => hirr W (fun t ht v hv => hW (e t) ⟨t,ht,rfl⟩ v hv)
  obtain ⟨F, _, _, _, _, _, hcomm, hfin, hspan, hsem⟩ :=
    finite_irreducible_endomorphism_field_core X hX
  let : FiniteDimensional F V := hfin
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have hnorm : U ≤ Subgroup.normalizer (T : Set GL₂) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hTU).mp hTn
  have hs (x : GL₂) (hx : x ∈ U) : ∃ σ : F ≃+* F, ∀ (c : F) (v : V),
      x.val (c • v) = σ c • x.val v := by
    have hx' : e x ∈ Subgroup.normalizer (X : Set GLₗ) := by
      change e x ∈ Subgroup.normalizer (T.map e.toMonoidHom)
      rw [← Subgroup.map_normalizer_eq_of_bijective T e.bijective]
      exact ⟨x, hnorm hx, rfl⟩
    obtain ⟨σ, hσ⟩ := hsem (e x) hx'
    exact ⟨σ.toRingEquiv, hσ⟩
  obtain ⟨σ, hσ⟩ := hs g hg
  have hi : Function.Involutive (e g) := by
    intro v
    have h := congrArg (fun a : GL₂ => a.val v) hg₂
    rw [pow_two] at h
    exact h
  have hdvd := (extension_degree_dvd_two_of_rank_two (e g) hi σ hσ hd hV hr).2
  have hOne : finrank (ZMod 2) F = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact h
    · exfalso
      exact hodd.not_two_dvd_nat (two_dvd_half_of_quadratic_semilinear B hB hnd h U hU htrans hs
        (by omega) hV)
  have hsurj := ((Algebra.finrank_eq_one_iff_bijective_algebraMap (F := ZMod 2) (E := F)).mp hOne).2
  constructor
  · intro f hf
    obtain ⟨c, hc⟩ := (hcomm f).mp (by rintro _ ⟨t,ht,rfl⟩ v; exact hf t ht v)
    obtain ⟨a, rfl⟩ := hsurj c
    exact ⟨a, fun v => (hc v).trans (algebraMap_smul F a v)⟩
  · have he : Set.range (fun t : T => t.val.val) = Set.range (toEnd X) := by
      ext f
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨⟨e t.val, ⟨t.val,t.property,rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, ⟨t,ht,rfl⟩⟩, rfl⟩
        exact ⟨⟨t,ht⟩, rfl⟩
    rw [he, Submodule.eq_top_iff']
    intro f
    apply (hspan f).mpr
    intro c v
    obtain ⟨a, rfl⟩ := hsurj c
    rw [algebraMap_smul, algebraMap_smul, map_smul]

/-- The centralizer of an irreducible normal subgroup is trivial in the
full binary linear group. -/
theorem normal_centralizer_eq_bot_of_rank_two {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {d : ℕ} (hd : 2 < d) (hodd : Odd d)
    (hV : finrank (ZMod 2) V = 2*d)
    {U T : Subgroup GL₂} (hTU : T ≤ U) (hTn : (T.subgroupOf U).Normal)
    (hirr : ∀ W : Submodule (ZMod 2) V, OrbitStable T W → W = ⊥ ∨ W = ⊤)
    (hU : U ≤ bilinIsometryGroup B)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g ∈ U, (g : End₂) x = y)
    (g : GL₂) (hg : g ∈ U) (hg₂ : g^2 = 1)
    (hr : finrank (ZMod 2) (g.val - LinearMap.id).range = 2) :
    Subgroup.centralizer (T : Set GL₂) = ⊥ := by
  have hcomm := (normal_commutant_binary_of_rank_two hB hnd hd hodd hV hTU hTn hirr hU htrans g hg hg₂ hr).1
  apply eq_bot_iff.mpr
  intro a ha
  obtain ⟨k, hk⟩ := hcomm a.val (fun t ht v =>
    congrArg (fun b : GL₂ => b.val v) ((Subgroup.mem_centralizer_iff.mp ha) t ht).symm)
  have h01 : k = 0 ∨ k = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) k
  rcases h01 with h0 | h1
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have hf : a.val v = a.val 0 := by rw [hk v, h0, zero_smul, map_zero]
    exact (hv (a.toLinearEquiv.injective hf)).elim
  · change a = 1
    apply Units.ext
    ext v
    change a.val v = v
    rw [hk v, h1, one_smul]

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
