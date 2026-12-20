import AdditiveDichotomyRebuild.FiniteBinarySymplecticBasis
import CFSG.FeitThompson.Representations.ExtraspecialQuotientAlternatingForm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Stabilizers on the part moved by the central involution inject into
isotropic subspaces of the actual extraspecial commutator space. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit

open CFSG.FeitThompson FiniteBinarySymplecticBasis
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E X : Type*} [Group E] [Finite E] [MulAction E X]

omit [Finite E] in
theorem center_elem_eq_one_or_generator {z g : E}
    (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (hg : g ∈ Subgroup.center E) : g = 1 ∨ g = z := by
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz.symm ▸ hg)
  rw [← zpow_mod_orderOf, ho]
  change z ^ (a % (2 : ℤ)) = 1 ∨ z ^ (a % (2 : ℤ)) = z
  rcases (show a % (2 : ℤ) = 0 ∨ a % 2 = 1 by omega) with h | h
  · left
    rw [h, zpow_zero]
  · right
    rw [h, zpow_one]

omit [Finite E] in
/-- The actual stabilizer of a moved point has at most the order of a
maximal isotropic subspace in the extraspecial label quotient. -/
theorem stabilizer_card_le {r : ℕ}
    (h : IsExtraspecial 2 E) (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (x : X) (hx : z • x ≠ x) : Nat.card (MulAction.stabilizer E x) ≤ 2^r := by
  let H := MulAction.stabilizer E x
  have hcenter (g : E) (hg : g ∈ H) (hc : g ∈ Subgroup.center E) : g = 1 := by
    rcases center_elem_eq_one_or_generator hz ho hc with h1 | h2
    · exact h1
    · exact (hx (h2 ▸ hg)).elim
  let W : Submodule (ZMod 2) h.QuotientCenter :=
    { carrier := {v | ∃ g ∈ H, h.proj g = v}
      zero_mem' := ⟨1,H.one_mem,h.proj_one⟩
      add_mem' := by
        rintro _ _ ⟨g,hg,rfl⟩ ⟨t,ht,rfl⟩
        exact ⟨g*t,H.mul_mem hg ht,h.proj_mul _ _⟩
      smul_mem' := by
        intro a v hv
        change ∃ g ∈ H, h.proj g = a • v
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
        · rw [zero_smul]
          exact ⟨1,H.one_mem,h.proj_one⟩
        · rwa [one_smul] }
  have memW (v : h.QuotientCenter) : v ∈ W ↔ ∃ g ∈ H, h.proj g = v := Iff.rfl
  let emb (g : H) : W := ⟨h.proj g.val,(memW _).mpr ⟨g.val,g.property,rfl⟩⟩
  have hi : Function.Injective emb := by
    intro g t he
    have he' : h.proj g.val = h.proj t.val := congrArg Subtype.val he
    apply Subtype.ext
    exact inv_mul_eq_one.mp (hcenter _ (H.mul_mem (H.inv_mem g.property) t.property)
      (h.proj_eq_proj_iff.mp he'))
  let B := h.commForm hz ho
  have hBAlt : B.IsAlt := IsExtraspecial.commForm_isAlt hz ho
  have hBLeft : B.SeparatingLeft := IsExtraspecial.commForm_separatingLeft hz ho
  have hB : B.Nondegenerate := by
    refine ⟨hBLeft,fun v hv => hBLeft v (fun w => ?_)⟩
    rw [symmetric_of_alternating B hBAlt]
    exact hv w
  have hW : W ≤ B.orthogonal W := by
    intro w hw
    apply Submodule.mem_orthogonalBilin.mpr
    intro v hv
    obtain ⟨g,hg,rfl⟩ := (memW _).mp hw
    obtain ⟨t,ht,rfl⟩ := (memW _).mp hv
    have hc : (⁅t,g⁆ : E) ∈ H := H.mul_mem
      (H.mul_mem (H.mul_mem ht hg) (H.inv_mem ht)) (H.inv_mem hg)
    have he := hcenter _ hc (h.commutatorElement_mem_center t g)
    apply (IsExtraspecial.commForm_apply_proj_eq_iff hz ho).mpr
    rw [he, show (0 : ZMod 2).val = 0 by decide, pow_zero]
  have hQ : Nat.card h.QuotientCenter = 2 ^ (2*r) := by
    have he : Nat.card (E ⧸ Subgroup.center E) = Nat.card h.QuotientCenter :=
      Nat.card_congr Additive.ofMul
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center E)
    rw [he,h.card_center,hCard,pow_succ] at hc
    omega
  have hdim : Module.finrank (ZMod 2) h.QuotientCenter = 2*r := by
    have hh := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := h.QuotientCenter)
    rw [Nat.card_zmod,hQ] at hh
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hh).symm
  have hr : Module.finrank (ZMod 2) W ≤ r := by
    have hle := Submodule.finrank_mono hW
    rw [LinearMap.BilinForm.finrank_orthogonal hB, hdim] at hle
    omega
  calc
    Nat.card H ≤ Nat.card W := Nat.card_le_card_of_injective emb hi
    _ = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W),Nat.card_zmod]
    _ ≤ 2^r := Nat.pow_le_pow_right (by decide) hr

omit [Finite E] in
theorem orbit_card_dvd {r : ℕ} (h : IsExtraspecial 2 E)
    (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2)
    (x : X) (hx : z • x ≠ x) : 2^(r+1) ∣ Nat.card (MulAction.orbit E x) := by
  have hOS : Nat.card (MulAction.orbit E x) * Nat.card (MulAction.stabilizer E x) =
      Nat.card E := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup E x)
  have hdO : Nat.card (MulAction.orbit E x) ∣ 2^(2*r+1) :=
    (hOS.trans hCard) ▸ dvd_mul_right _ _
  have hdS : Nat.card (MulAction.stabilizer E x) ∣ 2^(2*r+1) :=
    (hOS.trans hCard) ▸ dvd_mul_left _ _
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdO
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdS
  have hle := stabilizer_card_le h hCard hz ho x hx
  rw [hb] at hle
  have hb' : b ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hab : a+b = 2*r+1 := by
    rw [ha,hb,hCard,← pow_add] at hOS
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hOS
  rw [ha]
  exact pow_dvd_pow 2 (by omega)

variable [Finite X]

omit [Finite E] in
/-- The moved part is a union of actual group orbits with the required
divisibility. -/
theorem moved_card_dvd {r : ℕ} (h : IsExtraspecial 2 E)
    (hCard : Nat.card E = 2 ^ (2*r+1))
    {z : E} (hz : Subgroup.zpowers z = Subgroup.center E) (ho : orderOf z = 2) :
    2^(r+1) ∣ Nat.card {x : X // z • x ≠ x} := by
  classical
  have hZ : z ∈ Subgroup.center E := hz ▸ Subgroup.mem_zpowers z
  let M : SubMulAction E X :=
    { carrier := {x | z • x ≠ x}
      smul_mem' := by
        intro g x hx
        change z • x ≠ x at hx
        change z • (g • x) ≠ g • x
        intro he
        apply hx
        have hc := ((Subgroup.mem_center_iff.mp hZ) g).symm
        rw [← mul_smul, hc, mul_smul] at he
        have he' := congrArg (fun t : X => g⁻¹ • t) he
        simpa only [smul_smul, inv_mul_cancel, inv_mul_cancel_left, one_smul] using he' }
  let Ω := Quotient (MulAction.orbitRel E M)
  let : Fintype Ω := Fintype.ofFinite _
  let (i : Ω) : Fintype (MulAction.orbit E i.out) := Fintype.ofFinite _
  have hc : Nat.card M = ∑ i : Ω, Nat.card (MulAction.orbit E i.out) :=
    calc
      _ = Nat.card (Σ i : Ω, MulAction.orbit E i.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbits E M)
      _ = Fintype.card (Σ i : Ω, MulAction.orbit E i.out) := Nat.card_eq_fintype_card
      _ = ∑ i : Ω, Fintype.card (MulAction.orbit E i.out) := Fintype.card_sigma
      _ = _ := Finset.sum_congr rfl (fun _ _ => Nat.card_eq_fintype_card.symm)
  change 2^(r+1) ∣ Nat.card M
  rw [hc]
  apply Finset.dvd_sum
  intro i _
  apply orbit_card_dvd h hCard hz ho i.out
  intro hf
  exact i.out.property (congrArg Subtype.val hf)

end
end AdditiveDichotomyRebuild.NativeExtraspecialSymplecticOrbit
