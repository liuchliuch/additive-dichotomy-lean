import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherRadical
import CFSG.LieType.Steinberg.CentralExt.SUOddFieldThreeLevi
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherNormShell

/-! The Levi on a hyperbolic line realizes every nonzero norm on the root. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.LieType.Universal.Unitary CFSG.LieType.Universal.Unitary.SUExtras
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open CFSG.LieType.BorelTits
open CFSG.LocalAnalysis.ComponentInitial Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2100000

variable {F : Type} [Field F] {σ : F ≃+* F} {n : ℕ}

private def pairDiag (i : Fin n) (a : Fˣ) (k : Fin n) : Fˣ :=
  (if k = i then a else 1) *
    (if k = Fin.rev i then (Units.map σ.toRingHom.toMonoidHom a)⁻¹ else 1)

private theorem pairDiag_product (i : Fin n) (a : Fˣ) :
    (∏ k, (pairDiag (σ := σ) i a k : F)) = a * (σ a)⁻¹ := by
  change (∏ k, ((if k = i then a else 1) *
    (if k = Fin.rev i then (Units.map σ.toRingHom.toMonoidHom a)⁻¹ else 1) : Fˣ).val) = _
  simp only [Units.val_mul, ← Finset.prod_mul_distrib]
  have h₁ (k : Fin n) : ((if k = i then a else 1 : Fˣ) : F) =
      (if k = i then (a : F) else 1) := by split_ifs <;> rfl
  have h₂ (k : Fin n) :
      ((if k = Fin.rev i then (Units.map σ.toRingHom.toMonoidHom a)⁻¹ else 1 : Fˣ) : F) =
        (if k = Fin.rev i then (σ a)⁻¹ else 1) := by split_ifs <;> simp
  simp only [h₁,h₂,Finset.prod_mul_distrib,Fintype.prod_ite_eq']

private theorem pairDiag_isometry (hσ : ∀ x, σ (σ x) = x) (i : Fin n)
    (hi : i ≠ Fin.rev i) (a : Fˣ) (k : Fin n) :
    σ (pairDiag (σ := σ) i a k : F) * pairDiag (σ := σ) i a (Fin.rev k) = 1 := by
  have ha : σ (a : F) ≠ 0 := fun h => a.ne_zero (σ.injective (by simpa using h))
  by_cases h0 : k = i
  · subst k
    simp [pairDiag, hi, Ne.symm hi, mul_inv_cancel₀ ha]
  · by_cases h1 : k = Fin.rev i
    · subst k
      simp [pairDiag, hi, Ne.symm hi, map_inv₀, hσ, inv_mul_cancel₀ a.ne_zero]
    · have hk0 : Fin.rev k ≠ i := fun h => h1 (by simpa using congrArg Fin.rev h)
      have hk1 : Fin.rev k ≠ Fin.rev i := fun h => h0 (Fin.rev_injective h)
      simp [pairDiag, h0, h1, hk0, hk1]

variable {m : ℕ} (hσ : ∀ x, σ (σ x) = x)

include hσ in
private theorem exists_leviEigenvalue (hm : 2 ≤ m) (a : Fˣ) :
    ∃ g : SU σ (m+2), g ∈ levi σ ∧
      mat σ (m+2) g *ᵥ e0 = (a : F) • e0 := by
  let j : Fin (m+2) := ⟨1, by omega⟩
  have hj0 : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  have hjl : j ≠ Fin.last (m+1) := by
    intro h
    have he := congrArg Fin.val h
    simp [j] at he
    omega
  have hj : j ≠ Fin.rev j := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_rev, j] at he
    omega
  have hjr0 : (0 : Fin (m+2)) ≠ Fin.rev j := fun h => hjl (by
    simpa using (congrArg Fin.rev h).symm)
  have hjrl : Fin.last (m+1) ≠ Fin.rev j := fun h => hj0 (by
    simpa using (congrArg Fin.rev h).symm)
  let u : Fin (m+2) → Fˣ := fun k =>
    pairDiag (σ := σ) 0 a k * pairDiag (σ := σ) j a⁻¹ k
  have hu : IsUnitaryDiag σ u := by
    refine ⟨fun k => ?_, ?_⟩
    · have hA := pairDiag_isometry hσ 0 (by simpa using zero_ne_last (m := m)) a k
      have hB := pairDiag_isometry hσ j hj a⁻¹ k
      change σ ((pairDiag (σ := σ) 0 a k : F) * pairDiag (σ := σ) j a⁻¹ k) *
        ((pairDiag (σ := σ) 0 a (Fin.rev k) : F) *
          pairDiag (σ := σ) j a⁻¹ (Fin.rev k)) = 1
      rw [map_mul, mul_mul_mul_comm, hA, hB, one_mul]
    · have ha : σ (a : F) ≠ 0 := fun h => a.ne_zero (σ.injective (by simpa using h))
      simp only [u, Units.val_mul, Finset.prod_mul_distrib, pairDiag_product,
        Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
      field_simp [ha, a.ne_zero]
  let g := diagSU hu
  have hu0 : (u 0 : F) = a := by
    simp [u, pairDiag, Fin.rev_zero, zero_ne_last, Ne.symm hj0, hjr0]
  have hul : (u (Fin.last (m+1)) : F) = (σ a)⁻¹ := by
    simp [u, pairDiag, Fin.rev_zero, Ne.symm zero_ne_last, Ne.symm hjl, hjrl]
  have hg0 : mat σ (m+2) g *ᵥ e0 = (a : F) • e0 := by
    rw [mat_diagSU]
    funext k
    rw [mulVec_diagonal]
    by_cases hk : k = 0
    · subst k
      simp [hu0,e0]
    · simp [e0,Pi.single_eq_of_ne hk]
  have hgl : mat σ (m+2) g *ᵥ eL = (σ a)⁻¹ • eL := by
    rw [mat_diagSU]
    funext k
    rw [mulVec_diagonal]
    by_cases hk : k = Fin.last (m+1)
    · subst k
      simp [hul,eL]
    · simp [eL,Pi.single_eq_of_ne hk]
  exact ⟨g, ⟨⟨a,hg0⟩,⟨(σ a)⁻¹,hgl⟩⟩, hg0⟩

/-- Conjugation by an actual special-unitary element scales the root by the norm. -/
theorem exists_levi_norm_action (hm : 2 ≤ m) (a : Fˣ) :
    ∃ g : SU σ (m+2), g ∈ levi σ ∧
      ∀ z : center0 σ hσ (m := m),
        qc σ (g*z.val*g⁻¹) = (σ a * (a : F)) * qc σ z.val := by
  obtain ⟨g,hg,he⟩ := exists_leviEigenvalue hσ hm a
  exact ⟨g,hg,fun z => qc_conj hg he z.2.1⟩

section FixedField

variable {p f : ℕ} (h : UnitaryFieldData p f F)

local notation "K" => h.fixedField
local notation "τ" => @unitaryInvolution F inferInstance h.finite p f inferInstance inferInstance

/-- Express the trace-zero line using a nonzero trace-zero vector as basis. -/
def traceZeroEquivFixed [Fact p.Prime] [CharP F p]
    (ζ : traceZero τ) (hζ : (ζ : F) ≠ 0) :
    traceZero τ ≃+ K where
  toFun c := ⟨(c : F) / ζ, by
    have hc := (mem_traceZero _).mp c.property
    have hz := (mem_traceZero _).mp ζ.property
    change h.bar ((c : F) / ζ) = _
    have hbar (x : F) : h.bar x = τ x := by rw [h.bar_apply,unitaryInvolution_apply]
    rw [hbar, map_div₀, show τ c = -c by linear_combination hc,
      show τ ζ = -ζ by linear_combination hz, neg_div_neg_eq,RingHom.id_apply]⟩
  invFun c := ⟨(c : F)*ζ, by
    have hc : τ (c : F) = c := by
      have hc := c.property
      change h.bar (c : F) = c at hc
      simpa only [h.bar_apply,unitaryInvolution_apply] using hc
    have hz := (mem_traceZero _).mp ζ.property
    rw [mem_traceZero, map_mul,hc]
    linear_combination (c : F)*hz⟩
  left_inv c := Subtype.ext (div_mul_cancel₀ _ hζ)
  right_inv c := Subtype.ext (mul_div_cancel_right₀ _ hζ)
  map_add' c c' := Subtype.ext (add_div _ _ _)

/-- Every nonzero fixed-field scalar occurs in the actual Levi action. -/
theorem exists_levi_fixedField_action [Fact p.Prime] [CharP F p]
    (hbar : ∀ x, τ (τ x) = x)
    (hm : 2 ≤ m) (u : Kˣ) :
    ∃ g : SU τ (m+2), g ∈ levi _ ∧
      ∀ z : center0 _ hbar (m := m), qc _ (g*z.val*g⁻¹) = (u : K).val * qc _ z.val := by
  obtain ⟨a,ha⟩ := h.card_ker_normUnits_and_surjective.2 u
  have hnorm : τ (a : F) * a = (u : K).val := by
    have he := congrArg (fun x : Kˣ => (x.val : F)) ha
    change (a : F) * τ a = _ at he
    rwa [mul_comm] at he
  obtain ⟨g,hg,hc⟩ := exists_levi_norm_action hbar hm a
  exact ⟨g,hg,fun z => hnorm ▸ hc z⟩

end FixedField
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
