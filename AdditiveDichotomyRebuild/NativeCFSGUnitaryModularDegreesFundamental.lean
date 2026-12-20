import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegreesAlgClosed
import CFSG.LieType.SpecialLinear.ExteriorModel.Fundamental
import CFSG.LieType.SpecialLinear.ExteriorModel.Reversal

/-! Literal natural and contragredient actions for the two fundamental
digits in CFSG's binary model.  The equivalences reuse CFSG's actual
quotient-model and single-exterior-factor coordinate equivalences. -/
namespace AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
open Matrix Module
open CFSG.LieType.SpecialLinear.ExteriorModel
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

private def modelCoordinates (ε : Fin 1 → Finset (Fin n))
    (hc : ∀ r, (ε r).card ≤ 1) (e : BIdx ε ≃ Fin n) :
    BModel k ε ≃ₗ[k] (Fin n → k) :=
  (bModelEquivOfCardLeOne (k := k) ε hc).trans (LinearEquiv.piCongrLeft' k (fun _ => k) e)

private theorem modelCoordinates_intertwines (ε : Fin 1 → Finset (Fin n))
    (hc : ∀ r, (ε r).card ≤ 1) (e : BIdx ε ≃ Fin n)
    (h : Fin 1 → SpecialLinearGroup (Fin n) k) (M : Matrix (Fin n) (Fin n) k)
    (hM : ∀ i j, bMat ε (fun r => (h r : Matrix (Fin n) (Fin n) k)) (e.symm i) (e.symm j) = M i j)
    (x : BModel k ε) :
    modelCoordinates (k := k) ε hc e (bRep ε h x) = M *ᵥ modelCoordinates (k := k) ε hc e x := by
  classical
  ext i
  change bModelEquivOfCardLeOne (k := k) ε hc (bRep ε h x) (e.symm i) = _
  rw [bModelEquivOfCardLeOne_bRep]
  change (∑ j : BIdx ε, bMat ε (fun r => (h r : Matrix (Fin n) (Fin n) k))
      (e.symm i) j * bModelEquivOfCardLeOne (k := k) ε hc x j) =
    ∑ j : Fin n, M i j * bModelEquivOfCardLeOne (k := k) ε hc x (e.symm j)
  rw [← e.symm.sum_comp (fun j => bMat ε (fun r => (h r : Matrix (Fin n) (Fin n) k))
    (e.symm i) j * bModelEquivOfCardLeOne (k := k) ε hc x j)]
  exact Finset.sum_congr rfl fun j _ => by rw [hM i j]

private def singleIndex (j : Fin n) :
    BIdx (fun _ : Fin 1 => ({j} : Finset (Fin n))) ≃ Set.powersetCard (Fin n) j :=
  bIdxEquivSingle (fun _ : Fin 1 => {j}) 0 j rfl
    (fun _r hr => False.elim (hr (Subsingleton.elim _ _)))

omit [CharP k 2] in
private theorem singleIndex_bMat (j : Fin n) (H : Fin 1 → Matrix (Fin n) (Fin n) k)
    (s t : BIdx (fun _ : Fin 1 => ({j} : Finset (Fin n)))) :
    bMat (fun _ : Fin 1 => {j}) H s t = minor (H 0) (singleIndex j s) (singleIndex j t) :=
  bMat_apply_of_single _ 0 j rfl
    (fun _r hr => False.elim (hr (Subsingleton.elim _ _))) H s t

private def naturalIndex (hn : 2 ≤ n) :
    BIdx (fun _ : Fin 1 => ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n))) ≃ Fin n :=
  (singleIndex (⟨1, by omega⟩ : Fin n)).trans powersetCardOneEquiv

/-- CFSG's first fundamental binary model in literal natural coordinates. -/
def naturalModelEquiv (hn : 2 ≤ n) :
    BModel k (fun _ : Fin 1 => ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n))) ≃ₗ[k]
      (Fin n → k) := modelCoordinates (k := k) _ (by intro r; simp) (naturalIndex hn)

theorem naturalModelEquiv_bRep (hn : 2 ≤ n)
    (h : Fin 1 → SpecialLinearGroup (Fin n) k)
    (x : BModel k (fun _ : Fin 1 => ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n)))) :
    naturalModelEquiv (k := k) hn (bRep _ h x) = (h 0 : Matrix (Fin n) (Fin n) k) *ᵥ naturalModelEquiv (k := k) hn x := by
  refine modelCoordinates_intertwines _ (by intro r; simp) (naturalIndex hn) h _ ?_ x
  intro i j
  rw [singleIndex_bMat]
  simp only [naturalIndex, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
    minor_powersetCardOneEquiv_symm]

theorem naturalModel_finrank (hn : 2 ≤ n) :
    finrank k (BModel k (fun _ : Fin 1 => ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n)))) = n := by
  simpa using (naturalModelEquiv (k := k) hn).finrank_eq

private def dualIndex (hn : 2 ≤ n) :
    BIdx (fun _ : Fin 1 => ({(⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n))) ≃ Fin n :=
  ((singleIndex (⟨n - 1, by omega⟩ : Fin n)).trans (complEquiv (by omega : 1 ≤ n)).symm).trans
    powersetCardOneEquiv

/-- CFSG's last fundamental binary model in literal dual coordinates. -/
def dualModelEquiv (hn : 2 ≤ n) :
    BModel k (fun _ : Fin 1 => ({(⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n))) ≃ₗ[k]
      (Fin n → k) := modelCoordinates (k := k) _ (by intro r; simp) (dualIndex hn)

theorem dualModelEquiv_bRep (hn : 2 ≤ n)
    (h : Fin 1 → SpecialLinearGroup (Fin n) k)
    (x : BModel k (fun _ : Fin 1 => ({(⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)))) :
    dualModelEquiv (k := k) hn (bRep _ h x) =
      ((h 0 : Matrix (Fin n) (Fin n) k)⁻¹)ᵀ *ᵥ dualModelEquiv (k := k) hn x := by
  refine modelCoordinates_intertwines _ (by intro r; simp) (dualIndex hn) h _ ?_ x
  intro i j
  rw [singleIndex_bMat]
  simp only [dualIndex, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  let A : Matrix (Fin n) (Fin n) k := h 0
  have hdet : A.det = 1 := (h 0).property
  have hdetD : ((A⁻¹)ᵀ).det = 1 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, hdet]
    simp
  have hback : (((A⁻¹)ᵀ)⁻¹)ᵀ = A := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv A (by rw [hdet]; exact isUnit_one)]
  have hm := minor_inv_transpose_compl (CharP.cast_eq_zero k 2) ((A⁻¹)ᵀ) hdetD
    (by omega : 1 ≤ n) (powersetCardOneEquiv.symm i) (powersetCardOneEquiv.symm j)
  rw [hback, minor_powersetCardOneEquiv_symm] at hm
  exact hm

theorem dualModel_finrank (hn : 2 ≤ n) :
    finrank k (BModel k (fun _ : Fin 1 => ({(⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)))) = n := by
  simpa using (dualModelEquiv (k := k) hn).finrank_eq

variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [CharP k 2] in
theorem suTwist_zero_matrix (φ : F →+* k) (g : StandardSU F n) :
    (suTwist φ 1 n g 0 : Matrix (Fin n) (Fin n) k) =
      (SUExtras.mat (unitaryInvolution F 2 1) n g).map φ := by
  rw [coe_suTwist_apply]
  ext i j
  simp only [Matrix.map_apply, suFrob_apply, Fin.val_zero, pow_zero, pow_one]

theorem naturalModelEquiv_suRep (hn : 2 ≤ n)
    (φ : F →+* k) (g : StandardSU F n)
    (x : BModel k (fun _ : Fin 1 => ({(⟨1, by omega⟩ : Fin n)} : Finset (Fin n)))) :
    naturalModelEquiv (k := k) hn (suRep φ n _ g x) =
      (SUExtras.mat (unitaryInvolution F 2 1) n g).map φ *ᵥ naturalModelEquiv (k := k) hn x := by
  change naturalModelEquiv (k := k) hn (bRep _ (suTwist φ 1 n g) x) = _
  rw [naturalModelEquiv_bRep, suTwist_zero_matrix]

theorem dualModelEquiv_suRep (hn : 2 ≤ n)
    (φ : F →+* k) (g : StandardSU F n)
    (x : BModel k (fun _ : Fin 1 => ({(⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)))) :
    dualModelEquiv (k := k) hn (suRep φ n _ g x) =
      (((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)⁻¹)ᵀ *ᵥ dualModelEquiv (k := k) hn x := by
  change dualModelEquiv (k := k) hn (bRep _ (suTwist φ 1 n g) x) = _
  rw [dualModelEquiv_bRep, suTwist_zero_matrix]

variable [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]

/-- An original nontrivial low-dimensional irreducible is literally natural
or contragredient, for an internally constructed scalar embedding. -/
theorem algClosed_low_dimension_natural_or_dual
    (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) [Representation.IsIrreducible ρ]
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : Module.finrank k V < n.choose 2) :
    ∃ φ : F →+* k,
      (∃ E : V ≃ₗ[k] (Fin n → k), ∀ (g : StandardSU F n) (v : V),
        E (ρ g v) = (SUExtras.mat (unitaryInvolution F 2 1) n g).map φ *ᵥ E v) ∨
      (∃ E : V ≃ₗ[k] (Fin n → k), ∀ (g : StandardSU F n) (v : V),
        E (ρ g v) = (((SUExtras.mat (unitaryInvolution F 2 1) n g).map φ)⁻¹)ᵀ *ᵥ E v) := by
  obtain ⟨φ, S, hS, β, hβ⟩ := algClosed_low_dimension_digit_classification hF hn ρ hnt hd
  refine ⟨φ, ?_⟩
  rcases hS with hS | hS
  · subst S
    left
    refine ⟨β.trans (naturalModelEquiv (k := k) (by omega)), ?_⟩
    intro g v
    change naturalModelEquiv (k := k) (by omega) (β (ρ g v)) = _
    rw [hβ]
    exact naturalModelEquiv_suRep (by omega) φ g (β v)
  · subst S
    right
    refine ⟨β.trans (dualModelEquiv (k := k) (by omega)), ?_⟩
    intro g v
    change dualModelEquiv (k := k) (by omega) (β (ρ g v)) = _
    rw [hβ]
    exact dualModelEquiv_suRep (by omega) φ g (β v)

/-- There is no nontrivial irreducible degree strictly between n and the
second binomial coefficient. -/
theorem algClosed_low_dimension_finrank_eq_n
    (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation k (StandardSU F n) V) [Representation.IsIrreducible ρ]
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : finrank k V < n.choose 2) : finrank k V = n := by
  obtain ⟨_, h | h⟩ := algClosed_low_dimension_natural_or_dual hF hn ρ hnt hd
  · obtain ⟨E, _⟩ := h
    simpa using E.finrank_eq
  · obtain ⟨E, _⟩ := h
    simpa using E.finrank_eq

end
end AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
