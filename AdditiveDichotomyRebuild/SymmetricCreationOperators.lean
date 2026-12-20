import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Actual creation operators on symmetric ordered-word sectors

Creation is the normalized sum over deleted slots in the *same* Euclidean
ordered-word space as annihilation. Symmetry, Hilbert adjointness, and the
mixed canonical commutation relation are derived from this formula.
-/
namespace AdditiveDichotomyRebuild.SymmetricCreationOperators
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutation induced after deleting corresponding positions. -/
def deletePermutation {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv i).trans
    ((σ.subtypeEquiv (fun k => by simp only [ne_eq, σ.injective.eq_iff])).trans
      (finSuccAboveEquiv (σ i)).symm)

theorem deletePermutation_spec {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) :
    (σ i).succAbove (deletePermutation σ i k) = σ (i.succAbove k) := by
  have h := (finSuccAboveEquiv (σ i)).apply_symm_apply
    (σ.subtypeEquiv (fun k => by simp only [ne_eq, σ.injective.eq_iff])
      (finSuccAboveEquiv i k))
  exact congrArg Subtype.val h

theorem symmetric_removeNth_permute {n : ℕ} (x : TensorHilbert n α)
    (hx : IsSymmetric x) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → α) (i : Fin (n + 1)) :
    x (i.removeNth (w ∘ σ)) = x ((σ i).removeNth w) := by
  have he : i.removeNth (w ∘ σ) = (σ i).removeNth w ∘ deletePermutation σ i := by
    funext k
    simp only [Fin.removeNth, Function.comp_apply, deletePermutation_spec]
  rw [he, hx]

/-- An insertion permutation, sending the inserted position to the last slot. -/
def insertionPermutation {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i).trans (finSuccEquiv' (Fin.last n)).symm

theorem insertNth_eq_snoc_permute {n : ℕ} (i : Fin (n + 1)) (j : α)
    (w : Fin n → α) :
    i.insertNth j w = Fin.snoc w j ∘ insertionPermutation i := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
  · simp [insertionPermutation, Function.comp_def]
  · simp [insertionPermutation, Function.comp_def, finSuccEquiv'_succAbove]

theorem symmetric_insertNth {n : ℕ} (y : TensorHilbert (n + 1) α)
    (hy : IsSymmetric y) (i : Fin (n + 1)) (j : α) (w : Fin n → α) :
    y (i.insertNth j w) = y (Fin.snoc w j) := by
  rw [insertNth_eq_snoc_permute, hy]

/-- Explicit normalized creator in ordered-word coordinates. -/
def create (n : ℕ) (j : α) : TensorHilbert n α →ₗ[ℂ] TensorHilbert (n + 1) α where
  toFun x := WithLp.toLp 2 (fun w =>
    (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ * ∑ i : Fin (n + 1),
      if w i = j then x (i.removeNth w) else 0)
  map_add' x y := by
    ext w
    change (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
      (∑ i : Fin (n + 1), if w i = j then x (i.removeNth w) + y (i.removeNth w) else 0) =
      (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ * (∑ i : Fin (n + 1), if w i = j then x (i.removeNth w) else 0) +
      (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ * (∑ i : Fin (n + 1), if w i = j then y (i.removeNth w) else 0)
    simp only [ite_add_zero, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    ext w
    change (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
      (∑ i : Fin (n + 1), if w i = j then c * x (i.removeNth w) else 0) =
      c * ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
        (∑ i : Fin (n + 1), if w i = j then x (i.removeNth w) else 0))
    simp only [← mul_ite_zero, ← Finset.mul_sum]
    ring

@[simp] theorem create_apply (n : ℕ) (j : α) (x : TensorHilbert n α)
    (w : Fin (n + 1) → α) :
    create n j x w = (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
      ∑ i : Fin (n + 1), if w i = j then x (i.removeNth w) else 0 := rfl

theorem create_symmetric (n : ℕ) (j : α) (x : TensorHilbert n α)
    (hx : IsSymmetric x) : IsSymmetric (create n j x) := by
  intro σ w
  simp only [create_apply, Function.comp_apply, symmetric_removeNth_permute x hx]
  congr 1
  exact Equiv.sum_comp σ (fun i => if w i = j then x (i.removeNth w) else 0)

def symmetricCreation (n : ℕ) (j : α) :
    symmetricSector (α := α) n →ₗ[ℂ] symmetricSector (α := α) (n + 1) where
  toFun x := ⟨create n j x.val, create_symmetric n j x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact (create n j).map_add _ _
  map_smul' c x := by apply Subtype.ext; exact (create n j).map_smul c _

/-- A finite word sum may be decomposed at any chosen position. -/
theorem sum_insertNth (n : ℕ) (i : Fin (n + 1)) (F : (Fin (n + 1) → α) → ℂ) :
    (∑ j : α, ∑ w : Fin n → α, F (i.insertNth j w)) = ∑ v, F v := by
  have h := (Fin.insertNthEquiv (fun _ : Fin (n + 1) => α) i).sum_comp F
  simpa only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type] using h

theorem sqrt_nat_succ_ne_zero (n : ℕ) : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < n + 1 by positivity)).ne'

theorem sqrt_nat_succ_sq (n : ℕ) :
    (Real.sqrt (n + 1 : ℝ) : ℂ) ^ 2 = (n + 1 : ℂ) := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)

/-- Adjointness is with respect to the genuine inherited Euclidean inner product. -/
theorem create_inner (n : ℕ) (j : α) (x : TensorHilbert n α)
    (y : TensorHilbert (n + 1) α) (hy : IsSymmetric y) :
    ⟪create n j x, y⟫_ℂ = ⟪x, annihilate n j y⟫_ℂ := by
  have hslot (i : Fin (n + 1)) :
      (∑ v : Fin (n + 1) → α,
        (if v i = j then (starRingEnd ℂ) (x (i.removeNth v)) else 0) * y v) =
      ∑ w : Fin n → α, (starRingEnd ℂ) (x w) * y (Fin.snoc w j) := by
    rw [← sum_insertNth n i]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    simp_rw [ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [symmetric_insertNth y hy]
  have hi {m : ℕ} (u v : TensorHilbert m α) :
      ⟪u, v⟫_ℂ = ∑ w, (starRingEnd ℂ) (u w) * v w := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [hi, hi]
  simp only [create_apply, annihilate_apply, map_mul, map_inv₀, map_sum,
    apply_ite, map_zero, Complex.conj_ofReal]

  calc
    _ = (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin (n + 1), ∑ v : Fin (n + 1) → α,
          (if v i = j then (starRingEnd ℂ) (x (i.removeNth v)) else 0) * y v := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
        ((n + 1 : ℂ) * ∑ w : Fin n → α, (starRingEnd ℂ) (x w) * y (Fin.snoc w j)) := by
      simp only [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [← sqrt_nat_succ_sq, sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (sqrt_nat_succ_ne_zero n), one_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      ring

theorem symmetricCreation_eq_adjoint (n : ℕ) (j : α) :
    symmetricCreation n j = LinearMap.adjoint (𝕜 := ℂ) (E := symmetricSector (α := α) (n + 1))
      (F := symmetricSector (α := α) n) (symmetricAnnihilator n j) := by
  apply (LinearMap.eq_adjoint_iff (𝕜 := ℂ)
    (E := symmetricSector (α := α) n) (F := symmetricSector (α := α) (n + 1)) (symmetricCreation n j) (symmetricAnnihilator n j)).mpr
  intro x y
  exact create_inner n j x.val y.val y.property

/-- Deleting a non-final slot commutes with adjoining the final letter. -/
theorem removeNth_snoc {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → α) (j : α) :
    (i.castSucc.removeNth (Fin.snoc w j : Fin (n + 2) → α) : Fin (n + 1) → α) =
      (Fin.snoc (i.removeNth w) j : Fin (n + 1) → α) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [Fin.removeNth, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
  · simp [Fin.removeNth, Fin.castSucc_succAbove_castSucc]

/-- The actual mixed CCR, proved from the coordinate sum rather than assumed.
This even holds before restriction to symmetric tensors. -/
theorem annihilate_create_commutator (n : ℕ) (j k : α) (x : TensorHilbert (n + 1) α) :
    annihilate (n + 1) j (create (n + 1) k x) =
      create n k (annihilate n j x) + (if j = k then x else 0) := by
  ext w
  simp only [WithLp.ofLp_add, Pi.add_apply, annihilate_apply, create_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (sqrt_nat_succ_ne_zero (n + 1)), one_mul,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.removeNth_last, Fin.init_snoc,
    removeNth_snoc, WithLp.ofLp_add, Pi.add_apply]
  have hcancel :
      (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin (n + 1),
          (if w i = k then (Real.sqrt (n + 1 : ℝ) : ℂ) * x (Fin.snoc (i.removeNth w) j)
           else 0) =
      ∑ i : Fin (n + 1), if w i = k then x (Fin.snoc (i.removeNth w) j) else 0 := by
    simp_rw [← mul_ite_zero, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ (sqrt_nat_succ_ne_zero n), one_mul]
  rw [hcancel]
  split_ifs <;> rfl

/-- Mixed canonical commutation on genuine symmetric sectors. -/
theorem symmetric_mixed_CCR (n : ℕ) (j k : α)
    (x : symmetricSector (α := α) (n + 1)) :
    symmetricAnnihilator (n + 1) j (symmetricCreation (n + 1) k x) =
      symmetricCreation n k (symmetricAnnihilator n j x) + (if j = k then x else 0) := by
  apply Subtype.ext
  simpa only [symmetricAnnihilator, symmetricCreation, LinearMap.coe_mk,
    AddHom.coe_mk, Submodule.coe_add, Submodule.coe_zero, apply_ite] using
    annihilate_create_commutator n j k x.val

/-- The vacuum boundary of the CCR is included explicitly. -/
theorem symmetric_vacuum_CCR (j k : α) (x : symmetricSector (α := α) 0) :
    symmetricAnnihilator 0 j (symmetricCreation 0 k x) = if j = k then x else 0 := by
  apply Subtype.ext
  ext w
  have hw : w = Fin.elim0 := Subsingleton.elim _ _
  subst w
  have hword : (0 : Fin 1).removeNth (Fin.snoc (Fin.elim0 : Fin 0 → α) j : Fin 1 → α) =
      (Fin.elim0 : Fin 0 → α) := Subsingleton.elim _ _
  have hlast : (Fin.snoc (Fin.elim0 : Fin 0 → α) j : Fin 1 → α) 0 = j := rfl
  change annihilate 0 j (create 0 k x.val) Fin.elim0 = _
  simp only [annihilate_apply, create_apply, Nat.cast_zero, zero_add, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_mul]
  change (∑ i : Fin 1, if (Fin.snoc Fin.elim0 j : Fin 1 → α) i = k then
    x.val (i.removeNth (Fin.snoc Fin.elim0 j : Fin 1 → α)) else 0) = _
  rw [Fin.sum_univ_one, hlast, hword]
  split_ifs <;> rfl

/-- Creation operators commute, by taking adjoints of the derived annihilator identity. -/
theorem symmetric_creators_commute (n : ℕ) (j k : α) :
    (symmetricCreation (n + 1) j).comp (symmetricCreation n k) =
      (symmetricCreation (n + 1) k).comp (symmetricCreation n j) := by
  have h : (symmetricAnnihilator n k).comp (symmetricAnnihilator (n + 1) j) =
      (symmetricAnnihilator n j).comp (symmetricAnnihilator (n + 1) k) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact annihilators_commute_on_symmetric n k j x.val x.property
  have ha := congrArg (LinearMap.adjoint (𝕜 := ℂ)
    (E := symmetricSector (α := α) (n + 2)) (F := symmetricSector (α := α) n)) h
  rw [LinearMap.adjoint_comp (𝕜 := ℂ) (E := symmetricSector (α := α) (n + 2))
    (F := symmetricSector (α := α) (n + 1)) (G := symmetricSector (α := α) n),
    LinearMap.adjoint_comp (𝕜 := ℂ) (E := symmetricSector (α := α) (n + 2))
    (F := symmetricSector (α := α) (n + 1)) (G := symmetricSector (α := α) n)] at ha
  simpa only [← symmetricCreation_eq_adjoint] using ha

end
end AdditiveDichotomyRebuild.SymmetricCreationOperators
