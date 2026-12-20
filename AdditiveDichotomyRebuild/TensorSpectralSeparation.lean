import Mathlib

/-!
# Spectral separation for finite tensor products

Suppose the identity label has eigenvalue one and all other local
eigenvalues lie in `[0, r]` with `0 < r < 1`. A product has eigenvalue `r`
exactly when one nonidentity label has eigenvalue `r` and all remaining
labels are the identity. For local eigenvalues in `[0, 1]`, a product has
eigenvalue one exactly when every factor does.

Given a basis of eigenvectors, the coordinate equations translate these
product bounds into support conditions on the corresponding eigenspaces.
-/

namespace AdditiveDichotomyRebuild.TensorSpectralSeparation

open scoped BigOperators

noncomputable section

abbrev LocalLabel := Fin 4
abbrev TensorLabel (n : ℕ) := Fin n → LocalLabel

def tensorEigenvalue {n : ℕ} (eigenvalues : LocalLabel → ℝ) (p : TensorLabel n) : ℝ :=
  ∏ i, eigenvalues (p i)

/-- Exactly one nonidentity local label, with the specified top eigenvalue. -/
def OneActiveAtTop {n : ℕ} (eigenvalues : LocalLabel → ℝ) (r : ℝ) (p : TensorLabel n) : Prop :=
  ∃ i : Fin n, p i ≠ 0 ∧ eigenvalues (p i) = r ∧ ∀ j, j ≠ i → p j = 0

/-- A tensor with two nonidentity factors has eigenvalue at most r² < r.
Consequently the exact r eigenspace has only one active local factor.
The width-zero case is included, with no chosen site. -/
theorem tensorEigenvalue_eq_top_iff {n : ℕ} {eigenvalues : LocalLabel → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (heigenvalues0 : eigenvalues 0 = 1)
    (heigenvalues : ∀ a, a ≠ 0 → 0 ≤ eigenvalues a ∧ eigenvalues a ≤ r) (p : TensorLabel n) :
    tensorEigenvalue eigenvalues p = r ↔ OneActiveAtTop eigenvalues r p := by
  classical
  have hnonneg (i : Fin n) : 0 ≤ eigenvalues (p i) := by
    by_cases h : p i = 0
    · simp [h, heigenvalues0]
    · exact (heigenvalues _ h).1
  have hone (i : Fin n) : eigenvalues (p i) ≤ 1 := by
    by_cases h : p i = 0
    · simp [h, heigenvalues0]
    · exact (heigenvalues _ h).2.trans hr1.le
  constructor
  · intro he
    obtain ⟨i, hi⟩ : ∃ i : Fin n, p i ≠ 0 := by
      by_contra h
      push Not at h
      have hh : tensorEigenvalue eigenvalues p = 1 := by simp [tensorEigenvalue, h, heigenvalues0]
      linarith
    have hothers (j : Fin n) (hji : j ≠ i) : p j = 0 := by
      by_contra hj
      have hp : tensorEigenvalue eigenvalues p ≤ eigenvalues (p i) * eigenvalues (p j) := by
        have h := Finset.prod_le_prod_of_subset_of_le_one₀
          (s := {i, j}) (t := Finset.univ) (f := fun k => eigenvalues (p k))
          (by simp) (fun k _ => hnonneg k) (fun k _ _ => hone k)
        simpa [tensorEigenvalue, Ne.symm hji] using h
      have hpair : eigenvalues (p i) * eigenvalues (p j) ≤ r * r :=
        mul_le_mul (heigenvalues _ hi).2 (heigenvalues _ hj).2 (hnonneg j) hr0.le
      rw [he] at hp
      nlinarith
    have hprod : tensorEigenvalue eigenvalues p = eigenvalues (p i) := by
      unfold tensorEigenvalue
      apply Finset.prod_eq_single i
      · intro j hj hji
        rw [hothers j hji, heigenvalues0]
      · simp
    exact ⟨i, hi, hprod.symm.trans he, hothers⟩
  · rintro ⟨i, hi, he, hothers⟩
    unfold tensorEigenvalue
    rw [Finset.prod_eq_single i]
    · exact he
    · intro j hj hji
      rw [hothers j hji, heigenvalues0]
    · simp

/-- The eigenvalue-one tensors use only local eigenvalue-one factors.
This is also valid when some local eigenvalues are zero. -/
theorem tensorEigenvalue_eq_one_iff {n : ℕ} {eigenvalues : LocalLabel → ℝ}
    (heigenvalues : ∀ a, 0 ≤ eigenvalues a ∧ eigenvalues a ≤ 1) (p : TensorLabel n) :
    tensorEigenvalue eigenvalues p = 1 ↔ ∀ i, eigenvalues (p i) = 1 := by
  classical
  constructor
  · intro hp i
    have hbound := Finset.prod_le_prod_of_subset_of_le_one₀
      (s := {i}) (t := Finset.univ) (f := fun k => eigenvalues (p k))
      (by simp) (fun k _ => (heigenvalues _).1) (fun k _ _ => (heigenvalues _).2)
    have h : tensorEigenvalue eigenvalues p ≤ eigenvalues (p i) := by
      simpa [tensorEigenvalue] using hbound
    exact le_antisymm (heigenvalues _).2 (hp ▸ h)
  · intro h
    simp [tensorEigenvalue, h]

/-- This diagonal map is on the actual finite coordinate space, not an
abstract eigenspace-classification field. -/
def tensorDiagonal (eigenvalues : LocalLabel → ℝ) (n : ℕ) :
    (TensorLabel n → ℝ) →ₗ[ℝ] (TensorLabel n → ℝ) where
  toFun x p := tensorEigenvalue eigenvalues p * x p
  map_add' x y := by ext p; exact mul_add _ _ _
  map_smul' c x := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem tensorDiagonal_eigenvector_iff {n : ℕ} (eigenvalues : LocalLabel → ℝ)
    (r : ℝ) (x : TensorLabel n → ℝ) :
    tensorDiagonal eigenvalues n x = r • x ↔
      ∀ p, tensorEigenvalue eigenvalues p ≠ r → x p = 0 := by
  constructor
  · intro h p hp
    have he := congrFun h p
    change tensorEigenvalue eigenvalues p * x p = r * x p at he
    have hz : (tensorEigenvalue eigenvalues p - r) * x p = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp)
  · intro h
    ext p
    by_cases hp : tensorEigenvalue eigenvalues p = r
    · simp [tensorDiagonal, hp]
    · simp [tensorDiagonal, h p hp]

theorem strict_tensor_eigenvector_support {n : ℕ} {eigenvalues : LocalLabel → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (heigenvalues0 : eigenvalues 0 = 1)
    (heigenvalues : ∀ a, a ≠ 0 → 0 ≤ eigenvalues a ∧ eigenvalues a ≤ r) (x : TensorLabel n → ℝ) :
    tensorDiagonal eigenvalues n x = r • x ↔
      ∀ p, ¬ OneActiveAtTop eigenvalues r p → x p = 0 := by
  rw [tensorDiagonal_eigenvector_iff]
  simp only [ne_eq, tensorEigenvalue_eq_top_iff hr0 hr1 heigenvalues0 heigenvalues]

theorem fixed_tensor_eigenvector_support {n : ℕ} {eigenvalues : LocalLabel → ℝ}
    (heigenvalues : ∀ a, 0 ≤ eigenvalues a ∧ eigenvalues a ≤ 1) (x : TensorLabel n → ℝ) :
    tensorDiagonal eigenvalues n x = x ↔
      ∀ p, (∃ i, eigenvalues (p i) ≠ 1) → x p = 0 := by
  have h := tensorDiagonal_eigenvector_iff eigenvalues 1 x
  simpa only [one_smul, ne_eq, tensorEigenvalue_eq_one_iff heigenvalues, not_forall] using h

/-! ## Coordinate support is derived from genuine basis eigenvector equations -/

theorem basis_eigenvector_coordinates {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (B : Module.Basis ι ℝ V) (F : V →ₗ[ℝ] V)
    (μ : ι → ℝ) (hB : ∀ i, F (B i) = μ i • B i) (x : V) (i : ι) :
    B.repr (F x) i = μ i * B.repr x i := by
  classical
  have hx : F x = ∑ j, B.repr x j • (μ j • B j) := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hB]
  change B.coord i (F x) = μ i * B.repr x i
  rw [hx, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    smul_eq_mul]
  simp [mul_comm]

theorem basis_eigenvector_iff_supported {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (B : Module.Basis ι ℝ V) (F : V →ₗ[ℝ] V)
    (μ : ι → ℝ) (hB : ∀ i, F (B i) = μ i • B i) (r : ℝ) (x : V) :
    F x = r • x ↔ ∀ i, μ i ≠ r → B.repr x i = 0 := by
  classical
  constructor
  · intro h i hi
    have he := congrArg (fun v => B.repr v i) h
    rw [basis_eigenvector_coordinates B F μ hB] at he
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at he
    have hz : (μ i - r) * B.repr x i = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)
  · intro h
    apply B.repr.injective
    ext i
    rw [basis_eigenvector_coordinates B F μ hB]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : μ i = r
    · rw [hi]
    · rw [h i hi]
      ring

/-- With an actual tensor eigenbasis, the desired exact support statement
follows from its basis equations, rather than being supplied separately. -/
theorem strict_tensor_basis_support {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis (TensorLabel n) ℝ V) (F : V →ₗ[ℝ] V)
    (eigenvalues : LocalLabel → ℝ) (hB : ∀ p, F (B p) = tensorEigenvalue eigenvalues p • B p)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (heigenvalues0 : eigenvalues 0 = 1)
    (heigenvalues : ∀ a, a ≠ 0 → 0 ≤ eigenvalues a ∧ eigenvalues a ≤ r) (x : V) :
    F x = r • x ↔ ∀ p, ¬ OneActiveAtTop eigenvalues r p → B.repr x p = 0 := by
  rw [basis_eigenvector_iff_supported B F _ hB]
  simp only [ne_eq, tensorEigenvalue_eq_top_iff hr0 hr1 heigenvalues0 heigenvalues]

end
end AdditiveDichotomyRebuild.TensorSpectralSeparation
