import AdditiveDichotomyRebuild.CoherentSphereMonomials
import AdditiveDichotomyRebuild.PolynomialAnnihilationBridge

/-! # Pure coherent powers span the actual permutation-symmetric sector

The proof uses a literal polynomial whose monomial coefficients are sums
of ordered tensor coordinates over occupation fibers. No spanning or
occupation-basis identification is assumed.
-/
namespace AdditiveDichotomyRebuild.SymmetricCoherentSpanning
open CoherentExcitationDecay CoherentSphereResolution CoherentSphereMonomials
open PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open scoped BigOperators
noncomputable section
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Equal occupation counts give an actual permutation of the tensor slots. -/
theorem exists_permutation_of_wordOccupation_eq {n : ℕ} (u v : Fin n → α)
    (h : wordOccupation u = wordOccupation v) :
    ∃ τ : Equiv.Perm (Fin n), v ∘ τ = u := by
  have hc (a : α) : Fintype.card {i : Fin n // u i = a} =
      Fintype.card {i : Fin n // v i = a} := by
    simpa [Fintype.card_subtype, wordOccupation] using congrFun h a
  let e (a : α) := Fintype.equivOfCardEq (hc a)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map e i

/-- A symmetric tensor is constant on each occupation fiber. -/
theorem symmetric_eq_of_wordOccupation_eq {n : ℕ} (x : TensorHilbert n α)
    (hx : IsSymmetric x) (u v : Fin n → α) (h : wordOccupation u = wordOccupation v) :
    x u = x v := by
  obtain ⟨τ, hτ⟩ := exists_permutation_of_wordOccupation_eq u v h
  rw [← hτ]
  exact hx τ v

/-- The finite-support exponent of an ordered word. -/
def wordExponent {n : ℕ} (w : Fin n → α) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (wordOccupation w)

@[simp] theorem wordExponent_eq_iff {n : ℕ} (u v : Fin n → α) :
    wordExponent u = wordExponent v ↔ wordOccupation u = wordOccupation v :=
  Finsupp.equivFunOnFinite.symm.injective.eq_iff

/-- The holomorphic polynomial of actual ordered tensor coefficients.
It evaluates to the bilinear tensor pairing with a pure power. -/
def tensorPolynomial (n : ℕ) (x : TensorHilbert n α) : MvPolynomial α ℂ :=
  ∑ w, MvPolynomial.monomial (wordExponent w) (x w)

theorem eval_tensorPolynomial (n : ℕ) (x : TensorHilbert n α) (z : α → ℂ) :
    MvPolynomial.eval z (tensorPolynomial n x) =
      ∑ w : Fin n → α, x w * ∏ i, z (w i) := by
  simp only [tensorPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simpa [wordExponent, wordOccupation] using
    (Finset.prod_fiberwise' Finset.univ w z)

/-- Every target coefficient is its fiber cardinality times its tensor coordinate. -/
theorem coeff_tensorPolynomial (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) (u : Fin n → α) :
    (tensorPolynomial n x).coeff (wordExponent u) =
      ((Finset.univ.filter (fun w : Fin n → α => wordOccupation w = wordOccupation u)).card : ℂ)
        * x u := by
  simp only [tensorPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    wordExponent_eq_iff]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ w ∈ Finset.univ.filter (fun w : Fin n → α => wordOccupation w = wordOccupation u), x u := by
      apply Finset.sum_congr rfl
      intro w hw
      exact symmetric_eq_of_wordOccupation_eq x hx w u (Finset.mem_filter.mp hw).2
    _ = _ := by simp

/-- Injectivity of the literal polynomial encoding on the symmetric sector. -/
theorem tensorPolynomial_eq_zero_iff (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) : tensorPolynomial n x = 0 ↔ x = 0 := by
  constructor
  · intro hp
    ext u
    have h := coeff_tensorPolynomial n x hx u
    rw [hp, AddMonoidAlgebra.coeff_zero] at h
    have hpos : 0 < (Finset.univ.filter (fun w : Fin n → α =>
        wordOccupation w = wordOccupation u)).card :=
      Finset.card_pos.mpr ⟨u, by simp⟩
    have hne : ((Finset.univ.filter (fun w : Fin n → α =>
        wordOccupation w = wordOccupation u)).card : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hpos
    simpa using (mul_eq_zero.mp h.symm).resolve_left hne
  · rintro rfl
    simp [tensorPolynomial]

/-- Pure powers separate all actual symmetric tensors, derived over infinite C. -/
theorem symmetric_eq_zero_of_pairing_coherent_zero (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x)
    (h : ∀ z : EuclideanSpace ℂ α, ∑ w, x w * coherentTensor n z w = 0) : x = 0 := by
  apply (tensorPolynomial_eq_zero_iff n x hx).mp
  apply MvPolynomial.funext
  intro z
  rw [eval_tensorPolynomial]
  simpa [coherentTensor] using h (WithLp.toLp 2 z)

/-- Hilbert inner products with pure powers separate the actual symmetric sector. -/
theorem symmetric_eq_zero_of_inner_coherent_zero (n : ℕ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) (h : ∀ z : EuclideanSpace ℂ α, inner ℂ (coherentTensor n z) x = 0) :
    x = 0 := by
  apply symmetric_eq_zero_of_pairing_coherent_zero n x hx
  intro z
  have hh := h (WithLp.toLp 2 (fun i => star (z i)))
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, coherentTensor,
    map_prod, star_star] using hh


/-- Pure powers as elements of the existing actual symmetric Hilbert sector. -/
def symmetricCoherent (n : ℕ) (z : EuclideanSpace ℂ α) : symmetricSector (α := α) n :=
  ⟨coherentTensor n z, coherentTensor_symmetric n z⟩

/-- Actual pure powers span the whole permutation-symmetric Hilbert sector. -/
theorem span_symmetricCoherent (n : ℕ) :
    Submodule.span ℂ (Set.range (symmetricCoherent (α := α) n)) = ⊤ := by
  apply (Submodule.orthogonal_eq_bot_iff (K :=
    Submodule.span ℂ (Set.range (symmetricCoherent (α := α) n)))).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply Subtype.ext
  apply symmetric_eq_zero_of_inner_coherent_zero n x.val x.property
  intro z
  change inner ℂ (symmetricCoherent n z) x = 0
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self z)) hx

/-- Exact homogeneity of the literal tensor-coordinate coherent vector. -/
theorem coherentTensor_smul (n : ℕ) (c : ℂ) (z : EuclideanSpace ℂ α) :
    coherentTensor n (c • z) = c ^ n • coherentTensor n z := by
  ext w
  simp [coherentTensor, Finset.prod_mul_distrib]


/-- Unit-sphere coherent vectors already separate the actual symmetric sector.
The proof treats degree zero and the zero input vector explicitly. -/
theorem symmetric_eq_zero_of_inner_unit_coherent_zero [Nonempty α]
    (n : ℕ) (x : TensorHilbert n α) (hx : IsSymmetric x)
    (h : ∀ z : ComplexSphere α, inner ℂ (coherentTensor n z.val) x = 0) : x = 0 := by
  apply symmetric_eq_zero_of_inner_coherent_zero n x hx
  intro z
  by_cases hz : z = 0
  · subst z
    cases n with
    | zero =>
        let a : α := Classical.arbitrary α
        have hh := h ⟨EuclideanSpace.single a 1, by simp⟩
        simpa [coherentTensor] using hh
    | succ n =>
        have hc : coherentTensor (n + 1) (0 : EuclideanSpace ℂ α) = 0 := by
          ext w
          simp [coherentTensor]
        rw [hc, inner_zero_left]
  · have hy : ‖((‖z‖ : ℂ)⁻¹) • z‖ = 1 := by
      simp [norm_smul, hz]
    have hh := h ⟨((‖z‖ : ℂ)⁻¹) • z, mem_sphere_zero_iff_norm.mpr hy⟩
    change inner ℂ (coherentTensor n (((‖z‖ : ℂ)⁻¹) • z)) x = 0 at hh
    rw [coherentTensor_smul, inner_smul_left] at hh
    have hc : star (((‖z‖ : ℂ)⁻¹) ^ n) ≠ 0 := by simp [hz]
    exact (mul_eq_zero.mp hh).resolve_left hc

/-- The concrete unit-sphere coherent vectors span the full symmetric sector. -/
theorem span_unit_symmetricCoherent [Nonempty α] (n : ℕ) :
    Submodule.span ℂ (Set.range (fun z : ComplexSphere α => symmetricCoherent n z.val)) = ⊤ := by
  apply (Submodule.orthogonal_eq_bot_iff (K := Submodule.span ℂ
    (Set.range (fun z : ComplexSphere α => symmetricCoherent n z.val)))).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply Subtype.ext
  apply symmetric_eq_zero_of_inner_unit_coherent_zero n x.val x.property
  intro z
  change inner ℂ (symmetricCoherent n z.val) x = 0
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self z)) hx

end
end AdditiveDichotomyRebuild.SymmetricCoherentSpanning
