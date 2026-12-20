import AdditiveDichotomyRebuild.ArbitraryVacuumExcitationDecay

/-! Literal finite coordinate relabeling for the physical one-particle alphabet. -/
namespace AdditiveDichotomyRebuild.TensorCoordinateRelabeling
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open PolynomialDirectionalDerivative ArbitraryVacuumExcitationDecay
open scoped BigOperators
noncomputable section
variable {α γ ν : Type*} [Fintype α] [DecidableEq α]
  [Fintype γ] [DecidableEq γ] [Fintype ν] [DecidableEq ν]

def coordinateReindex (e : α ≃ γ) : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ γ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] theorem coordinateReindex_apply (e : α ≃ γ) (z : EuclideanSpace ℂ α) (j : γ) :
    coordinateReindex e z j = z (e.symm j) := rfl

def wordReindex (n : ℕ) (e : α ≃ γ) : (Fin n → α) ≃ (Fin n → γ) where
  toFun w := e ∘ w
  invFun w := e.symm ∘ w
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

def tensorReindex (n : ℕ) (e : α ≃ γ) : TensorHilbert n α ≃ₗᵢ[ℂ] TensorHilbert n γ :=
  coordinateReindex (wordReindex n e)

@[simp] theorem tensorReindex_apply (n : ℕ) (e : α ≃ γ) (x : TensorHilbert n α)
    (w : Fin n → γ) : tensorReindex n e x w = x (e.symm ∘ w) := rfl

theorem tensorReindex_coherent (n : ℕ) (e : α ≃ γ) (z : EuclideanSpace ℂ α) :
    tensorReindex n e (coherentTensor n z) = coherentTensor n (coordinateReindex e z) := rfl

theorem tensorReindex_symmetric (n : ℕ) (e : α ≃ γ) (x : TensorHilbert n α)
    (hx : IsSymmetric x) : IsSymmetric (tensorReindex n e x) := by
  intro σ w
  exact hx σ (e.symm ∘ w)

def symmetricReindex (n : ℕ) (e : α ≃ γ) :
    symmetricSector (α := α) n →ₗ[ℂ] symmetricSector (α := γ) n where
  toFun x := ⟨tensorReindex n e x.val, tensorReindex_symmetric n e x.val x.property⟩
  map_add' x y := by apply Subtype.ext; exact (tensorReindex n e).map_add _ _
  map_smul' c x := by apply Subtype.ext; exact (tensorReindex n e).map_smul c _

theorem annihilate_tensorReindex (n : ℕ) (e : α ≃ γ) (j : α)
    (x : TensorHilbert (n + 1) α) :
    annihilate n (e j) (tensorReindex (n + 1) e x) = tensorReindex n e (annihilate n j x) := by
  ext w
  simp only [annihilate_apply, tensorReindex_apply]
  congr 2
  apply congrArg x.ofLp
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Function.comp_def]

def productReindex (e : α ≃ γ) : SectorProduct α →ₗ[ℂ] SectorProduct γ where
  toFun x n := symmetricReindex n e (x n)
  map_add' x y := by funext n; exact (symmetricReindex n e).map_add _ _
  map_smul' c x := by funext n; exact (symmetricReindex n e).map_smul c _

theorem annihilator_productReindex (e : α ≃ γ) (j : α) (x : SectorProduct α) :
    annihilator (e j) (productReindex e x) = productReindex e (annihilator j x) := by
  funext n
  apply Subtype.ext
  exact annihilate_tensorReindex n e j (x (n + 1)).val

theorem polynomialOperator_reindex (e : α ≃ γ) (f : MvPolynomial α ℂ)
    (x : SectorProduct α) :
    polynomialOperator (MvPolynomial.rename e f) (productReindex e x) =
      productReindex e (polynomialOperator f x) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | mul_X f j hf =>
      simp only [map_mul, MvPolynomial.rename_X, polynomialOperator_X]
      change polynomialOperator (MvPolynomial.rename e f) (annihilator (e j) (productReindex e x)) =
        productReindex e (polynomialOperator f (annihilator j x))
      rw [annihilator_productReindex, hf]

theorem productReindex_embedding (N : ℕ) (e : α ≃ γ) (x : symmetricSector (α := α) N) :
    productReindex e (sectorEmbedding N x) = sectorEmbedding N (symmetricReindex N e x) := by
  funext n
  by_cases hn : n = N
  · subst n
    simp [productReindex, sectorEmbedding]
  · simp [productReindex, sectorEmbedding, hn]

theorem original_kernel_reindex (N : ℕ) (e : α ≃ γ) (f : MvPolynomial α ℂ)
    (x : symmetricSector (α := α) N) (hx : polynomialOperator f (sectorEmbedding N x) = 0) :
    polynomialOperator (MvPolynomial.rename e f) (sectorEmbedding N (symmetricReindex N e x)) = 0 := by
  rw [← productReindex_embedding, polynomialOperator_reindex, hx, map_zero]

theorem derivativeAt_rename (e : α ≃ γ) (f : MvPolynomial α ℂ) (z v : γ → ℂ) :
    derivativeAt (MvPolynomial.rename e f) z v = derivativeAt f (z ∘ e) (v ∘ e) := by
  rw [MvPolynomial.rename_eq_aeval, derivativeAt_aeval]
  simp only [Function.comp_apply, MvPolynomial.eval_X, derivativeAt_X]
  rfl

theorem projectiveJacobian_reindex (e : α ≃ γ) (F : ν → MvPolynomial α ℂ)
    (z₀ : EuclideanSpace ℂ α) (hjac : ProjectiveJacobianInjective F z₀) :
    ProjectiveJacobianInjective (fun k => MvPolynomial.rename e (F k)) (coordinateReindex e z₀) := by
  intro v hv hderiv
  let w := (coordinateReindex e).symm v
  have horth : inner ℂ z₀ w = 0 := by
    rw [← (coordinateReindex e).inner_map_map z₀ w]
    simpa [w] using hv
  have hd : ∀ k, derivativeAt (F k) z₀.ofLp w.ofLp = 0 := by
    intro k
    have hk := hderiv k
    rw [derivativeAt_rename] at hk
    have hz : (coordinateReindex e z₀).ofLp ∘ e = z₀.ofLp := by funext j; simp
    rw [hz] at hk
    have hwcoord : w.ofLp = v.ofLp ∘ e := by
      dsimp only [w, coordinateReindex]
      rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      rfl
    rw [hwcoord]
    exact hk
  have hw := hjac w horth hd
  have hh := congrArg (coordinateReindex e) hw
  simpa [w] using hh

/-- A selected physical coordinate is removed to expose the `Option` chart,
without changing any actual tensor coefficient or norm. -/
def coordinateOptionEquiv (a₀ : α) : α ≃ Option {a : α // a ≠ a₀} where
  toFun a := if h : a = a₀ then none else some ⟨a, h⟩
  invFun := Option.elim' a₀ Subtype.val
  left_inv a := by dsimp; split_ifs <;> simp_all
  right_inv a := by
    cases a with
    | none => simp
    | some a => simp [a.property]

/-- The arbitrary-vacuum local endpoint on any finite physical alphabet.
The selected `a₀` is only a coordinate label, not the actual vacuum. -/
theorem finite_alphabet_fixed_cap_decay
    (a₀ : α) (d : ν → ℕ) (F : ν → MvPolynomial α ℂ)
    (hF : ∀ k, (F k).IsHomogeneous (d k))
    (z₀ : EuclideanSpace ℂ α) (hz₀ : ‖z₀‖ = 1)
    (hzero : ∀ k, MvPolynomial.eval z₀.ofLp (F k) = 0)
    (hjac : ProjectiveJacobianInjective F z₀) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (x : symmetricSector (α := α) N) (z : EuclideanSpace ℂ α),
        ‖x.val‖ = 1 → ‖z‖ = 1 →
        (∀ k, polynomialOperator (F k) (sectorEmbedding N x) = 0) →
        inner ℂ (coherentTensor N z₀) x.val = 0 →
        1 - ‖inner ℂ z₀ z‖ ^ 2 ≤ δ / 8 →
        ‖inner ℂ (coherentTensor N z) x.val‖ ^ 2 ≤ Real.exp (-c * N) := by
  let e := coordinateOptionEquiv a₀
  let R := coordinateReindex e
  let F' := fun k => MvPolynomial.rename e (F k)
  have hz₀' : ‖R z₀‖ = 1 := (R.norm_map z₀).trans hz₀
  have hzero' : ∀ k, MvPolynomial.eval (R z₀).ofLp (F' k) = 0 := by
    intro k
    rw [MvPolynomial.eval_rename]
    have he : (R z₀).ofLp ∘ e = z₀.ofLp := by funext j; simp [R]
    rw [he]
    exact hzero k
  obtain ⟨δ, c, hδ, hδ1, hc, N₀, hdecay⟩ := arbitrary_vacuum_fixed_cap_decay d F'
    (fun k => (hF k).rename_isHomogeneous) (R z₀) hz₀' hzero' (projectiveJacobian_reindex e F z₀ hjac)
  refine ⟨δ, c, hδ, hδ1, hc, N₀, ?_⟩
  intro N hN x z hx hz hker horth hcap
  have hx' : ‖(symmetricReindex N e x).val‖ = 1 := (tensorReindex N e).norm_map x.val |>.trans hx
  have hker' : ∀ k, polynomialOperator (F' k)
      (sectorEmbedding N (symmetricReindex N e x)) = 0 :=
    fun k => original_kernel_reindex N e (F k) x (hker k)
  have horth' : inner ℂ (coherentTensor N (R z₀)) (symmetricReindex N e x).val = 0 := by
    change inner ℂ (coherentTensor N (coordinateReindex e z₀)) (tensorReindex N e x.val) = 0
    rw [← tensorReindex_coherent, (tensorReindex N e).inner_map_map]
    exact horth
  have hcap' : 1 - ‖inner ℂ (R z₀) (R z)‖ ^ 2 ≤ δ / 8 := by
    rw [R.inner_map_map]
    exact hcap
  have hh := hdecay N hN (symmetricReindex N e x) (R z) hx' ((R.norm_map z).trans hz)
    hker' horth' hcap'
  change ‖inner ℂ (coherentTensor N (coordinateReindex e z)) (tensorReindex N e x.val)‖ ^ 2 ≤ _ at hh
  rwa [← tensorReindex_coherent, (tensorReindex N e).inner_map_map] at hh

end
end AdditiveDichotomyRebuild.TensorCoordinateRelabeling
