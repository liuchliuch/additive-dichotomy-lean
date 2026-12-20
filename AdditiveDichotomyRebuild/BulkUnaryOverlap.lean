import AdditiveDichotomyRebuild.BulkPhysicalOverlap

/-! The actual t = 1 replica-commutant and both whole-leg bulk overlap bounds. -/

namespace AdditiveDichotomyRebuild.BulkUnaryOverlap

open scoped BigOperators Matrix
open BulkTensorGeometry BulkQubitSchmidt BulkReplicaCommutant
open BulkMatrixDensity BulkFlatteningOverlap BulkDensitySpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {r G : Type*} [Fintype r] [DecidableEq r]

/-- The unary case uses the original matrix commutator itself. -/
theorem unary_bulk_bound (X : Matrix r r ℂ)
    (hunit : ∑ j, ∑ i, ‖X i j‖ ^ 2 = 1)
    (U : G → Matrix r r ℂ)
    (hUl : ∀ g, (U g)ᴴ * U g = 1) (hUr : ∀ g, U g * (U g)ᴴ = 1)
    (hcomm : ∀ g, U g * X = X * U g)
    (P : Matrix r r ℂ) (hsupp : P * X = X)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ r),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ)) :
    ‖flattening X‖ ≤ 1 / Real.sqrt d := by
  let F := flattening X
  have hs : LinearMap.range F.toLinearMap ≤ LinearMap.range (flattening P).toLinearMap := by
    have hh := congrArg flattening hsupp
    rw [flattening_mul] at hh
    rintro y ⟨v, rfl⟩
    exact ⟨F v, congrArg (fun T => T v) hh⟩
  have ht := reducedDensity_trace_one F (EuclideanSpace.basisFun r ℂ)
    (by simpa only [F, flattening_column_norm_sq] using hunit)
  have hρ := density_opNorm_le_inv_dimension (reducedDensity F) (reducedDensity_positive F) ht
    (fun g => (flattening (U g)).toLinearMap) (LinearMap.range (flattening P).toLinearMap)
    (by
      intro g
      have hc := congrArg flattening
        (density_commutes_of_intertwines X (U g) (U g) (hUl g) (hUr g) (hcomm g))
      simp only [flattening_mul, flattening_conjTranspose] at hc
      exact congrArg ContinuousLinearMap.toLinearMap hc)
    (reducedDensity_supported F _ hs) d hd hbulk
  rw [norm_reducedDensity] at hρ
  have hh := (Real.le_sqrt (norm_nonneg F) (by positivity : 0 ≤ 1 / d)).mpr hρ
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using hh

/-- Both whole input and output leg flattenings have the same true norm. -/
theorem flattening_transpose_norm (X : Matrix r r ℂ) :
    ‖flattening X.transpose‖ = ‖flattening X‖ := by
  have he : X.transpose = Xᴴ.map star := by ext i j; simp
  rw [he, flattening_conjugate_norm, flattening_conjTranspose]
  exact LinearIsometryEquiv.norm_map _ _

inductive UnaryLeg where
  | output | input
  deriving DecidableEq, Fintype

def unaryLegEquiv (leg : UnaryLeg) : (r × r) ≃ r × r :=
  match leg with
  | .output => Equiv.refl _
  | .input => Equiv.prodComm _ _

def unaryPhysicalMatrix (n : ℕ) (x : EuclideanSpace ℂ (Fin n → r × r)) :
    Matrix (Fin n → r) (Fin n → r) ℂ :=
  wholeLegMatrix n (Equiv.refl _) x

theorem unary_wholeLeg_norm (n : ℕ) (x : EuclideanSpace ℂ (Fin n → r × r))
    (leg : UnaryLeg) :
    ‖flattening (wholeLegMatrix n (unaryLegEquiv leg) x)‖ =
      ‖flattening (unaryPhysicalMatrix n x)‖ := by
  cases leg with
  | output => rfl
  | input => exact flattening_transpose_norm (unaryPhysicalMatrix n x)

/-- The source-shaped unary pointwise estimate, including either actual
whole input or output leg and all widths. -/
theorem unary_neighborhood_overlap (n : ℕ)
    (x : EuclideanSpace ℂ (Fin n → Fin 2 × Fin 2)) (hx : ‖x‖ = 1)
    (U : G → Matrix (Bits n) (Bits n) ℂ)
    (hUl : ∀ g, (U g)ᴴ * U g = 1) (hUr : ∀ g, U g * (U g)ᴴ = 1)
    (hcomm : ∀ g, U g * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x * U g)
    (P : Matrix (Bits n) (Bits n) ℂ)
    (hsupp : P * unaryPhysicalMatrix n x = unaryPhysicalMatrix n x)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ (Bits n)),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ))
    (a : EuclideanSpace ℂ (Fin 2 × Fin 2)) (ha : ‖a‖ = 1) (η : ℝ) (leg : UnaryLeg)
    (hsmall : smallSchmidtSquare (legMatrix (unaryLegEquiv leg) a) ≤ η) :
    ‖inner ℂ x (productVector n (fun _ => a))‖ ^ 2 ≤
      (1 / d) * (1 + 2 * Real.sqrt η) ^ n := by
  have hn : ∑ j, ∑ i, ‖unaryPhysicalMatrix n x i j‖ ^ 2 = 1 := by
    change ∑ j, ∑ i, ‖legMatrix (wholeLegEquiv n (Equiv.refl _)) x i j‖ ^ 2 = 1
    rw [legMatrix_norm_sq, hx, one_pow]
  have hb := unary_bulk_bound (unaryPhysicalMatrix n x) hn U hUl hUr hcomm P hsupp d hd hbulk
  rw [← unary_wholeLeg_norm n x leg] at hb
  have hs := qubit_leg_overlap_sq_le n (unaryLegEquiv leg) x a ha η hsmall
  have hsq : ‖flattening (wholeLegMatrix n (unaryLegEquiv leg) x)‖ ^ 2 ≤ 1 / d := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa only [div_pow, one_pow, Real.sq_sqrt hd.le] using hh
  exact hs.trans (mul_le_mul_of_nonneg_right hsq (by positivity))

/-- Source bit-function coordinates and the unary pair coordinates are
literally equivalent. -/
def bitsOneBit : Bits 1 ≃ Fin 2 where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

def sourceUnarySiteEquiv : SiteAlphabet 1 ≃ Fin 2 × Fin 2 :=
  Equiv.prodCongr bitsOneBit bitsOneBit

end
end AdditiveDichotomyRebuild.BulkUnaryOverlap
