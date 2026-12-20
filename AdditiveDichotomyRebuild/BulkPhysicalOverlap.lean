import AdditiveDichotomyRebuild.BulkQubitSchmidt
import AdditiveDichotomyRebuild.BulkReplicaCommutant

/-!
# Actual two-replica bulk tensors satisfy the pointwise neighborhood bound

This joins the site-major coefficient geometry, the whole-replica matrix
commutant and projection support, and the proved n-fold Schmidt estimate.
The pair-coordinate one-site alphabet is explicitly equivalent to
`Bits 2 × Bits 2`.
-/

namespace AdditiveDichotomyRebuild.BulkPhysicalOverlap

open scoped BigOperators Matrix Kronecker
open BulkTensorGeometry BulkQubitSchmidt BulkReplicaCommutant
open BulkMatrixDensity BulkFlatteningOverlap BulkDensitySpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {r p q : Type*} [Fintype r] [Fintype p] [Fintype q]
  [DecidableEq r] [DecidableEq p] [DecidableEq q]

/-- Relabeling the column index is precomposition by the actual Euclidean
coordinate isometry, not a flattening-norm assumption. -/
theorem flattening_relabel_columns (e : p ≃ q) (A : Matrix r q ℂ) :
    flattening (fun i j => A i (e j)) = flattening A ∘L
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e :
        EuclideanSpace ℂ p →L[ℂ] EuclideanSpace ℂ q) := by
  ext v i
  change (∑ j : p, A i (e j) * v j) = ∑ j : q, A i j * v (e.symm j)
  simpa only [e.symm_apply_apply] using
    (Equiv.sum_comp e (fun j => A i j * v (e.symm j)))

theorem norm_flattening_relabel_columns (e : p ≃ q) (A : Matrix r q ℂ) :
    ‖flattening (fun i j => A i (e j))‖ = ‖flattening A‖ := by
  rw [flattening_relabel_columns]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

abbrev Four (r : Type*) := (r × r) × (r × r)

/-- Four scalar site coordinates, rearranged across the selected actual leg. -/
def fourLegEquiv (leg : ReplicaLeg) : Four r ≃ r × (r × (r × r)) :=
  match leg with
  | .outputFirst =>
    { toFun := fun z => (z.1.1, (z.1.2, z.2))
      invFun := fun z => ((z.1, z.2.1), z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | .outputSecond =>
    { toFun := fun z => (z.1.2, (z.1.1, z.2))
      invFun := fun z => ((z.2.1, z.1), z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | .inputFirst =>
    { toFun := fun z => (z.2.1, (z.2.2, z.1))
      invFun := fun z => (z.2.2, (z.1, z.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | .inputSecond =>
    { toFun := fun z => (z.2.2, (z.2.1, z.1))
      invFun := fun z => (z.2.2, (z.2.1, z.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Site-major to replica-major matrix indices, with all four legs retained. -/
def fourWordEquiv (n : ℕ) : (Fin n → Four r) ≃ Four (Fin n → r) where
  toFun w := ((fun i => (w i).1.1, fun i => (w i).1.2),
    (fun i => (w i).2.1, fun i => (w i).2.2))
  invFun w := fun i => ((w.1.1 i, w.1.2 i), (w.2.1 i, w.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regrouping the other three legs is an explicit column-index equivalence. -/
def tripleWordEquiv (n : ℕ) :
    (Fin n → r × (r × r)) ≃ (Fin n → r) × ((Fin n → r) × (Fin n → r)) where
  toFun w := (fun i => (w i).1, (fun i => (w i).2.1, fun i => (w i).2.2))
  invFun w := fun i => (w.1 i, (w.2.1 i, w.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual replica-major operator of a site-major tensor. -/
def physicalMatrix (n : ℕ) (x : EuclideanSpace ℂ (Fin n → Four r)) :
    Matrix ((Fin n → r) × (Fin n → r)) ((Fin n → r) × (Fin n → r)) ℂ :=
  legMatrix (fourWordEquiv n) x

theorem physicalMatrix_normalization (n : ℕ) (x : EuclideanSpace ℂ (Fin n → Four r)) :
    (∑ j, ∑ y, ‖physicalMatrix n x y j‖ ^ 2) = ‖x‖ ^ 2 :=
  legMatrix_norm_sq (fourWordEquiv n) x

/-- The coefficient identity connecting both actual flattenings. -/
theorem physical_leg_regroup (n : ℕ) (x : EuclideanSpace ℂ (Fin n → Four r))
    (leg : ReplicaLeg) :
    wholeLegMatrix n (fourLegEquiv leg) x =
      fun y z => replicaLegMatrix (physicalMatrix n x) leg y (tripleWordEquiv n z) := by
  cases leg <;> rfl

/-- The exact flattening norm survives the derived column regrouping. -/
theorem physical_leg_norm (n : ℕ) (x : EuclideanSpace ℂ (Fin n → Four r))
    (leg : ReplicaLeg) :
    ‖flattening (wholeLegMatrix n (fourLegEquiv leg) x)‖ =
      ‖flattening (replicaLegMatrix (physicalMatrix n x) leg)‖ := by
  rw [physical_leg_regroup]
  exact norm_flattening_relabel_columns (tripleWordEquiv n) _

/-- The literal equivalence from the source's two-replica bit functions to
the pair-coordinate alphabet used in this module. -/
def bitsTwoPair : Bits 2 ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun x := ![x.1, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

def sourceTwoSiteEquiv : SiteAlphabet 2 ≃ Four (Fin 2) :=
  Equiv.prodCongr bitsTwoPair bitsTwoPair

/-- The source-shaped pointwise bulk estimate, for every width and every
leg. There are no flattening-support, equivariance, normalization, tensor
product, or Schmidt-coefficient identities among the hypotheses. -/
theorem twoReplica_neighborhood_overlap {G : Type*} (n : ℕ)
    (x : EuclideanSpace ℂ (Fin n → Four (Fin 2))) (hx : ‖x‖ = 1)
    (U : G → Matrix (Bits n) (Bits n) ℂ)
    (hUl : ∀ g, (U g)ᴴ * U g = 1) (hUr : ∀ g, U g * (U g)ᴴ = 1)
    (hcomm : ∀ g, (U g ⊗ₖ U g) * physicalMatrix n x =
      physicalMatrix n x * (U g ⊗ₖ U g))
    (P : Matrix (Bits n) (Bits n) ℂ) (hP : P * P = P) (hPh : Pᴴ = P)
    (hsuppl : (P ⊗ₖ P) * physicalMatrix n x = physicalMatrix n x)
    (hsuppr : physicalMatrix n x * (P ⊗ₖ P) = physicalMatrix n x)
    (d : ℝ) (hd : 0 < d)
    (hbulk : ∀ S : Submodule ℂ (EuclideanSpace ℂ (Bits n)),
      S ≤ LinearMap.range (flattening P).toLinearMap → S ≠ ⊥ →
      Invariant (fun g => (flattening (U g)).toLinearMap) S →
      d ≤ (Module.finrank ℂ S : ℝ))
    (a : EuclideanSpace ℂ (Four (Fin 2))) (ha : ‖a‖ = 1) (η : ℝ) (leg : ReplicaLeg)
    (hsmall : smallSchmidtSquare (legMatrix (fourLegEquiv leg) a) ≤ η) :
    ‖inner ℂ x (productVector n (fun _ => a))‖ ^ 2 ≤
      (1 / d) * (1 + 2 * Real.sqrt η) ^ n := by
  have hn : ∑ j, ∑ y, ‖physicalMatrix n x y j‖ ^ 2 = 1 := by
    rw [physicalMatrix_normalization, hx, one_pow]
  have hb := all_twoReplica_legs_bulk_bound (physicalMatrix n x) hn U hUl hUr hcomm
    P hP hPh hsuppl hsuppr d hd hbulk leg
  rw [← physical_leg_norm] at hb
  have hs := qubit_leg_overlap_sq_le n (fourLegEquiv leg) x a ha η hsmall
  have hsq : ‖flattening (wholeLegMatrix n (fourLegEquiv leg) x)‖ ^ 2 ≤ 1 / d := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa only [div_pow, one_pow, Real.sq_sqrt hd.le] using hh
  exact hs.trans (mul_le_mul_of_nonneg_right hsq (by positivity))

end
end AdditiveDichotomyRebuild.BulkPhysicalOverlap
