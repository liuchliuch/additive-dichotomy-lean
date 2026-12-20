import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-! # Unitary equivalence of actual Heisenberg systems with the same central character

Both full operator bases are derived from their actual nondegenerate
commutator pairings. Their literal common multiplication constants then
construct a star-algebra equivalence. Innerness of Hilbert-space star-algebra
equivalences supplies the unitary; neither it nor any orthonormal basis is
an input.
-/

namespace AdditiveDichotomyRebuild.NativeHeisenbergUnitaryEquivalence

open NativeExtraspecialOperatorBasis Module
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (s t : System P ι)

def basisEquiv : Mat ι ≃ₗ[ℂ] Mat ι :=
  (operatorBasis s).equiv (operatorBasis t) (Equiv.refl P)

@[simp] theorem basisEquiv_representative (p : P) :
    basisEquiv s t (s.representative p : Mat ι) = (t.representative p : Mat ι) := by
  simpa only [basisEquiv, operatorBasis_apply, Equiv.refl_apply] using
    (operatorBasis s).equiv_apply p (operatorBasis t) (Equiv.refl P)

/-- Equality of actual matrix multiplication constants. This is precisely
what a canonical Heisenberg representation with fixed scalar character gives. -/
def SameProducts : Prop :=
  ∀ p q : P, ∃ c : ℂ,
    (s.representative p : Mat ι) * (s.representative q : Mat ι) =
      c • (s.representative (p * q) : Mat ι) ∧
    (t.representative p : Mat ι) * (t.representative q : Mat ι) =
      c • (t.representative (p * q) : Mat ι)

theorem basisEquiv_mul (hprod : SameProducts s t) (A B : Mat ι) :
    basisEquiv s t (A * B) = basisEquiv s t A * basisEquiv s t B := by
  have hA : A ∈ Submodule.span ℂ (Set.range (fun p => (s.representative p : Mat ι))) := by
    rw [representatives_span]
    trivial
  have hB : B ∈ Submodule.span ℂ (Set.range (fun p => (s.representative p : Mat ι))) := by
    rw [representatives_span]
    trivial
  induction hA using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨p, rfl⟩ := hA
      induction hB using Submodule.span_induction with
      | mem B hB =>
          obtain ⟨q, rfl⟩ := hB
          obtain ⟨c, hs, ht⟩ := hprod p q
          rw [hs, map_smul, basisEquiv_representative, basisEquiv_representative,
            basisEquiv_representative, ht]
      | zero => simp
      | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | smul c x _ hx => simp only [mul_smul_comm, map_smul, hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  | smul c x _ hx => simp only [smul_mul_assoc, map_smul, hx]

theorem basisEquiv_one (hprod : SameProducts s t) : basisEquiv s t 1 = 1 := by
  have h := basisEquiv_mul s t hprod 1 ((basisEquiv s t).symm 1)
  simpa using h.symm

def algebraEquiv (hprod : SameProducts s t) : Mat ι ≃ₐ[ℂ] Mat ι :=
  AlgEquiv.ofLinearEquiv (basisEquiv s t) (basisEquiv_one s t hprod)
    (basisEquiv_mul s t hprod)

@[simp] theorem algebraEquiv_apply (hprod : SameProducts s t) (A : Mat ι) :
    algebraEquiv s t hprod A = basisEquiv s t A := rfl

theorem algebraEquiv_star (hprod : SameProducts s t) (A : Mat ι) :
    algebraEquiv s t hprod (star A) = star (algebraEquiv s t hprod A) := by
  have hb (p : P) : algebraEquiv s t hprod (star (s.representative p : Mat ι)) =
      star (t.representative p : Mat ι) := by
    apply left_inv_eq_right_inv (a := (t.representative p : Mat ι))
    · rw [← basisEquiv_representative s t p]
      change algebraEquiv s t hprod (star (s.representative p : Mat ι)) *
        algebraEquiv s t hprod (s.representative p : Mat ι) = 1
      rw [← map_mul, Matrix.star_eq_conjTranspose, (s.unitary p).1, map_one]
    · exact (t.unitary p).2
  have hm : A ∈ Submodule.span ℂ (Set.range (fun p => (s.representative p : Mat ι))) := by
    rw [representatives_span]
    trivial
  induction hm using Submodule.span_induction with
  | mem A h =>
      obtain ⟨p, rfl⟩ := h
      simpa only [algebraEquiv_apply, basisEquiv_representative] using hb p
  | zero => simp
  | add x y _ _ hx hy => simp only [star_add, map_add, hx, hy]
  | smul c x _ hx => simp only [star_smul, map_smul, hx]

def starAlgebraEquiv (hprod : SameProducts s t) : Mat ι ≃⋆ₐ[ℂ] Mat ι :=
  { algebraEquiv s t hprod with
    map_star' := algebraEquiv_star s t hprod
    map_smul' := fun c A => map_smul (algebraEquiv s t hprod) c A }

/-- Actual unitary Stone--von Neumann equivalence. -/
theorem exists_unitary_conjugation (hprod : SameProducts s t) :
    ∃ W : Matrix.unitaryGroup ι ℂ, ∀ p : P,
      (t.representative p : Mat ι) =
        W.val * (s.representative p : Mat ι) * W.val.conjTranspose := by
  let m := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let f := (m.symm.trans (starAlgebraEquiv s t hprod)).trans m
  have hf : Continuous f := by
    exact f.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨U, hU⟩ := f.eq_linearIsometryEquivConjStarAlgEquiv hf
  let u : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    Unitary.linearIsometryEquiv.symm U
  let W : Matrix.unitaryGroup ι ℂ :=
    ⟨m.symm u.val, Unitary.map_mem m.symm u.property⟩
  refine ⟨W, ?_⟩
  intro p
  apply m.injective
  have he := congrArg (fun e => e (m (s.representative p : Mat ι))) hU
  have hconj := congrArg (fun e => e (m (s.representative p : Mat ι)))
    (Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv U)
  change u.val * m (s.representative p : Mat ι) * star u.val =
    U.conjStarAlgEquiv (m (s.representative p : Mat ι)) at hconj
  rw [← hconj] at he
  have hW : m W.val = u.val := m.apply_symm_apply _
  have hWs : m W.val.conjTranspose = star u.val := by
    change m (star W.val) = star u.val
    rw [map_star, hW]
  change m (t.representative p : Mat ι) =
    m (W.val * (s.representative p : Mat ι) * W.val.conjTranspose)
  rw [map_mul, map_mul, hW, hWs]
  simpa only [f, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply,
    show starAlgebraEquiv s t hprod (s.representative p : Mat ι) =
      (t.representative p : Mat ι) from basisEquiv_representative s t p] using he

end
end AdditiveDichotomyRebuild.NativeHeisenbergUnitaryEquivalence
