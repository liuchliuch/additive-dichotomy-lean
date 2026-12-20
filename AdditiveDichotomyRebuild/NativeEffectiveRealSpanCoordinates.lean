import AdditiveDichotomyRebuild.NativeEffectiveScalarReciprocal
import AdditiveDichotomyRebuild.ClosedMatrixWordLogBasis
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Computable coordinates inside a fixed finite dimensional real span.
A linearly independent subfamily is selected once. Its Gram determinant
is nonzero, and the programs compute the coefficients by Cramer's rule.
The selected indices and reciprocal conditioning bounds are fixed data. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveRealSpanCoordinates

open NativeEffectiveCleanControl
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem scalarSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Nonempty (ScalarProgram (f i))) :
    Nonempty (ScalarProgram (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨algebraicScalar 0 isAlgebraic_zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨p⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨q⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ⟨p.add q⟩

theorem scalarProduct {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, Nonempty (ScalarProgram (f i))) :
    Nonempty (ScalarProgram (∏ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨algebraicScalar 1 isAlgebraic_one⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨p⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨q⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ⟨p.mul q⟩

theorem scalarDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ i j, Nonempty (ScalarProgram (A i j))) : Nonempty (ScalarProgram A.det) := by
  rw [Matrix.det_apply]
  apply scalarSum
  intro σ _
  obtain ⟨p⟩ := scalarProduct Finset.univ (fun i => A (σ i) i) (fun i _ => h _ _)
  let sign : ℤ := Equiv.Perm.sign σ
  let q := algebraicScalar (sign : ℝ) (isAlgebraic_intCast sign)
  exact ⟨by simpa only [Units.smul_def,zsmul_eq_mul,sign] using q.mul p⟩

private theorem scalar_mulVec {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (v : κ → ℝ)
    (hA : ∀ i j, Nonempty (ScalarProgram (A i j)))
    (hv : ∀ j, Nonempty (ScalarProgram (v j))) (i : ι) :
    Nonempty (ScalarProgram ((A *ᵥ v) i)) := by
  change Nonempty (ScalarProgram (∑ j, A i j * v j))
  apply scalarSum
  intro j _
  obtain ⟨p⟩ := hA i j
  obtain ⟨q⟩ := hv j
  exact ⟨p.mul q⟩

private theorem scalar_matrixMul {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ η ℝ)
    (hA : ∀ i j, Nonempty (ScalarProgram (A i j)))
    (hB : ∀ i j, Nonempty (ScalarProgram (B i j))) (i : ι) (j : η) :
    Nonempty (ScalarProgram ((A * B) i j)) := by
  rw [Matrix.mul_apply]
  apply scalarSum
  intro k _
  obtain ⟨p⟩ := hA i k
  obtain ⟨q⟩ := hB k j
  exact ⟨p.mul q⟩

/-- Once the columns are independent, every real solution of the given
linear combination equals the actual Cramer coefficients. -/
theorem computable_coefficients_of_linearIndependent {r d : ℕ}
    (f : Fin r → Fin d → ℝ) (hf : ∀ i j, Nonempty (ScalarProgram (f i j)))
    (hind : LinearIndependent ℝ f) (v : Fin d → ℝ)
    (hv : ∀ j, Nonempty (ScalarProgram (v j)))
    (c : Fin r → ℝ) (hc : ∑ i, c i • f i = v) :
    ∀ i, Nonempty (ScalarProgram (c i)) := by
  let V : Matrix (Fin d) (Fin r) ℝ := Matrix.of (fun j i => f i j)
  let gram := Vᵀ * V
  let target := Vᵀ *ᵥ v
  have hV : Function.Injective V.mulVec := Matrix.mulVec_injective_iff.mpr hind
  have hg : Function.Injective gram.mulVec := by
    change Function.Injective gram.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [show gram = Vᵀ * V from rfl, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr hV
  have hdet := ((Matrix.isUnit_iff_isUnit_det gram).mp (Matrix.mulVec_injective_iff_isUnit.mp hg)).ne_zero
  have hgram : ∀ i j, Nonempty (ScalarProgram (gram i j)) :=
    scalar_matrixMul Vᵀ V (fun i j => hf i j) (fun i j => hf j i)
  have htarget : ∀ i, Nonempty (ScalarProgram (target i)) :=
    scalar_mulVec Vᵀ v (fun i j => hf i j) hv
  have hcV : V *ᵥ c = v := by
    ext j
    have h := congrFun hc j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, V,
      Matrix.of_apply,mul_comm] using h
  have hcG : gram *ᵥ c = target := by
    change (Vᵀ * V) *ᵥ c = Vᵀ *ᵥ v
    rw [← Matrix.mulVec_mulVec, hcV]
  have hcs : c = gram.det⁻¹ • gram.cramer target := by
    apply hg
    rw [hcG, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  intro i
  obtain ⟨p⟩ := scalarDeterminant gram hgram
  obtain ⟨q⟩ := scalarDeterminant (gram.updateCol i target) (fun j k => by
    rw [Matrix.updateCol_apply]
    by_cases he : k = i
    · simpa only [he,ite_true] using htarget j
    · simpa only [he,ite_false] using hgram j k)
  rw [hcs]
  simp only [Pi.smul_apply,smul_eq_mul, Matrix.cramer_apply]
  exact ⟨(p.inv hdet).mul q⟩

/-- Retain a finite, actual subfamily of the input. This form does not
require assigning coefficients to redundant input vectors. -/
theorem exists_computable_subfamily {r d : ℕ}
    (f : Fin r → Fin d → ℝ) (hf : ∀ i j, Nonempty (ScalarProgram (f i j)))
    (v : Fin d → ℝ) (hv : ∀ j, Nonempty (ScalarProgram (v j)))
    (hspan : v ∈ Submodule.span ℝ (Set.range f)) :
    ∃ (k : ℕ) (index : Fin k → Fin r) (c : Fin k → ℝ),
      (∀ i, Nonempty (ScalarProgram (c i))) ∧ ∑ i, c i • f (index i) = v := by
  let W := Submodule.span ℝ (Set.range f)
  have hfW (i : Fin r) : f i ∈ W := Submodule.subset_span ⟨i,rfl⟩
  let fW (i : Fin r) : W := ⟨f i,hfW i⟩
  have hW : Submodule.span ℝ (Set.range fW) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff W hfW).mpr rfl
  obtain ⟨k,b,index,hi⟩ := ClosedMatrixWordLogBasis.exists_fin_basis_in_range fW hW
  let c := fun i => b.repr ⟨v,hspan⟩ i
  have he (i : Fin k) : ((b i : W) : Fin d → ℝ) = f (index i) :=
    congrArg (fun x : W => (x : Fin d → ℝ)) (hi i)
  have hb : (fun i => f (index i)) = fun i => W.subtype (b i) :=
    funext (fun i => (he i).symm)
  have hind : LinearIndependent ℝ (fun i => f (index i)) := by
    rw [hb,Fintype.linearIndependent_iff]
    intro a ha
    apply Fintype.linearIndependent_iff.mp b.linearIndependent a
    apply Subtype.val_injective
    change W.subtype (∑ i, a i • b i) = W.subtype 0
    simpa only [map_sum,map_smul,map_zero] using ha
  have hsum : ∑ i, c i • f (index i) = v := by
    have h := congrArg W.subtype (b.sum_repr (⟨v,hspan⟩ : W))
    simpa only [map_sum,map_smul,Submodule.subtype_apply,he,c] using h
  exact ⟨k,index,c,computable_coefficients_of_linearIndependent _ (fun i j => hf _ j) hind
    _ hv c hsum,hsum⟩

/-- Every computable vector in the real span of a finite computable family
has actual scalar programs for its linear coefficients. The witnesses are
over exactly the supplied vectors, with zero on unused indices. -/
theorem exists_computable_combination {r d : ℕ}
    (f : Fin r → Fin d → ℝ) (hf : ∀ i j, Nonempty (ScalarProgram (f i j)))
    (v : Fin d → ℝ) (hv : ∀ j, Nonempty (ScalarProgram (v j)))
    (hspan : v ∈ Submodule.span ℝ (Set.range f)) :
    ∃ c : Fin r → ℝ, (∀ i, Nonempty (ScalarProgram (c i))) ∧ ∑ i, c i • f i = v := by
  obtain ⟨k,index,b,hb,hv'⟩ := exists_computable_subfamily f hf v hv hspan
  let c (i : Fin r) := ∑ j : Fin k, if index j = i then b j else 0
  refine ⟨c,?_,?_⟩
  · intro i
    apply scalarSum
    intro j _
    by_cases he : index j = i
    · simpa only [he,ite_true] using hb j
    · exact ⟨by simpa only [he,ite_false] using algebraicScalar 0 isAlgebraic_zero⟩
  · calc
      ∑ i, c i • f i = ∑ i, ∑ j : Fin k, (if index j = i then b j else 0) • f i := by
        simp only [c,Finset.sum_smul]
      _ = ∑ j : Fin k, ∑ i, (if index j = i then b j else 0) • f i := Finset.sum_comm
      _ = ∑ j : Fin k, b j • f (index j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      _ = v := hv'

end
end AdditiveDichotomyRebuild.NativeEffectiveRealSpanCoordinates
