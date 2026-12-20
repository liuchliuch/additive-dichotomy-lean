import AdditiveDichotomyRebuild.BellRealExcitationSpace
import AdditiveDichotomyRebuild.BellPauliExcitation

/-!
# Real excitation spaces are actual physical one-site Pauli spaces

All maps are explicitly defined from Pauli matrices and coordinate embeddings.
The repeated real lower-block image is carried to the sum of copies of one
real unary matrix subspace. The normalization is derived and nonzero.
-/

namespace AdditiveDichotomyRebuild.BellPhysicalPauliSpaces

open BellProjectorTangentCore BellPauliVectorization BellPauliExcitation
open BellExcitationImage BellRealExcitationSpace
open scoped BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α β : Type*}

def complexVector (α : Type*) : (α → ℝ) →ₗ[ℝ] (α → ℂ) where
  toFun v := fun a => (v a : ℂ)
  map_add' v w := by funext a; simp
  map_smul' r v := by funext a; simp [Complex.real_smul]

theorem real_entry_cast {z : ℂ} (hz : star z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · rfl
  · simp [real_entry_im_zero hz]

theorem complexVector_mulVec [Fintype β] (A : Matrix α β ℂ)
    (hA : ∀ a b, star (A a b) = A a b) (v : β → ℝ) :
    complexVector α ((realMatrix A).mulVec v) = A.mulVec (complexVector β v) := by
  funext a
  simp only [complexVector, LinearMap.coe_mk, AddHom.coe_mk, realMatrix,
    Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    real_entry_cast (hA a _)]

def localEncodeLinear : (Fin 4 → ℂ) →ₗ[ℂ] OneSitePauliAlgebra.UnaryMatrix where
  toFun := localEncode
  map_add' v w := by simp [localEncode, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [localEncode, Pi.smul_apply, mul_smul, Finset.smul_sum]

def localRealEncode : (Fin 4 → ℝ) →ₗ[ℝ] OneSitePauliAlgebra.UnaryMatrix :=
  (localEncodeLinear.restrictScalars ℝ).comp (complexVector (Fin 4))

def globalRealEncode (n : ℕ) : (Label n → ℝ) →ₗ[ℝ] QubitMatrix n :=
  ((coordinates n).symm.toLinearMap.restrictScalars ℝ).comp (complexVector (Label n))

@[simp] theorem localRealEncode_apply (v : Fin 4 → ℝ) :
    localRealEncode v = localEncode (complexVector (Fin 4) v) := rfl

@[simp] theorem globalRealEncode_apply (n : ℕ) (v : Label n → ℝ) :
    globalRealEncode n v = encode (complexVector (Label n) v) := rfl

def physicalSiteLinear {n : ℕ} (i : Fin n) :
    OneSitePauliAlgebra.UnaryMatrix →ₗ[ℂ] QubitMatrix n where
  toFun := physicalSite i
  map_add' A B := by ext y x; simp [physicalSite, Matrix.add_apply, mul_add]
  map_smul' c A := by
    ext y x
    simp only [physicalSite, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The actual real sum of local physical matrix spaces. -/
def physicalSiteSpace (L : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix) (n : ℕ) :
    Submodule ℝ (QubitMatrix n) :=
  ⨆ i : Fin n, L.map ((physicalSiteLinear i).restrictScalars ℝ)

theorem oneExcitation_eq_embedding {n : ℕ} (i : Fin n) (b : Fin 4 → ℂ) :
    oneExcitation i b = (embedding (ι := Fin 4) i).mulVec b := by
  funext p
  rw [embedding_mulVec]
  have hp : (∏ j ∈ Finset.univ.erase i, localVacuum (p j)) =
      if vacuumOff i p then 1 else 0 := by
    by_cases h : vacuumOff i p
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro j hj
      simp [localVacuum, h j (Finset.mem_erase.mp hj).1]
    · rw [if_neg h]
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ p j ≠ 0 := by
        obtain ⟨j, hj⟩ := not_forall.mp h
        exact ⟨j, (not_imp.mp hj).1, (not_imp.mp hj).2⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        (by simp [localVacuum, hj])
  simp only [oneExcitation, hp]
  split_ifs <;> simp

def realNormalization (n : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ (n - 1)

theorem realNormalization_cast (n : ℕ) :
    (realNormalization n : ℂ) = rootTwo⁻¹ ^ (n - 1) := by
  simp [realNormalization, rootTwo]

theorem realNormalization_ne_zero (n : ℕ) : realNormalization n ≠ 0 := by
  intro h
  have hc := congrArg (fun r : ℝ => (r : ℂ)) h
  rw [realNormalization_cast] at hc
  exact collective_normalization_ne_zero n hc

/-- Exact linear-map dictionary for every site and every real coefficient vector. -/
theorem globalRealEncode_embedding {n : ℕ} (i : Fin n) (v : Fin 4 → ℝ) :
    globalRealEncode n ((realMatrix (embedding (ι := Fin 4) i)).mulVec v) =
      realNormalization n • physicalSite i (localRealEncode v) := by
  rw [globalRealEncode_apply, complexVector_mulVec _ (embedding_real i),
    ← oneExcitation_eq_embedding, encode_oneExcitation, tensorExcitation_eq_scaled_site]
  rw [← realNormalization_cast]
  ext y x
  simp only [localRealEncode_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Real Pauli synthesis carries the repeated coordinate space onto the
actual physical one-site space. The nonzero normalization changes no subspace. -/
theorem realSiteRange_physical_dictionary (L : Submodule ℝ (Fin 4 → ℝ)) (n : ℕ) :
    (realSiteRange L n).map (globalRealEncode n) =
      physicalSiteSpace (L.map localRealEncode) n := by
  rw [realSiteRange, Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  have he : (globalRealEncode n).comp (realMatrix (embedding (ι := Fin 4) i)).mulVecLin =
      realNormalization n • (((physicalSiteLinear i).restrictScalars ℝ).comp localRealEncode) := by
    apply LinearMap.ext
    intro v
    exact globalRealEncode_embedding i v
  rw [he]
  exact Submodule.map_smul _ L _ (realNormalization_ne_zero n)

/-- Physical conjugation, as a real-linear map on actual complex matrices. -/
def physicalConjugation {n : ℕ} (U : QubitMatrix n) : QubitMatrix n →ₗ[ℝ] QubitMatrix n where
  toFun X := conjugation U X
  map_add' A B := by simp only [conjugation, mul_add, add_mul]
  map_smul' r A := by simp only [conjugation, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem globalRealEncode_adjoint {n : ℕ} (U : QubitMatrix n) (v : Label n → ℝ) :
    globalRealEncode n ((realMatrix (adjointCoordinates U)).mulVec v) =
      physicalConjugation U (globalRealEncode n v) := by
  rw [globalRealEncode_apply, complexVector_mulVec _ (adjointCoordinates_real U),
    encode_adjointCoordinates]
  rfl

/-- No image-invariance hypothesis is supplied for the physical matrix space:
it is obtained by transporting the derived real coordinate equation. -/
theorem physicalSiteSpace_invariant_of_realSiteRange {n : ℕ} (U : QubitMatrix n)
    (L : Submodule ℝ (Fin 4 → ℝ))
    (hL : (realSiteRange L n).map (realMatrix (adjointCoordinates U)).mulVecLin =
      realSiteRange L n) :
    (physicalSiteSpace (L.map localRealEncode) n).map (physicalConjugation U) =
      physicalSiteSpace (L.map localRealEncode) n := by
  rw [← realSiteRange_physical_dictionary, ← Submodule.map_comp]
  have he : (physicalConjugation U).comp (globalRealEncode n) =
      (globalRealEncode n).comp (realMatrix (adjointCoordinates U)).mulVecLin := by
    apply LinearMap.ext
    intro v
    exact (globalRealEncode_adjoint U v).symm
  rw [he, Submodule.map_comp, hL]
/-! ## The lower block produces a genuine nonzero unary real space -/

theorem localEncode_injective : Function.Injective localEncode := by
  have hcol (b : Fin 4 → ℂ) : pauliColumns.mulVec b = vec (localEncode b) := by
    funext y
    simp [pauliColumns, Matrix.mulVec, dotProduct, vec, localEncode, Matrix.sum_apply,
      Matrix.smul_apply, mul_comm]
  intro b c h
  have he := congrArg (fun A : OneSitePauliAlgebra.UnaryMatrix =>
    pauliColumns.conjTranspose.mulVec (vec A)) h
  rw [← hcol b, ← hcol c, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    pauliColumns_left_inverse, Matrix.one_mulVec, Matrix.one_mulVec] at he
  exact he

theorem localRealEncode_injective : Function.Injective localRealEncode := by
  intro b c h
  have he := localEncode_injective h
  funext a
  exact Complex.ofReal_injective (congrFun he a)

theorem localRealEncode_hermitian (b : Fin 4 → ℝ) :
    (localRealEncode b).conjTranspose = localRealEncode b := by
  simp [localRealEncode_apply, localEncode, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, unaryBasis, Matrix.smul_apply, complexVector]

theorem unaryBasis_trace_nonzero (a : Fin 4) (ha : a ≠ 0) : Matrix.trace (unaryBasis a) = 0 := by
  fin_cases a <;> simp [unaryBasis, unaryPauli, OneSitePauliAlgebra.pauliX,
    OneSitePauliAlgebra.pauliY, OneSitePauliAlgebra.pauliZ, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_two] at *

theorem localEncode_trace_zero (b : Fin 4 → ℂ) (hb : b 0 = 0) :
    Matrix.trace (localEncode b) = 0 := by
  rw [localEncode, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : a = 0
  · subst a; simp [hb]
  · simp [Matrix.trace_smul, unaryBasis_trace_nonzero a h]

def lowerBlock (H : Mat (Fin 4)) : Mat (Fin 4) := (1 - projector) * H * (1 - projector)

def lowerUnarySpace (H : Mat (Fin 4)) : Submodule ℝ OneSitePauliAlgebra.UnaryMatrix :=
  (realify (LinearMap.range (lowerBlock H).mulVecLin)).map localRealEncode

theorem lowerBlock_row_zero (H : Mat (Fin 4)) (a : Fin 4) : lowerBlock H 0 a = 0 := by
  have hq : (projector : Mat (Fin 4)) * (1 - projector) = 0 := by
    rw [mul_sub, mul_one, projector_idempotent, sub_self]
  have hp : (projector : Mat (Fin 4)) * lowerBlock H = 0 := by
    simp only [lowerBlock, ← mul_assoc, hq, zero_mul]
  have he := congrFun (congrFun hp 0) a
  simpa [Matrix.mul_apply, projector] using he

theorem lower_real_coordinate_zero (H : Mat (Fin 4)) (v : Fin 4 → ℝ)
    (hv : v ∈ realify (LinearMap.range (lowerBlock H).mulVecLin)) : v 0 = 0 := by
  rcases hv with ⟨w, ⟨x, rfl⟩, rfl⟩
  simp [BellRealExcitationSpace.realPart, Matrix.mulVec, dotProduct, lowerBlock_row_zero H]

theorem lowerUnarySpace_hermitian (H : Mat (Fin 4))
    (P : OneSitePauliAlgebra.UnaryMatrix) (hP : P ∈ lowerUnarySpace H) :
    P.conjTranspose = P := by
  obtain ⟨v, hv, rfl⟩ := hP
  exact localRealEncode_hermitian v

theorem lowerUnarySpace_traceless (H : Mat (Fin 4))
    (P : OneSitePauliAlgebra.UnaryMatrix) (hP : P ∈ lowerUnarySpace H) :
    Matrix.trace P = 0 := by
  obtain ⟨v, hv, rfl⟩ := hP
  apply localEncode_trace_zero
  simp only [complexVector, LinearMap.coe_mk, AddHom.coe_mk,
    lower_real_coordinate_zero H v hv, Complex.ofReal_zero]

theorem lowerUnarySpace_ne_bot (H : Mat (Fin 4)) (hH : lowerBlock H ≠ 0) :
    lowerUnarySpace H ≠ ⊥ := by
  have hRange : LinearMap.range (lowerBlock H).mulVecLin ≠ ⊥ := by
    intro h
    apply hH
    apply Matrix.mulVec_injective
    funext x
    have hx : (lowerBlock H).mulVec x ∈ LinearMap.range (lowerBlock H).mulVecLin := ⟨x, rfl⟩
    simpa [h] using hx
  have hReal := realify_ne_bot hRange
  intro h
  apply hReal
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply localRealEncode_injective
  have hm : localRealEncode v ∈ lowerUnarySpace H := ⟨v, hv, rfl⟩
  rw [map_zero]
  simpa only [h, Submodule.mem_bot] using hm

/-- The complete lower-block output needed by local-adjoint rigidity, in
actual real unary matrix spaces rather than abstract coordinate certificates. -/
theorem lowerUnarySpace_native_invariant {n : ℕ} (U : QubitMatrix n)
    (H : Mat (Fin 4)) (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hbase : adjointCoordinates U * tensorPower projector n =
      tensorPower projector n * adjointCoordinates U)
    (hlin : adjointCoordinates U * tangent projector n H =
      tangent projector n H * adjointCoordinates U) :
    (physicalSiteSpace (lowerUnarySpace H) n).map (physicalConjugation U) =
      physicalSiteSpace (lowerUnarySpace H) n := by
  apply physicalSiteSpace_invariant_of_realSiteRange
  have hi := adjointCoordinates_inverse U hl hr
  exact lower_real_siteRange_invariant H n (adjointCoordinates U)
    (adjointCoordinates U.conjTranspose) hi.2 hi.1 (adjointCoordinates_real U) hbase hlin

end

end AdditiveDichotomyRebuild.BellPhysicalPauliSpaces
