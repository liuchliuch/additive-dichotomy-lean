import AdditiveDichotomyRebuild.PolynomialEnergyCommutator
import AdditiveDichotomyRebuild.HomogeneousWordPresentation

/-!
# Actual polynomial adjoints as finite creation-word sums

The coefficients of a creation-word presentation are conjugated.  The
identification is proved using the genuine Euclidean adjoint, and exact
single-sector support identifies the product commutator with its finite block.
-/
namespace AdditiveDichotomyRebuild.PolynomialAdjointWordRepresentation
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open SymmetricCreationOperators PolynomialEnergyCommutator HomogeneousWordPresentation
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

def listPolynomial (v : List α) : MvPolynomial α ℂ :=
  (v.map MvPolynomial.X).prod

omit [Fintype α] [DecidableEq α] in
theorem listPolynomial_ofFn (r : ℕ) (v : Fin r → α) :
    listPolynomial (List.ofFn v) = wordPolynomial r v := by
  simp [listPolynomial, List.map_ofFn, List.prod_ofFn, wordPolynomial]

theorem annihilator_sectorEmbedding (n : ℕ) (j : α)
    (x : symmetricSector (α := α) (n + 1)) :
    annihilator j (sectorEmbedding (n + 1) x) =
      sectorEmbedding n (symmetricAnnihilator n j x) := by
  funext m
  by_cases h : m = n
  · subst m
    simp [annihilator]
  · simp [annihilator, sectorEmbedding, h]

/-- Word adjointness follows by iterating the actual one-letter inner identity. -/
theorem creatorWord_inner (n : ℕ) (v : List α) (x : SectorProduct α)
    (y : symmetricSector (α := α) (n + v.length)) :
    ⟪creatorWord v x (n + v.length), y⟫_ℂ =
      ⟪x n, polynomialOperator (listPolynomial v)
        (sectorEmbedding (n + v.length) y) n⟫_ℂ := by
  induction v with
  | nil => simp [creatorWord, listPolynomial]
  | cons j v ih =>
      have hp : listPolynomial (j :: v) = listPolynomial v * MvPolynomial.X j := by
        simp [listPolynomial, mul_comm]
      change ⟪symmetricCreation (n + v.length) j
        (creatorWord v x (n + v.length)), y⟫_ℂ = _
      rw [symmetricCreation_inner_left, ih]
      rw [hp, map_mul, polynomialOperator_X, Module.End.mul_apply]
      change _ = ⟪x n, polynomialOperator (listPolynomial v)
        (annihilator j (sectorEmbedding ((n + v.length) + 1) y)) n⟫_ℂ
      rw [annihilator_sectorEmbedding]

theorem creatorWord_inner_ofFn (n r : ℕ) (v : Fin r → α) (x : SectorProduct α)
    (y : symmetricSector (α := α) (n + r)) :
    ⟪creatorWord (List.ofFn v) x (n + r), y⟫_ℂ =
      ⟪x n, polynomialOperator (wordPolynomial r v)
        (sectorEmbedding (n + r) y) n⟫_ℂ := by
  have h := creatorWord_inner n (List.ofFn v) x
  rw [List.length_ofFn] at h
  simpa only [listPolynomial_ofFn] using h y

/-- The only coefficient change in the genuine adjoint is complex conjugation. -/
def polynomialWordCreator {κ : Type*} [Fintype κ] {r : ℕ}
    (c : κ → ℂ) (v : κ → Fin r → α) : Module.End ℂ (SectorProduct α) :=
  ∑ k, star (c k) • creatorWord (List.ofFn (v k))

/-- No adjoint or representation hypothesis is used in this equality. -/
theorem polynomialSectorCreation_word_sum {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) :
    polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x =
      polynomialWordCreator c v (sectorEmbedding n x) (n + r) := by
  let C : symmetricSector (α := α) n →ₗ[ℂ] symmetricSector (α := α) (n + r) :=
    (LinearMap.proj (n + r)).comp ((polynomialWordCreator c v).comp (sectorEmbeddingLinear n))
  have h : C = polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) := by
    apply (LinearMap.eq_adjoint_iff (𝕜 := ℂ)
      (E := symmetricSector (α := α) n) (F := symmetricSector (α := α) (n + r))
      C (polynomialSectorOperator n r (∑ k, c k • wordPolynomial r (v k)))).mpr
    intro a b
    change ⟪polynomialWordCreator c v (sectorEmbedding n a) (n + r), b⟫_ℂ =
      ⟪a, polynomialOperator (∑ k, c k • wordPolynomial r (v k))
        (sectorEmbedding (n + r) b) n⟫_ℂ
    simp only [polynomialWordCreator, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, sum_inner, map_sum, map_smul, inner_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change ⟪(star (c k)) • (creatorWord (List.ofFn (v k)) (sectorEmbedding n a) (n + r)), b⟫_ℂ =
      ⟪a, (c k) • (polynomialOperator (wordPolynomial r (v k)) (sectorEmbedding (n + r) b) n)⟫_ℂ
    have hl := inner_smul_left (𝕜 := ℂ)
      (creatorWord (List.ofFn (v k)) (sectorEmbedding n a) (n + r)) b (star (c k))
    have hr := inner_smul_right (𝕜 := ℂ) a
      (polynomialOperator (wordPolynomial r (v k)) (sectorEmbedding (n + r) b) n) (c k)
    calc
      _ = star (star (c k)) * ⟪creatorWord (List.ofFn (v k))
        (sectorEmbedding n a) (n + r), b⟫_ℂ := hl
      _ = c k * ⟪a, polynomialOperator (wordPolynomial r (v k))
        (sectorEmbedding (n + r) b) n⟫_ℂ := by
          rw [star_star, creatorWord_inner_ofFn, sectorEmbedding_same]
      _ = _ := hr.symm
  exact congrArg (fun T => T x) h.symm

/-- Creation words have exactly their expected raising degree. -/
theorem creatorWord_supported (v : List α) (N : ℕ) (x : SectorProduct α)
    (hx : ∀ m, m ≠ N → x m = 0) :
    ∀ m, m ≠ N + v.length → creatorWord v x m = 0 := by
  induction v with
  | nil => simpa [creatorWord] using hx
  | cons j v ih =>
      intro m hm
      cases m with
      | zero => simp [creatorWord, Module.End.mul_apply]
      | succ m =>
          change symmetricCreation m j (creatorWord v x m) = 0
          rw [ih m (by simp only [List.length_cons] at hm; omega), map_zero]

theorem polynomialWordCreator_supported {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) (m : ℕ) (hm : m ≠ n + r) :
    polynomialWordCreator c v (sectorEmbedding n x) m = 0 := by
  have hs (k : κ) : creatorWord (List.ofFn (v k)) (sectorEmbedding n x) m = 0 := by
    apply creatorWord_supported (List.ofFn (v k)) n (sectorEmbedding n x)
    · intro l hl
      simp [sectorEmbedding, hl]
    · simpa only [List.length_ofFn] using hm
  simp [polynomialWordCreator, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, hs]

theorem eq_sectorEmbedding_of_supported (N : ℕ) (x : SectorProduct α)
    (hx : ∀ m, m ≠ N → x m = 0) : x = sectorEmbedding N (x N) := by
  funext m
  by_cases h : m = N
  · subst m; simp
  · simp [sectorEmbedding, h, hx m h]

/-- The whole creation image, rather than just one selected component. -/
theorem polynomialWordCreator_sectorEmbedding {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) n) :
    polynomialWordCreator c v (sectorEmbedding n x) =
      sectorEmbedding (n + r)
        (polynomialSectorCreation n r (∑ k, c k • wordPolynomial r (v k)) x) := by
  rw [polynomialSectorCreation_word_sum]
  exact eq_sectorEmbedding_of_supported (n + r) _ (polynomialWordCreator_supported n r c v x)

/-- Homogeneous annihilation has exactly the matching lowering degree. -/
theorem polynomialOperator_word_sum_supported {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) (n + r)) (m : ℕ) (hm : m ≠ n) :
    polynomialOperator (∑ k, c k • wordPolynomial r (v k))
      (sectorEmbedding (n + r) x) m = 0 := by
  apply Subtype.ext
  rw [polynomialOperator_word_sum_component]
  simp [sectorEmbedding, hm]

theorem polynomialOperator_word_sum_sectorEmbedding {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) (n + r)) :
    polynomialOperator (∑ k, c k • wordPolynomial r (v k))
      (sectorEmbedding (n + r) x) =
      sectorEmbedding n (polynomialSectorOperator n r (∑ k, c k • wordPolynomial r (v k)) x) := by
  exact eq_sectorEmbedding_of_supported n _ (polynomialOperator_word_sum_supported n r c v x)

/-- The full product commutator is the genuine finite-sector commutator,
with its support derived rather than assumed. -/
theorem polynomialSectorCommutator_word_sum {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : symmetricSector (α := α) (n + r)) :
    polynomialSectorCommutator n r (∑ k, c k • wordPolynomial r (v k)) x =
      ((polynomialOperator (∑ k, c k • wordPolynomial r (v k)) * polynomialWordCreator c v -
        polynomialWordCreator c v * polynomialOperator (∑ k, c k • wordPolynomial r (v k)))
        (sectorEmbedding (n + r) x)) (n + r) := by
  simp only [polynomialSectorCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    Module.End.mul_apply, Pi.sub_apply]
  rw [polynomialWordCreator_sectorEmbedding (n + r) r c v x,
    polynomialOperator_word_sum_sectorEmbedding n r c v x,
    ← polynomialSectorCreation_word_sum]
  rfl

/-- Every actual homogeneous polynomial has a finite word presentation.
The index and the words are constructed from its own monomial support. -/
theorem homogeneous_word_presentation (r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) :
    ∃ v : f.support → Fin r → α,
      (∑ d : f.support, f.coeff d.val • wordPolynomial r (v d)) = f := by
  classical
  have hdeg (d : f.support) : d.val.degree = r :=
    (hf.degree_eq_sum_deg_support d.property).symm
  let v : f.support → Fin r → α := fun d => chosenWord r d.val (hdeg d)
  refine ⟨v, ?_⟩
  calc
    _ = ∑ d : f.support, MvPolynomial.monomial d.val (f.coeff d.val) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact chosenWord_polynomial r d.val (hdeg d) _
    _ = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) :=
      Finset.sum_attach f.support (fun d => MvPolynomial.monomial d (f.coeff d))
    _ = f := f.support_sum_monomial_coeff

/-- Oracle-free operator equality for the original homogeneous polynomial. -/
theorem homogeneous_polynomial_adjoint_representation (r : ℕ) (f : MvPolynomial α ℂ)
    (hf : f.IsHomogeneous r) :
    ∃ v : f.support → Fin r → α,
      (∑ d : f.support, f.coeff d.val • wordPolynomial r (v d)) = f ∧
      (∀ n (x : symmetricSector (α := α) n),
        polynomialWordCreator (fun d : f.support => f.coeff d.val) v (sectorEmbedding n x) =
          sectorEmbedding (n + r) (polynomialSectorCreation n r f x)) ∧
      ∀ n (x : symmetricSector (α := α) (n + r)),
        polynomialSectorCommutator n r f x =
          ((polynomialOperator f * polynomialWordCreator (fun d : f.support => f.coeff d.val) v -
            polynomialWordCreator (fun d : f.support => f.coeff d.val) v * polynomialOperator f)
            (sectorEmbedding (n + r) x)) (n + r) := by
  obtain ⟨v, hv⟩ := homogeneous_word_presentation r f hf
  refine ⟨v, hv, ?_, ?_⟩
  · intro n x
    simpa only [hv] using polynomialWordCreator_sectorEmbedding n r (fun d : f.support => f.coeff d.val) v x
  · intro n x
    simpa only [hv] using polynomialSectorCommutator_word_sum n r (fun d : f.support => f.coeff d.val) v x

end
end AdditiveDichotomyRebuild.PolynomialAdjointWordRepresentation
