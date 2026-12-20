import AdditiveDichotomyRebuild.PolynomialEnergyCommutator
import AdditiveDichotomyRebuild.HomogeneousWordPresentation

/-!
# Uniform norm bounds from actual mixed bosonic words

The filtration is the linear span of actual finite creation/annihilation
words. Its norm bound is proved by iterating the already derived sharp
single-operator inequalities, then by finite-span induction. Polynomial
membership comes from its original finite monomial support.
-/
namespace AdditiveDichotomyRebuild.MixedWordNormBounds
open CoherentExcitationDecay PolynomialExcitationRecurrence PolynomialAnnihilationBridge
open SymmetricCreationOperators PolynomialEnergyCommutator HomogeneousWordPresentation
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `true` is creation; `false` is annihilation. -/
def letterOperator (a : Bool × α) : Module.End ℂ (SectorProduct α) :=
  if a.1 then creator a.2 else annihilator a.2

def mixedWord : List (Bool × α) → Module.End ℂ (SectorProduct α)
  | [] => 1
  | a :: v => letterOperator a * mixedWord v

theorem mixedWord_append (v w : List (Bool × α)) :
    mixedWord (v ++ w) = mixedWord v * mixedWord w := by
  induction v with
  | nil => simp [mixedWord]
  | cons a v ih => simp [mixedWord, ih, mul_assoc]

theorem mixedWord_creators (v : List α) :
    mixedWord (v.map (fun j => (true, j))) = creatorWord v := by
  induction v with
  | nil => rfl
  | cons j v ih => simp [mixedWord, letterOperator, creatorWord, ih]

theorem mixedWord_annihilators (v : List α) :
    mixedWord (v.map (fun j => (false, j))) =
      polynomialOperator ((v.map MvPolynomial.X).prod) := by
  induction v with
  | nil => simp [mixedWord]
  | cons j v ih => simp [mixedWord, letterOperator, ih]

theorem mixedWord_annihilators_ofFn (r : ℕ) (v : Fin r → α) :
    mixedWord ((List.ofFn v).map (fun j => (false, j))) = polynomialOperator (wordPolynomial r v) := by
  rw [mixedWord_annihilators]
  congr 1
  simp [List.map_ofFn, List.prod_ofFn, wordPolynomial]

/-- Each annihilator has the sharp square-root degree bound. -/
theorem symmetricAnnihilator_norm_le (n : ℕ) (j : α)
    (x : symmetricSector (α := α) (n + 1)) :
    ‖symmetricAnnihilator n j x‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖x‖ := by
  have h := annihilate_norm_sq_le n j x.val
  change ‖symmetricAnnihilator n j x‖ ^ 2 ≤ (n + 1 : ℝ) * ‖x‖ ^ 2 at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
  have hn := norm_nonneg (symmetricAnnihilator n j x)
  have hp : 0 ≤ Real.sqrt (n + 1 : ℝ) * ‖x‖ := by positivity
  nlinarith

theorem symmetricCreation_norm_le (n : ℕ) (j : α)
    (x : symmetricSector (α := α) n) :
    ‖symmetricCreation n j x‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖x‖ := by
  have h := creation_norm_sq_le n j x
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
  have hn := norm_nonneg (symmetricCreation n j x)
  have hp : 0 ≤ Real.sqrt (n + 1 : ℝ) * ‖x‖ := by positivity
  nlinarith

/-- A local component bound for every actual mixed word. No CCR estimate
or polynomial bound is assumed here. -/
theorem mixedWord_norm_le (v : List (Bool × α)) (H n : ℕ)
    (x : SectorProduct α) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ k, k ≤ H → ‖x k‖ ≤ B) (hn : n + v.length ≤ H) :
    ‖mixedWord v x n‖ ≤ Real.sqrt (H : ℝ) ^ v.length * B := by
  induction v generalizing n with
  | nil => simpa [mixedWord] using hx n (by simpa using hn)
  | cons a v ih =>
      rcases a with ⟨b, j⟩
      cases b with
      | false =>
          have hi := ih (n + 1) (by simp only [List.length_cons] at hn; omega)
          have ha := symmetricAnnihilator_norm_le n j (mixedWord v x (n + 1))
          have hH : (n + 1 : ℝ) ≤ H := by exact_mod_cast (show n + 1 ≤ H by simp only [List.length_cons] at hn; omega)
          have hs := Real.sqrt_le_sqrt hH
          change ‖symmetricAnnihilator n j (mixedWord v x (n + 1))‖ ≤ _
          calc
            _ ≤ Real.sqrt (n + 1 : ℝ) * ‖mixedWord v x (n + 1)‖ := ha
            _ ≤ Real.sqrt (H : ℝ) * (Real.sqrt (H : ℝ) ^ v.length * B) :=
              mul_le_mul hs hi (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = _ := by simp only [List.length_cons, pow_succ]; ring
      | true =>
          cases n with
          | zero =>
              change ‖(0 : symmetricSector (α := α) 0)‖ ≤ _
              simp only [norm_zero]
              positivity
          | succ n =>
              have hi := ih n (by simp only [List.length_cons] at hn; omega)
              have ha := symmetricCreation_norm_le n j (mixedWord v x n)
              have hH : (n + 1 : ℝ) ≤ H := by exact_mod_cast (show n + 1 ≤ H by simp only [List.length_cons] at hn; omega)
              have hs := Real.sqrt_le_sqrt hH
              change ‖symmetricCreation n j (mixedWord v x n)‖ ≤ _
              calc
                _ ≤ Real.sqrt (n + 1 : ℝ) * ‖mixedWord v x n‖ := ha
                _ ≤ Real.sqrt (H : ℝ) * (Real.sqrt (H : ℝ) ^ v.length * B) :=
                  mul_le_mul hs hi (norm_nonneg _) (Real.sqrt_nonneg _)
                _ = _ := by simp only [List.length_cons, pow_succ]; ring

/-- A concrete finite-word filtration, not a numerical norm-bound oracle. -/
def mixedWordSpan (d : ℕ) : Submodule ℂ (Module.End ℂ (SectorProduct α)) :=
  Submodule.span ℂ {A | ∃ v : List (Bool × α), v.length ≤ d ∧ mixedWord v = A}

theorem mixedWord_mem_span (v : List (Bool × α)) (d : ℕ) (hd : v.length ≤ d) :
    mixedWord v ∈ mixedWordSpan (α := α) d :=
  Submodule.subset_span ⟨v, hd, rfl⟩

theorem mixedWordSpan_mono {d e : ℕ} (h : d ≤ e) :
    mixedWordSpan (α := α) d ≤ mixedWordSpan (α := α) e := by
  apply Submodule.span_mono
  rintro A ⟨v, hv, rfl⟩
  exact ⟨v, hv.trans h, rfl⟩

theorem mixedWordSpan_mul {d e : ℕ} {A B : Module.End ℂ (SectorProduct α)}
    (hA : A ∈ mixedWordSpan d) (hB : B ∈ mixedWordSpan e) :
    A * B ∈ mixedWordSpan (d + e) := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨v, hv, rfl⟩ := hA
      induction hB using Submodule.span_induction with
      | mem B hB =>
          obtain ⟨w, hw, rfl⟩ := hB
          rw [← mixedWord_append]
          exact mixedWord_mem_span _ _ (by simp only [List.length_append]; omega)
      | zero => simp
      | add B C hB hC ihB ihC => simpa [mul_add] using (mixedWordSpan (d + e)).add_mem ihB ihC
      | smul c B hB ih => simpa [mul_smul_comm] using (mixedWordSpan (d + e)).smul_mem c ih
  | zero => simp
  | add A C hA hC ihA ihC => simpa [add_mul] using (mixedWordSpan (d + e)).add_mem ihA ihC
  | smul c A hA ih => simpa [smul_mul_assoc] using (mixedWordSpan (d + e)).smul_mem c ih

theorem creatorWord_mem_span (v : List α) :
    creatorWord v ∈ mixedWordSpan (α := α) v.length := by
  rw [← mixedWord_creators]
  exact mixedWord_mem_span _ _ (by simp)

/-- The original finite polynomial coefficients give membership in the
actual word filtration; no homogeneous word representation is assumed. -/
theorem polynomialOperator_mem_span (f : MvPolynomial α ℂ) :
    polynomialOperator f ∈ mixedWordSpan (α := α) f.totalDegree := by
  rw [show polynomialOperator f = ∑ d ∈ f.support,
    polynomialOperator (MvPolynomial.monomial d (f.coeff d)) by
      rw [← map_sum, f.support_sum_monomial_coeff]]
  apply Submodule.sum_mem
  intro d hd
  rw [← chosenWord_polynomial d.degree d rfl (f.coeff d), map_smul,
    ← mixedWord_annihilators_ofFn]
  apply Submodule.smul_mem
  apply mixedWord_mem_span
  simp only [List.length_map, List.length_ofFn]
  exact MvPolynomial.le_totalDegree hd

/-- The proved degree drop puts the exact correction in the actual word span. -/
theorem normalOrderTerm_mem_span (t : NormalOrderTerm α) :
    t.operator ∈ mixedWordSpan (α := α)
      (t.left.length + t.polynomial.totalDegree + t.right.length) := by
  exact mixedWordSpan_mul
    (mixedWordSpan_mul (creatorWord_mem_span t.left) (polynomialOperator_mem_span t.polynomial))
    (creatorWord_mem_span t.right)

theorem homogeneous_word_commutator_mem_span (f : MvPolynomial α ℂ) (r : ℕ)
    (hf : f.IsHomogeneous r) (v : List α) (hv : v.length = r) :
    polynomialOperator f * creatorWord v - creatorWord v * polynomialOperator f ∈
      mixedWordSpan (α := α) (2 * r - 2) := by
  rw [polynomial_word_commutator, ← normalOrderTerms_sum]
  apply list_sum_mem
  intro A hA
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hA
  exact mixedWordSpan_mono (normalOrderTerms_totalDegree_le f r hf v hv t ht)
    (normalOrderTerm_mem_span t)

/-- A width-independent coefficient constant exists for every *derived*
finite word combination. Its existence follows by finite-span induction. -/
theorem mixedWordSpan_uniform_bound {d : ℕ} {A : Module.End ℂ (SectorProduct α)}
    (hA : A ∈ mixedWordSpan d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H n : ℕ), 1 ≤ H → n + d ≤ H →
      ∀ (x : SectorProduct α) (B : ℝ), 0 ≤ B → (∀ k, k ≤ H → ‖x k‖ ≤ B) →
        ‖A x n‖ ≤ C * Real.sqrt (H : ℝ) ^ d * B := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨v, hv, rfl⟩ := hA
      refine ⟨1, zero_le_one, ?_⟩
      intro H n hH hn x B hB hx
      have hword := mixedWord_norm_le v H n x B hB hx (by omega)
      have hs : 1 ≤ Real.sqrt (H : ℝ) := by
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hH)
      simpa only [one_mul] using hword.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs hv) hB)
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro H n hH hn x B hB hx
      simp
  | add A B hA hB ihA ihB =>
      obtain ⟨C, hC, hCA⟩ := ihA
      obtain ⟨D, hD, hDB⟩ := ihB
      refine ⟨C + D, add_nonneg hC hD, ?_⟩
      intro H n hH hn x b hb hx
      change ‖A x n + B x n‖ ≤ _
      calc
        _ ≤ ‖A x n‖ + ‖B x n‖ := norm_add_le _ _
        _ ≤ C * Real.sqrt (H : ℝ) ^ d * b + D * Real.sqrt (H : ℝ) ^ d * b :=
          add_le_add (hCA H n hH hn x b hb hx) (hDB H n hH hn x b hb hx)
        _ = _ := by ring
  | smul c A hA ih =>
      obtain ⟨C, hC, hCA⟩ := ih
      refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
      intro H n hH hn x B hB hx
      change ‖c • A x n‖ ≤ _
      rw [norm_smul]
      calc
        _ ≤ ‖c‖ * (C * Real.sqrt (H : ℝ) ^ d * B) :=
          mul_le_mul_of_nonneg_left (hCA H n hH hn x B hB hx) (norm_nonneg _)
        _ = _ := by ring

/-- A single-sector embedding never increases any component norm. -/
theorem sectorEmbedding_norm_le (N : ℕ) (x : symmetricSector (α := α) N) (k : ℕ) :
    ‖sectorEmbedding N x k‖ ≤ ‖x‖ := by
  by_cases h : k = N
  · subst k; rw [sectorEmbedding_same]
  · simp [sectorEmbedding, h]

/-- The source's uniform `C n^(r−1)` correction bound in the actual
Euclidean sector norm, with no assumed numerical estimate. -/
theorem even_span_sector_bound (r : ℕ) (A : Module.End ℂ (SectorProduct α))
    (hA : A ∈ mixedWordSpan (2 * r - 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : symmetricSector (α := α) N,
      ‖A (sectorEmbedding N x) N‖ ≤ C * (N : ℝ) ^ (r - 1) * ‖x‖ := by
  obtain ⟨C, hC, hCA⟩ := mixedWordSpan_uniform_bound hA
  let d := 2 * r - 2
  refine ⟨C * (1 + (d : ℝ)) ^ (r - 1), by positivity, ?_⟩
  intro N hN x
  have h := hCA (N + d) N (by omega) le_rfl (sectorEmbedding N x) ‖x‖ (norm_nonneg _)
    (fun k hk => sectorEmbedding_norm_le N x k)
  have hd : d = 2 * (r - 1) := by dsimp [d]; omega
  have hs : Real.sqrt ((N + d : ℕ) : ℝ) ^ d = ((N + d : ℕ) : ℝ) ^ (r - 1) := by
    rw [hd, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hs] at h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : ((N + d : ℕ) : ℝ) ≤ (1 + (d : ℝ)) * N := by
    push_cast
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc
    _ ≤ C * ((N + d : ℕ) : ℝ) ^ (r - 1) * ‖x‖ := h
    _ ≤ C * ((1 + (d : ℝ)) * N) ^ (r - 1) * ‖x‖ := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

end
end AdditiveDichotomyRebuild.MixedWordNormBounds
