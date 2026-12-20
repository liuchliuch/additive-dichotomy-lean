import AdditiveDichotomyRebuild.BinaryNativeFiniteWordNetMetric
import AdditiveDichotomyRebuild.BinaryFiniteAlgebraicMatrixLog
import AdditiveDichotomyRebuild.NativeRestrictedWordNet
import AdditiveDichotomyRebuild.NativeSignedWordAlgebraic
import AdditiveDichotomyRebuild.PositiveNativeWordCodec

/-! A fixed restricted net gives the numerical base case of native-word
compilation. Its words and algebraic-number programs are finite constants;
the input matrix is compared with their actual rounded values in integer
arithmetic, and the minimizing index selects a literal original gate word. -/
namespace AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet

open GateSemantics PositiveWordSubstitution PositiveNativeWordCodec NativeRestrictedWordNet
open ComputationalBitModel Computability CollectiveConservation BinaryFixedComplexMatrix
open BinaryFiniteAlgebraicMatrixLog NativeLocalMatrixLog BinaryConditionalMachine
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open FixedMatrixLogPrecision (δ δ_eq_zpow)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

structure FixedNet (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n)) (η : ℝ) where
  sizePred : ℕ
  words : Fin (sizePred+1) → SignedWord G n
  lengthBound : ℕ
  mem : ∀ i, evaluateSigned (words i) ∈ H
  length_le : ∀ i, (words i).length ≤ lengthBound
  covers : ∀ U ∈ H, ∃ i, ‖U - evaluateSigned (words i)‖ < η

private theorem exists_fixedNet (G : GateLibrary) (n : ℕ) (H : Submonoid (QubitMatrix n))
    (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (η : ℝ) (hη : 0 < η) : Nonempty (FixedNet G n H η) := by
  classical
  obtain ⟨s, N, hs, hcover⟩ := compact_restricted_word_net G n H
    (closed_unitary_isCompact H hclosed hunitary) hdense η hη
  obtain ⟨w, hw, _⟩ := hcover 1 H.one_mem
  obtain ⟨k, hk⟩ : ∃ k, s.card = k+1 :=
    ⟨s.card-1, by have hp := Finset.card_pos.mpr ⟨w,hw⟩; omega⟩
  let e : s ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hk)
  refine ⟨⟨k, fun i => (e.symm i).val, N, fun i => (hs _ (e.symm i).property).1,
    fun i => (hs _ (e.symm i).property).2, ?_⟩⟩
  intro U hU
  obtain ⟨v, hv, hdist⟩ := hcover U hU
  refine ⟨e ⟨v,hv⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hdist

abbrev netDimension (n : ℕ) : ℕ := Fintype.card (Bits n)

def targetValue (n : ℕ) (bits : Binary) : QubitMatrix n :=
  unindexedValue (Bits n) (rawMatrix (netDimension n) (secondPayload bits))
    ((firstPayload bits).length+2)

@[simp] theorem targetValue_pack (n : ℕ) (clock : Binary) (A : Data (netDimension n)) :
    targetValue n (pack clock ((matrixCodec (netDimension n)).put A)) =
      unindexedValue (Bits n) A (clock.length+2) := by
  simp only [targetValue,firstPayload_pack,secondPayload_pack,rawMatrix_put]

private theorem norm_indexed_sub {n : ℕ} (A B : QubitMatrix n) :
    operatorNorm (indexedMatrix A - indexedMatrix B) = ‖A-B‖ := by
  change operatorNorm (indexEquiv (Bits n) A - indexEquiv (Bits n) B) = _
  rw [← map_sub,operatorNorm_eq,StarAlgEquiv.norm_map]

variable {G : GateLibrary} {n : ℕ} {H : Submonoid (QubitMatrix n)} {η : ℝ}

private def candidateData (p : FixedNet G n H η) (i : Fin (p.sizePred+1)) (clock : Binary) :
    Data (netDimension n) :=
  BinaryFixedAlgebraicMatrix.fixedMatrixData (indexedMatrix (evaluateSigned (p.words i)))
    (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.evaluateSigned_algebraic _)) clock.length

private def candidateScore (p : FixedNet G n H η)
    (i : Fin (p.sizePred+1)) : Binary → Binary :=
  candidateOutput (indexedMatrix (evaluateSigned (p.words i)))
    (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.evaluateSigned_algebraic _))

private theorem bitPolyTime_candidateScore (p : FixedNet G n H η)
    (i : Fin (p.sizePred+1)) : BitPolyTime (candidateScore p i) :=
  bitPolyTime_candidateOutput _ _

private theorem candidateScore_formula (p : FixedNet G n H η)
    (i : Fin (p.sizePred+1)) (bits : Binary) :
    decodeNat (candidateScore p i bits) =
      matrixL1Data (rawMatrix (netDimension n) (secondPayload bits))
        (candidateData p i (firstPayload bits)) := by
  simp only [candidateScore,candidateOutput_formula,candidateData,decode_encodeNat]

def selectedIndex (p : FixedNet G n H η) (bits : Binary) : Fin (p.sizePred+1) :=
  bestIndex _ (fun i => decodeNat (candidateScore p i bits))

private theorem tableValue_exact (entries : List (ℕ × Binary)) (fallback : Binary)
    (key : ℕ) (out : Binary) (hin : (key,out) ∈ entries)
    (huniq : ∀ entry ∈ entries, entry.1 = key → entry.2 = out) :
    tableValue entries fallback key = out := by
  induction entries with
  | nil => simp at hin
  | cons entry entries ih =>
    rcases entry with ⟨i,bytes⟩
    by_cases h : key = i
    · simpa only [tableValue,ite_eq_left h] using huniq (i,bytes) (by simp) h.symm
    · have hr : (key,out) ∈ entries := by
        rcases List.mem_cons.mp hin with he | he
        · exact (h (congrArg Prod.fst he)).elim
        · exact he
      simp only [tableValue,ite_eq_right h]
      exact ih hr (fun e he => huniq e (List.mem_cons_of_mem _ he))

def fixedNetOutput (p : FixedNet G n H η) (bits : Binary) : Binary :=
  naturalLookup (List.ofFn (fun i : Fin (p.sizePred+1) =>
    (i.val,encodeSignedWord (p.words i)))) []
    (pack (indexOutput p.sizePred (candidateScore p) bits) [])

theorem bitPolyTime_fixedNetOutput (p : FixedNet G n H η) :
    BitPolyTime (fixedNetOutput p) := by
  unfold fixedNetOutput
  simpa only [Function.comp_def,pack,binaryCodec] using
    (bitPolyTime_naturalLookup _ _).comp
      ((bitPolyTime_indexOutput p.sizePred _ (bitPolyTime_candidateScore p)).pair
        (bitPolyTime_const []))

theorem fixedNetOutput_encoded (p : FixedNet G n H η) (bits : Binary) :
    fixedNetOutput p bits = encodeSignedWord (p.words (selectedIndex p bits)) := by
  simp only [fixedNetOutput,naturalLookup,firstPayload_pack,indexOutput_formula,decode_encodeNat]
  apply tableValue_exact
  · exact List.mem_ofFn.mpr ⟨selectedIndex p bits,rfl⟩
  · intro entry he hkey
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    have hj : j = selectedIndex p bits := Fin.ext hkey
    rw [hj]

def FixedNet.encodingLengthBound (p : FixedNet G n H η) : ℕ :=
  Finset.univ.sup (fun i => (encodeSignedWord (p.words i)).length)

theorem fixedNetOutput_encoded_length_le (p : FixedNet G n H η) (bits : Binary) :
    (fixedNetOutput p bits).length ≤ p.encodingLengthBound := by
  rw [fixedNetOutput_encoded]
  exact Finset.le_sup (f := fun i : Fin (p.sizePred+1) => (encodeSignedWord (p.words i)).length)
    (Finset.mem_univ (selectedIndex p bits))

private theorem candidateData_error (p : FixedNet G n H η)
    (i : Fin (p.sizePred+1)) (clock : Binary) :
    operatorNorm (matrixValue (candidateData p i clock) (clock.length+2) -
      indexedMatrix (evaluateSigned (p.words i))) ≤ (netDimension n:ℝ)^2 * δ clock.length := by
  have heq : matrixValue (candidateData p i clock) (clock.length+2) =
      BinaryFixedAlgebraicMatrix.matrixValue (candidateData p i clock) (clock.length+2) := by
    rfl
  rw [heq,δ_eq_zpow]
  exact BinaryFixedAlgebraicMatrix.fixedMatrixData_operator_error (indexedMatrix (evaluateSigned (p.words i)))
    (algebraic_indexedMatrix _ (NativeSignedWordAlgebraic.evaluateSigned_algebraic _)) clock

/-- The search error is bounded directly against any exact subgroup target
near the decoded input. The nearby word is used only in this proof. -/
theorem fixedNetOutput_approx (p : FixedNet G n H η) (bits : Binary) (U : QubitMatrix n)
    (hU : U ∈ H) :
    ‖evaluateSigned (p.words (selectedIndex p bits)) - U‖ ≤
      (2*(netDimension n:ℝ)^2+1) *
        (‖targetValue n bits - U‖ + (netDimension n:ℝ)^2 * δ (firstPayload bits).length) +
        2*(netDimension n:ℝ)^2*η := by
  obtain ⟨i, hi⟩ := p.covers U hU
  let j := selectedIndex p bits
  let clock := firstPayload bits
  let A := rawMatrix (netDimension n) (secondPayload bits)
  let m := clock.length+2
  let e := ‖targetValue n bits-U‖
  let q := (netDimension n:ℝ)^2*δ clock.length
  let W (i : Fin (p.sizePred+1)) := indexedMatrix (evaluateSigned (p.words i))
  let score (i : Fin (p.sizePred+1)) : ℝ := (matrixL1Data A (candidateData p i clock):ℝ)/(2:ℝ)^m
  have hbest : score j ≤ score i := by
    have h := bestIndex_min p.sizePred (fun i => decodeNat (candidateScore p i bits)) i
    change decodeNat (candidateScore p j bits) ≤ decodeNat (candidateScore p i bits) at h
    simp only [candidateScore_formula] at h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hA : ‖matrixValue A m - indexedMatrix U‖ = e := by
    rw [← operatorNorm_eq]
    simpa only [targetValue,A,clock,m,indexedMatrix,indexEquiv_unindexedValue,e] using
      norm_indexed_sub (targetValue n bits) U
  have hW (k : Fin (p.sizePred+1)) : ‖matrixValue (candidateData p k clock) m - W k‖ ≤ q := by
    simpa only [operatorNorm_eq] using candidateData_error p k clock
  have hcover : ‖indexedMatrix U - W i‖ ≤ η := by
    rw [← operatorNorm_eq]
    exact (norm_indexed_sub U (evaluateSigned (p.words i))).le.trans hi.le
  have hscore : score i ≤ 2*(netDimension n:ℝ)^2 * (e+η+q) := by
    apply (matrixL1Data_div_le_operatorNorm A (candidateData p i clock) m).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [operatorNorm_eq]
    calc
      _ ≤ ‖matrixValue A m - indexedMatrix U‖ +
            ‖indexedMatrix U - matrixValue (candidateData p i clock) m‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e + (η+q) := by
        rw [hA]
        apply add_le_add (le_refl _)
        apply (norm_sub_le_norm_sub_add_norm_sub _ (W i) _).trans
        rw [norm_sub_rev (W i)]
        exact add_le_add hcover (hW i)
      _ = _ := by ring
  have hdist : ‖W j - indexedMatrix U‖ ≤ q + score j + e := by
    have hmid : ‖matrixValue (candidateData p j clock) m - matrixValue A m‖ ≤ score j := by
      rw [norm_sub_rev,← operatorNorm_eq]
      exact matrixL1Data_operatorNorm_le A (candidateData p j clock) m
    calc
      _ ≤ ‖W j - matrixValue (candidateData p j clock) m‖ +
            ‖matrixValue (candidateData p j clock) m - indexedMatrix U‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ q + (score j + e) := by
        rw [norm_sub_rev (W j)]
        refine add_le_add (hW j) ((norm_sub_le_norm_sub_add_norm_sub _ (matrixValue A m) _).trans ?_)
        rw [hA]
        exact add_le_add hmid (le_refl _)
      _ = _ := by ring
  rw [← norm_indexed_sub (evaluateSigned (p.words j)) U,operatorNorm_eq]
  apply hdist.trans
  calc
    _ ≤ q + (2*(netDimension n:ℝ)^2*(e+η+q)) + e :=
      add_le_add (add_le_add (le_refl _) (hbest.trans hscore)) (le_refl _)
    _ = _ := by ring

def lossCoefficient (n : ℕ) : ℝ := 2*(netDimension n:ℝ)^2+1
def inputTolerance (n : ℕ) (ε : ℝ) : ℝ := ε/(4*lossCoefficient n)
def netRadius (n : ℕ) (ε : ℝ) : ℝ := ε/(2*lossCoefficient n)

theorem lossCoefficient_pos (n : ℕ) : 0 < lossCoefficient n := by
  unfold lossCoefficient
  positivity

theorem inputTolerance_pos (n : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 < inputTolerance n ε := by
  unfold inputTolerance
  exact div_pos hε (mul_pos (by norm_num) (lossCoefficient_pos n))

private theorem exists_minimumPrecision (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k, (netDimension n:ℝ)^2 * δ k ≤ inputTolerance n ε := by
  have ht := inputTolerance_pos n ε hε
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((netDimension n:ℝ)^2 / inputTolerance n ε)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨k, ?_⟩
  rw [δ,mul_one_div]
  exact (div_le_iff₀ (by positivity)).2
    (by simpa only [mul_comm] using ((div_lt_iff₀ ht).mp hk).le)

def minimumPrecision (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  Classical.choose (exists_minimumPrecision n ε hε)

theorem minimumPrecision_bound (n : ℕ) (ε : ℝ) (hε : 0 < ε) {k : ℕ}
    (hk : minimumPrecision n ε hε ≤ k) :
    (netDimension n:ℝ)^2*δ k ≤ inputTolerance n ε := by
  apply (mul_le_mul_of_nonneg_left _ (sq_nonneg (netDimension n:ℝ))).trans
    (Classical.choose_spec (exists_minimumPrecision n ε hε))
  unfold δ
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

variable (G n H)

def sourceNet (hclosed : IsClosed (H : Set (QubitMatrix n)))
    (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
    (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
    (ε : ℝ) (hε : 0 < ε) : FixedNet G n H (netRadius n ε) :=
  Classical.choice (exists_fixedNet G n H hclosed hunitary hdense _ <|
    div_pos hε (mul_pos (by norm_num) (lossCoefficient_pos n)))

variable (hclosed : IsClosed (H : Set (QubitMatrix n)))
  (hunitary : (H : Set (QubitMatrix n)) ⊆ unitary (QubitMatrix n))
  (hdense : (H : Set (QubitMatrix n)) ⊆ closure (restrictedValues G n H))
  (ε : ℝ) (hε : 0 < ε)

def netOutput : Binary → Binary := fixedNetOutput (sourceNet G n H hclosed hunitary hdense ε hε)

theorem bitPolyTime_netOutput : BitPolyTime (netOutput G n H hclosed hunitary hdense ε hε) :=
  bitPolyTime_fixedNetOutput _

theorem netOutput_length_le (bits : Binary) :
    (netOutput G n H hclosed hunitary hdense ε hε bits).length ≤
      (sourceNet G n H hclosed hunitary hdense ε hε).encodingLengthBound :=
  fixedNetOutput_encoded_length_le _ bits

theorem netOutput_canonical (bits : Binary) :
    ∃ w : SignedWord G n, netOutput G n H hclosed hunitary hdense ε hε bits = encodeSignedWord w ∧
      evaluateSigned w ∈ H ∧
      w.length ≤ (sourceNet G n H hclosed hunitary hdense ε hε).lengthBound := by
  let p := sourceNet G n H hclosed hunitary hdense ε hε
  exact ⟨p.words (selectedIndex p bits), fixedNetOutput_encoded p bits, p.mem _, p.length_le _⟩

theorem netOutput_correct (bits : Binary) (U : QubitMatrix n) (hU : U ∈ H)
    (hclock : minimumPrecision n ε hε ≤ (firstPayload bits).length)
    (hinput : ‖targetValue n bits - U‖ ≤ inputTolerance n ε) :
    ∃ w : SignedWord G n, netOutput G n H hclosed hunitary hdense ε hε bits = encodeSignedWord w ∧
      evaluateSigned w ∈ H ∧ ‖evaluateSigned w-U‖ ≤ ε ∧
      w.length ≤ (sourceNet G n H hclosed hunitary hdense ε hε).lengthBound := by
  let p := sourceNet G n H hclosed hunitary hdense ε hε
  refine ⟨p.words (selectedIndex p bits), fixedNetOutput_encoded p bits, p.mem _, ?_, p.length_le _⟩
  have hq := minimumPrecision_bound n ε hε hclock
  have hc := lossCoefficient_pos n
  have h := fixedNetOutput_approx p bits U hU
  change _ ≤ lossCoefficient n *
    (‖targetValue n bits-U‖ + (netDimension n:ℝ)^2*δ (firstPayload bits).length) +
    2*(netDimension n:ℝ)^2*netRadius n ε at h
  apply h.trans
  have hr : 0 ≤ netRadius n ε := div_nonneg hε.le (by positivity)
  calc
    _ ≤ lossCoefficient n * (inputTolerance n ε + inputTolerance n ε) +
        lossCoefficient n * netRadius n ε := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add hinput hq) hc.le) ?_
      exact mul_le_mul_of_nonneg_right (by unfold lossCoefficient; linarith) hr
    _ = ε := by
      unfold inputTolerance netRadius
      field_simp [ne_of_gt hc]
      ring

end
end AdditiveDichotomyRebuild.BinaryNativeFiniteWordNet
