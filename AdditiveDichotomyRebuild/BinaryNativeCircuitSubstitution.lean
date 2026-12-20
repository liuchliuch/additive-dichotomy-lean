import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport
import AdditiveDichotomyRebuild.NativeDeterminantNormalization

/-! Apply actual local circuit compilers to an entire encoded circuit.
The source gate number selects a fixed finite program and the source
ordered ports place that program's positive word on the ambient wires. -/
namespace AdditiveDichotomyRebuild.BinaryNativeCircuitSubstitution

open GateSemantics ComputationalBitModel Computability
open NativeFreshAncillaComposition (transportCircuit transportCircuit_error)
open PositiveNativeWordCodec (applicationPayload encodeCircuit encodeCircuit_eq rawApplication)
open BinaryNativeCircuitTransport
open BinaryNativeApplicationParser (rawApplicationCodec)
open BinaryBlockDecoderMachine BinarySecondBlockDecoder
open BinaryFramedListFold (stream mapStream bitPolyTime_mapStream mapStream_stream)
open BinaryNaturalPower (pack firstPayload_pack secondPayload_pack)
open BinaryNaturalDivision (bitPolyTime_const)
open BinaryConditionalMachine (dispatchNatural bitPolyTime_dispatchNatural)
open BinaryProductEndpoint
open NativeDeterminantNormalization (normalizedLibrary normalizationScalar normalizeCircuit
  normalizeApplication circuitNormalizationScalar evaluate_normalizeCircuit)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem bitPolyTime_pack {f g : Binary → Binary} (hf : BitPolyTime f) (hg : BitPolyTime g) :
    BitPolyTime (fun bits => pack (f bits) (g bits)) := by
  simpa only [pack,binaryCodec] using hf.pair hg

private theorem dispatchNatural_known (key fallback : Binary → Binary)
    (entries : List (ℕ × (Binary → Binary))) (bits : Binary) (g : ℕ) (result : Binary)
    (hkey : decodeNat (key bits) = g) (hmem : g ∈ entries.map Prod.fst)
    (hresult : ∀ e ∈ entries, e.1 = g → e.2 bits = result) :
    dispatchNatural key fallback entries bits = result := by
  induction entries with
  | nil => simp at hmem
  | cons e es ih =>
    simp only [dispatchNatural, hkey]
    by_cases h : e.1 = g
    · rw [ite_eq_left h.symm]
      exact hresult e (by simp) h
    · rw [ite_eq_right (Ne.symm h)]
      apply ih
      · simpa only [List.map_cons,List.mem_cons,Ne.symm h,false_or] using hmem
      · exact fun e' he' => hresult e' (by simp [he'])

variable {S T : GateLibrary}

def substitutedCircuit {n : ℕ} (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (source : Circuit S n) : Circuit T n :=
  source.flatMap (fun a => transportCircuit a.placement (localCircuit a.gate))

def gateKey (bits : Binary) : Binary := firstPayload (secondPayload bits)

theorem bitPolyTime_gateKey : BitPolyTime gateKey := bitPolyTime_firstPayload.comp bitPolyTime_secondPayload

def branches (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) :
    List (ℕ × (Binary → Binary)) := List.ofFn (fun g => (g.val, compiler g ∘ firstPayload))

/-- The gate-specific program sees precisely the shared accuracy clock. -/
def selectedCompiler (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) : Binary → Binary :=
  dispatchNatural gateKey (fun _ => natCodec.put 0) (branches S compiler)

theorem bitPolyTime_selectedCompiler (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (selectedCompiler S compiler) := by
  apply bitPolyTime_dispatchNatural bitPolyTime_gateKey (bitPolyTime_const (natCodec.put 0))
  intro entry he
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
  exact (hc g).comp bitPolyTime_firstPayload

private theorem applicationPayload_portList {n : ℕ} (a : GateApplication S n) :
    applicationPayload a = block (encodeNat a.gate.val) ++ encodePlacement a.placement := rfl

theorem selectedCompiler_encoded (compiler : Fin S.size → Binary → Binary) {n : ℕ}
    (clock : Binary) (a : GateApplication S n) :
    selectedCompiler S compiler (pack clock (applicationPayload a)) = compiler a.gate clock := by
  apply dispatchNatural_known _ _ _ _ a.gate.val
  · simp only [gateKey,secondPayload_pack,applicationPayload_portList,
      firstPayload_block_append,decode_encodeNat]
  · apply List.mem_map.mpr
    exact ⟨(a.gate.val, compiler a.gate ∘ firstPayload), List.mem_ofFn.mpr ⟨a.gate, rfl⟩, rfl⟩
  · intro entry he hval
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp he
    have hg : g = a.gate := Fin.ext hval
    subst g
    simp only [Function.comp_apply,firstPayload_pack]

/-- Each expansion returns the physical gate stream alone. The total gate
count is computed from the concatenation of all expanded streams. -/
def expandApplication (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) (bits : Binary) :
    Binary :=
  afterFirstBlock (circuitTransportOutput
    (pack (afterFirstBlock (secondPayload bits)) (selectedCompiler S compiler bits)))

theorem bitPolyTime_expandApplication (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (expandApplication S compiler) := by
  have hreq := bitPolyTime_pack (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)
    (bitPolyTime_selectedCompiler S compiler hc)
  unfold expandApplication
  simpa only [Function.comp_def] using
    bitPolyTime_afterFirstBlock.comp (bitPolyTime_circuitTransportOutput.comp hreq)

theorem expandApplication_encoded (compiler : Fin S.size → Binary → Binary)
    (clock : Binary) (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (hc : ∀ g, compiler g clock = encodeCircuit (localCircuit g)) {n : ℕ}
    (a : GateApplication S n) :
    expandApplication S compiler (pack clock (applicationPayload a)) =
      stream ((transportCircuit a.placement (localCircuit a.gate)).map applicationPayload) := by
  rw [expandApplication, selectedCompiler_encoded, hc, secondPayload_pack,
    applicationPayload_portList, afterFirstBlock_block_append, circuitTransportOutput_encoded,
    encodeCircuit_eq]
  exact afterFirstBlock_block_append _ _

def expandedStream (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) (bits : Binary) : Binary :=
  flattenStream (ContextMap.output (expandApplication S compiler)
    (pack (firstPayload bits) (afterFirstBlock (secondPayload bits))))

theorem bitPolyTime_expandedStream (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (expandedStream S compiler) := by
  have hreq := bitPolyTime_pack bitPolyTime_firstPayload
    (bitPolyTime_afterFirstBlock.comp bitPolyTime_secondPayload)
  unfold expandedStream
  simpa only [Function.comp_def] using
    bitPolyTime_flattenStream.comp
      ((ContextMap.bitPolyTime_output (bitPolyTime_expandApplication S compiler hc)).comp hreq)

private theorem flatten_transported {n : ℕ}
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g)) (c : Circuit S n) :
    (c.map (fun a => stream ((transportCircuit a.placement (localCircuit a.gate)).map applicationPayload))).flatten =
      stream ((substitutedCircuit localCircuit c).map applicationPayload) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.map_cons,List.flatten_cons,ih]
    change _ = stream (((transportCircuit a.placement (localCircuit a.gate)) ++
      substitutedCircuit localCircuit c).map applicationPayload)
    simp only [List.map_append,stream,List.flatMap_append]

theorem expandedStream_encoded (compiler : Fin S.size → Binary → Binary) (clock : Binary)
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (hc : ∀ g, compiler g clock = encodeCircuit (localCircuit g)) {n : ℕ} (c : Circuit S n) :
    expandedStream S compiler (pack clock (encodeCircuit c)) =
      stream ((substitutedCircuit localCircuit c).map applicationPayload) := by
  simp only [expandedStream,firstPayload_pack,secondPayload_pack,encodeCircuit_eq,natCodec,
    afterFirstBlock_block_append,ContextMap.output_pack,flattenStream_encoded,List.map_map,
    Function.comp_def,expandApplication_encoded compiler clock localCircuit hc]
  exact flatten_transported localCircuit c

private def countTokens (bits : Binary) : Binary := flattenStream (mapStream (fun _ => [true]) bits)

private theorem bitPolyTime_countTokens : BitPolyTime countTokens :=
  bitPolyTime_flattenStream.comp (bitPolyTime_mapStream (bitPolyTime_const [true]))

private theorem countTokens_stream (items : List Binary) :
    (countTokens (stream items)).length = items.length := by
  simp only [countTokens,mapStream_stream,flattenStream_encoded]
  induction items with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_comm]

private def recount (bits : Binary) : Binary :=
  block (RationalToDyadic.lengthPayload (countTokens bits)) ++ bits

private theorem bitPolyTime_recount : BitPolyTime recount := by
  have hcount := RationalToDyadic.bitPolyTime_lengthPayload.comp bitPolyTime_countTokens
  have hblock := BinaryCodecMachine.bitPolyTime_block.comp hcount
  unfold recount
  simpa only [Function.comp_def,id_eq] using hblock.append bitPolyTime_id

def substitutionOutput (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) : Binary → Binary :=
  recount ∘ expandedStream S compiler

theorem bitPolyTime_substitutionOutput (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (substitutionOutput S compiler) :=
  bitPolyTime_recount.comp (bitPolyTime_expandedStream S compiler hc)

theorem substitutionOutput_encoded (compiler : Fin S.size → Binary → Binary) (clock : Binary)
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (hc : ∀ g, compiler g clock = encodeCircuit (localCircuit g)) {n : ℕ} (c : Circuit S n) :
    substitutionOutput S compiler (pack clock (encodeCircuit c)) =
      encodeCircuit (substitutedCircuit localCircuit c) := by
  rw [substitutionOutput,Function.comp_apply,expandedStream_encoded compiler clock localCircuit hc,
    recount,RationalToDyadic.lengthPayload_formula,countTokens_stream,List.length_map,encodeCircuit_eq]
  rfl

def rawSubstitutionOutput (S : GateLibrary) (compiler : Fin S.size → Binary → Binary) : Binary → Binary :=
  PositiveNativeWordInstance.rawCircuitOutput ∘ substitutionOutput S compiler

theorem bitPolyTime_rawSubstitutionOutput (S : GateLibrary) (compiler : Fin S.size → Binary → Binary)
    (hc : ∀ g, BitPolyTime (compiler g)) : BitPolyTime (rawSubstitutionOutput S compiler) :=
  PositiveNativeWordInstance.bitPolyTime_rawCircuitOutput.comp (bitPolyTime_substitutionOutput S compiler hc)

theorem rawSubstitutionOutput_encoded (compiler : Fin S.size → Binary → Binary) (clock : Binary)
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (hc : ∀ g, compiler g clock = encodeCircuit (localCircuit g)) {n : ℕ} (c : Circuit S n) :
    rawSubstitutionOutput S compiler (pack clock (encodeCircuit c)) =
      rawApplicationCodec.list.put ((substitutedCircuit localCircuit c).map rawApplication) := by
  simp only [rawSubstitutionOutput,Function.comp_apply,substitutionOutput_encoded compiler clock localCircuit hc,
    PositiveNativeWordInstance.rawCircuitOutput_encoded]

theorem rawSubstitutionOutput_decodes (compiler : Fin S.size → Binary → Binary) (clock : Binary)
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g))
    (hc : ∀ g, compiler g clock = encodeCircuit (localCircuit g)) {n : ℕ} (c : Circuit S n) :
    rawApplicationCodec.list.decode (rawSubstitutionOutput S compiler (pack clock (encodeCircuit c))) =
      some ((substitutedCircuit localCircuit c).map rawApplication) := by
  rw [rawSubstitutionOutput_encoded compiler clock localCircuit hc c, Codec.decode_put]

/-- Unitary telescoping on the actual ambient words, with no dependence
on the width or the placement labels. -/
theorem substitutedCircuit_error {n : ℕ}
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g)) (c : Circuit S n)
    {ε : ℝ} (he : ∀ g, ‖evaluate (localCircuit g) - S.matrix g‖ ≤ ε) :
    ‖evaluate (substitutedCircuit localCircuit c) - evaluate c‖ ≤ c.length * ε := by
  induction c with
  | nil => simp [substitutedCircuit]
  | cons a c ih =>
    have ha : ‖evaluate (transportCircuit a.placement (localCircuit a.gate)) - a.matrix‖ ≤ ε := by
      have h := transportCircuit_error a.placement (localCircuit a.gate) (S.matrix a.gate)
      rw [Matrix.l2_opNorm_toEuclideanCLM,Matrix.l2_opNorm_toEuclideanCLM, ← GateApplication.matrix] at h
      exact h.le.trans (he a.gate)
    simp only [substitutedCircuit,List.flatMap_cons,evaluate_append,evaluate_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖evaluate (substitutedCircuit localCircuit c) - evaluate c‖ +
          ‖evaluate (transportCircuit a.placement (localCircuit a.gate)) - a.matrix‖ :=
        PositiveWordSubstitution.norm_mul_sub_mul_le (evaluate_isUnitary _) (evaluate_isUnitary _)
      _ ≤ c.length * ε + ε := add_le_add ih ha
      _ = _ := by ring

theorem substitutedCircuit_normalizeCircuit {n : ℕ}
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g)) (c : Circuit S n) :
    substitutedCircuit (S := normalizedLibrary S) localCircuit (normalizeCircuit c) =
      substitutedCircuit localCircuit c := by
  simp only [substitutedCircuit,normalizeCircuit,List.flatMap_map,normalizeApplication]

/-- A compiler for determinant-normalized gates changes the source by a
single unit modulus scalar. The phase is retained explicitly here. -/
theorem substitutedCircuit_normalized_error {n : ℕ}
    (localCircuit : ∀ g : Fin S.size, Circuit T (S.arity g)) (c : Circuit S n)
    {ε : ℝ} (he : ∀ g, ‖evaluate (localCircuit g) - normalizationScalar S g • S.matrix g‖ ≤ ε) :
    ‖evaluate (substitutedCircuit localCircuit c) - circuitNormalizationScalar c • evaluate c‖ ≤ c.length * ε := by
  have h := substitutedCircuit_error (S := normalizedLibrary S) localCircuit
    (normalizeCircuit c) (fun g => he g)
  rw [substitutedCircuit_normalizeCircuit,evaluate_normalizeCircuit] at h
  simpa only [normalizeCircuit,List.length_map] using h

end
end AdditiveDichotomyRebuild.BinaryNativeCircuitSubstitution
