import AdditiveDichotomyRebuild.NativeCleanCircuitCompiler

/-! Phase-aware evaluation of the literal schedule. Fresh endpoints
multiply as operators in chronological order. The comparison carries
one product phase and the errors add at unit coefficient. -/
namespace AdditiveDichotomyRebuild.NativeCleanCircuitCompiler

open GateSemantics WeakCompressionBounds NativeFreshAncillaComposition
open NativeCleanBlockPlacement NativePolynomialCleanControl
open NativeEncodedCleanComposition (nativeBlockInstance nativeBlockInstance_amplitude)
open ComputationalBitModel
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def idealOperator {S : GateLibrary} {k n : ℕ} (A : Fin S.size → Operator (Bits k))
    (sites : List (GateSite S k n)) : Operator (Bits n) :=
  sites.foldl (fun V s => operatorPlacement s.2 (A s.1) * V) 1

@[simp] theorem idealOperator_nil {S : GateLibrary} {k n : ℕ} (A : Fin S.size → Operator (Bits k)) :
    idealOperator A ([] : List (GateSite S k n)) = 1 := rfl

private theorem foldMul_initial {α R : Type*} [Monoid R] (f : α → R) (l : List α) (V W : R) :
    l.foldl (fun U a => f a * U) (V*W) = l.foldl (fun U a => f a*U) V * W := by
  induction l generalizing V with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons,← mul_assoc]
    exact ih (f a*V)

theorem idealOperator_cons {S : GateLibrary} {k n : ℕ} (A : Fin S.size → Operator (Bits k))
    (s : GateSite S k n) (sites : List (GateSite S k n)) :
    idealOperator A (s::sites) = idealOperator A sites * operatorPlacement s.2 (A s.1) := by
  simp only [idealOperator,List.foldl_cons,mul_one]
  simpa only [one_mul] using
    foldMul_initial (fun p : GateSite S k n => operatorPlacement p.2 (A p.1)) sites 1
      (operatorPlacement s.2 (A s.1))

private theorem foldl_approximates {G S : GateLibrary} {k n : ℕ}
    (u : Fin S.size → NativeBlock G k) (A : Fin S.size → Operator (Bits k))
    {ε : ℝ} (hu : ∀ g, (u g).Approximates (A g) ε)
    (hnorm : ∀ g, ‖A g‖ ≤ 1)
    (sites : List (GateSite S k n)) (acc : NativeBlock G n) (V : Operator (Bits n))
    {δ : ℝ} (hacc : acc.Approximates V δ) (hV : ‖V‖ ≤ 1) :
    ((scheduledBlocks u sites).foldl NativeBlock.thenFresh acc).Approximates
      (sites.foldl (fun W s => operatorPlacement s.2 (A s.1) * W) V) (sites.length * ε + δ) := by
  induction sites generalizing acc V δ with
  | nil => simpa only [scheduledBlocks,List.map_nil,List.foldl_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_add]
      using hacc
  | cons s sites ih =>
    let U := operatorPlacement s.2 (A s.1)
    let b := placeBlock s.2 (u s.1)
    have hb : b.Approximates U ε := placeBlock_approximates s.2 (u s.1) _ _ (hu s.1)
    have hnew : (acc.thenFresh b).Approximates (U*V) (ε+δ) := hb.mul hacc hV
    have hnormU : ‖U‖ ≤ 1 := by unfold U; rw [operatorPlacement_norm]; exact hnorm s.1
    have hUV : ‖U*V‖ ≤ 1 :=
      (norm_mul_le _ _).trans (by simpa only [one_mul] using mul_le_mul hnormU hV (norm_nonneg _) zero_le_one)
    have h := ih (acc.thenFresh b) (U*V) hnew hUV
    change ((scheduledBlocks u sites).foldl NativeBlock.thenFresh (acc.thenFresh b)).Approximates
      (sites.foldl (fun W s => operatorPlacement s.2 (A s.1)*W) (U*V)) ((sites.length+1:ℕ)*ε+δ)
    convert h using 1
    push_cast
    ring

theorem assembled_approximates {G S : GateLibrary} {k n : ℕ}
    (u : Fin S.size → NativeBlock G k) (A : Fin S.size → Operator (Bits k))
    {ε : ℝ} (hu : ∀ g, (u g).Approximates (A g) ε)
    (hnorm : ∀ g, ‖A g‖ ≤ 1) (sites : List (GateSite S k n)) :
    (assembled u sites).Approximates (idealOperator A sites) (sites.length * ε) := by
  have hi : (NativeBlock.identity G n).Approximates (1 : Operator (Bits n)) 0 := by
    refine ⟨1,norm_one,?_⟩
    simp [NativeBlock.operator]
  simpa only [add_zero,assembled,foldBlocks,idealOperator] using
    foldl_approximates u A hu hnorm sites (NativeBlock.identity G n) 1 hi (by simp)

/-- Passing from the actual assembled endpoint block to the original
modulus and probability loses no phase information in the intermediate
comparison. The probability bound uses contractions of both blocks. -/
theorem nativeBlockInstance_endpoint_error {G : GateLibrary} {n : ℕ} (u : NativeBlock G n)
    (M : QubitMatrix n) (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ 1) {ε : ℝ}
    (he : u.Approximates (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ε) (x y : Bits n) :
    |(nativeBlockInstance u x y).modulus - ‖M y x‖| ≤ ε ∧
    |(nativeBlockInstance u x y).probability - ‖M y x‖^2| ≤ 2*ε := by
  obtain ⟨ζ,hζ,hu⟩ := he
  have ham := PositiveWordSubstitution.entry_norm_le_operator_norm (u.block - ζ • M) x y
  rw [map_sub,map_smul,← NativeBlock.operator] at ham
  change ‖u.block y x - ζ*M y x‖ ≤ _ at ham
  have h := (abs_norm_sub_norm_le (u.block y x) (ζ * M y x)).trans (ham.trans hu)
  rw [norm_mul,hζ,one_mul] at h
  let p := nativeBlockInstance u x y
  have hm : p.modulus = ‖u.block y x‖ := by
    dsimp only [p,Instance.modulus]
    rw [nativeBlockInstance_amplitude]
  have ha : p.modulus ≤ 1 := by
    rw [hm]
    exact (PositiveWordSubstitution.entry_norm_le_operator_norm u.block x y).trans u.norm_operator_le_one
  have hb : ‖M y x‖ ≤ 1 := (PositiveWordSubstitution.entry_norm_le_operator_norm M x y).trans hM
  have ha0 : 0 ≤ p.modulus := hm.symm ▸ norm_nonneg _
  have hmerr : |p.modulus - ‖M y x‖| ≤ ε := by rw [hm]; exact h
  refine ⟨hmerr,?_⟩
  calc
    |p.probability - ‖M y x‖^2| = |p.modulus - ‖M y x‖| * (p.modulus + ‖M y x‖) := by
      rw [Instance.probability_eq_modulus_sq, ← abs_of_nonneg (add_nonneg ha0 (norm_nonneg _)),← abs_mul]
      congr 1
      ring
    _ ≤ ε*2 :=
      mul_le_mul hmerr (by linarith) (add_nonneg ha0 (norm_nonneg _)) ((abs_nonneg _).trans hmerr)
    _ = 2*ε := mul_comm _ _

end
end AdditiveDichotomyRebuild.NativeCleanCircuitCompiler
