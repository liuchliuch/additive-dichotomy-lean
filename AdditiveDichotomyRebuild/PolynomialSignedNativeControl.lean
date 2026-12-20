import AdditiveDichotomyRebuild.NativeCircuitCleanBlock
import AdditiveDichotomyRebuild.SignedWordCommutatorStability

/-! Polynomial signed-word flow families yield clean forward native
families without auxiliary qubits. This result bounds word length and
leaves the bit complexity of encoded compilation to a separate analysis. -/
namespace AdditiveDichotomyRebuild.PolynomialSignedNativeControl

open GateSemantics WeakCompressionBounds PositiveWordSubstitution
  SignedWordCommutatorStability NativeCircuitCleanBlock
  NativePolynomialCleanControl NativeFreshAncillaComposition
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {n : ℕ}

/-- A family of literal signed native words, with uniform polynomial length
on each bounded time interval. All inverses will be replaced internally. -/
def PolynomialSignedFlow (G : GateLibrary) (A : Operator (Bits n)) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C d : ℕ,
    ∀ t : ℝ, |t| ≤ T → ∀ k : ℕ, 0 < k →
      ∃ w : SignedWord G n,
        ‖wordOperator w - NormedSpace.exp (t • A)‖ ≤ 1 / (k + 1 : ℝ) ∧
        w.length ≤ C * (k + 1) ^ d

theorem positive_resource_bound (a B d e k l : ℕ) (hk : 0 < k)
    (hl : l ≤ a * k ^ d) :
    l * B * (((l + 1) * k) ^ e) ≤
      (a * B * (a + 1) ^ e) * k ^ (d + (d + 1) * e) := by
  have hone : 1 ≤ k ^ d := one_le_pow₀ hk
  have hplus : l + 1 ≤ (a + 1) * k ^ d := by nlinarith
  calc
    _ ≤ (a * k ^ d) * B * ((((a + 1) * k ^ d) * k) ^ e) := by gcongr
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      ring

/-- Native inverse substitution at half the final error budget preserves
a polynomial word bound and yields a literal zero-auxiliary block. -/
theorem polynomial_native_of_signed (A : Operator (Bits n))
    (hA : A ∈ skewAdjoint (Operator (Bits n)))
    (hF : PolynomialSignedFlow G A) : PolynomialNativeCleanGenerator G A := by
  refine ⟨hA, ?_⟩
  intro T hT
  obtain ⟨C,d,hfamily⟩ := hF T hT
  let a := C * 3 ^ d
  let B := libraryConstant G
  let e := libraryDegree G
  refine ⟨a * B * (a + 1) ^ e, d + (d + 1) * e, ?_⟩
  intro t ht k hk
  obtain ⟨w,hw,hlen⟩ := hfamily t ht (2*k) (by omega)
  obtain ⟨c,hc,_,herr⟩ := exists_positive_circuit G w k hk
  have hlen' : w.length ≤ a * k ^ d := by
    calc
      w.length ≤ C * (2*k+1)^d := hlen
      _ ≤ C * (3*k)^d := by gcongr; omega
      _ = a * k^d := by simp only [a,mul_pow]; ring
  have hcost : c.length ≤ (a * B * (a + 1) ^ e) * k ^ (d + (d + 1) * e) :=
    hc.trans (positive_resource_bound a B d e k w.length hk hlen')
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hbudget : 1 / ((2*k : ℕ)+1 : ℝ) ≤ (1 / (k : ℝ)) / 2 := by
    push_cast
    calc
      (1 : ℝ) / (2 * k + 1) ≤ 1 / (2 * k) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      _ = _ := by ring
  have hreplace : ‖(ofCircuit c).operator - wordOperator w‖ < (1 / (k : ℝ)) / 2 := by
    simpa only [ofCircuit_operator, wordOperator, ← map_sub] using herr
  refine ⟨ofCircuit c, ⟨1,norm_one,?_⟩,hcost,?_⟩
  · rw [one_smul]
    calc
      _ ≤ ‖(ofCircuit c).operator-wordOperator w‖ +
          ‖wordOperator w-NormedSpace.exp (t • A)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / (k : ℝ) := by
        have hword := hw.trans hbudget
        linarith
  · exact Nat.zero_le _

end
end AdditiveDichotomyRebuild.PolynomialSignedNativeControl
