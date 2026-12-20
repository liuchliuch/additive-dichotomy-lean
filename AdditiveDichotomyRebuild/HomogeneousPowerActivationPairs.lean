import AdditiveDichotomyRebuild.HomogeneousPowerActivationAlgebra

namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics OneSitePauliAlgebra
open TransverseControlReduction (hermitianBracket)
open scoped BigOperators Matrix Kronecker
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bracket_smul_right (A B : Matrix ι ι ℂ) (c : ℂ) :
    hermitianBracket A (c • B) = c • hermitianBracket A B := by
  simp only [hermitianBracket, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  exact smul_comm _ _ _

theorem bracket_of_anticommute {A B : Matrix ι ι ℂ} (h : A * B = -(B * A)) :
    hermitianBracket A B = (2 * Complex.I) • (A * B) := by
  have hr : B * A = -(A * B) := by rw [h, neg_neg]
  rw [hermitianBracket, hr]
  module

/-- Pure ring identity for the two exact nested Hermitian brackets. -/
theorem double_bracket_of_anticommute {Q Q' F : Matrix ι ι ℂ}
    (hQ : Q * F = -(F * Q)) (hQ' : Q' * F = -(F * Q'))
    (hcomm : Q * Q' = Q' * Q) :
    hermitianBracket Q' (hermitianBracket Q F) = (-4 : ℂ) • (Q' * Q * F) := by
  have ha : Q' * (Q * F) = -((Q * F) * Q') := by
    calc
      Q' * (Q * F) = Q * (Q' * F) := by rw [← mul_assoc, ← hcomm, mul_assoc]
      _ = -(Q * F * Q') := by rw [hQ', mul_neg, ← mul_assoc]
  rw [bracket_of_anticommute hQ, bracket_smul_right,
    bracket_of_anticommute ha, smul_smul]
  have hc : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by
    calc
      (2 * Complex.I) * (2 * Complex.I) = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  rw [hc, ← mul_assoc]

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The displayed order is j,u,v,remaining X sites,fresh R sites. -/
def removePairSource (V : Matrix Bit Bit ℂ) (H : Matrix α α ℂ) :
    Matrix (((Bit × Bit) × Bit) × (α × β)) (((Bit × Bit) × Bit) × (α × β)) ℂ :=
  ((V ⊗ₖ pauliX) ⊗ₖ pauliX) ⊗ₖ (H ⊗ₖ (1 : Matrix β β ℂ))

def removePairFirst (R : Matrix β β ℂ) :
    Matrix (((Bit × Bit) × Bit) × (α × β)) (((Bit × Bit) × Bit) × (α × β)) ℂ :=
  ((pauliX ⊗ₖ pauliX) ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ
    ((1 : Matrix α α ℂ) ⊗ₖ R)

def removePairSecond (R : Matrix β β ℂ) :
    Matrix (((Bit × Bit) × Bit) × (α × β)) (((Bit × Bit) × Bit) × (α × β)) ℂ :=
  ((pauliX ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ pauliX) ⊗ₖ
    ((1 : Matrix α α ℂ) ⊗ₖ R)

def removePairResult (V : Matrix Bit Bit ℂ) (H : Matrix α α ℂ) :
    Matrix (((Bit × Bit) × Bit) × (α × β)) (((Bit × Bit) × Bit) × (α × β)) ℂ :=
  ((V ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ (1 : Matrix Bit Bit ℂ)) ⊗ₖ
    (H ⊗ₖ (1 : Matrix β β ℂ))

theorem removePair_first_anticommute (a b : ℝ) (H : Matrix α α ℂ)
    (R : Matrix β β ℂ) :
    removePairFirst (α := α) R * removePairSource (β := β) (yzAxis a b) H =
      -(removePairSource (β := β) (yzAxis a b) H * removePairFirst (α := α) R) := by
  simp only [removePairFirst, removePairSource, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, DualRailHopping.XX, X_yzAxis_anticommute]
  ext ⟨⟨⟨i, u⟩, v⟩, a, r⟩ ⟨⟨⟨j, w⟩, z⟩, b, s⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]

theorem removePair_second_anticommute (a b : ℝ) (H : Matrix α α ℂ)
    (R : Matrix β β ℂ) :
    removePairSecond (α := α) R * removePairSource (β := β) (yzAxis a b) H =
      -(removePairSource (β := β) (yzAxis a b) H * removePairSecond (α := α) R) := by
  simp only [removePairSecond, removePairSource, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, DualRailHopping.XX, X_yzAxis_anticommute]
  ext ⟨⟨⟨i, u⟩, v⟩, a, r⟩ ⟨⟨⟨j, w⟩, z⟩, b, s⟩
  simp only [Matrix.kronecker_apply, Matrix.neg_apply, neg_mul]

theorem removePair_controls_commute (R : Matrix β β ℂ) :
    removePairFirst (α := α) R * removePairSecond (α := α) R =
      removePairSecond (α := α) R * removePairFirst (α := α) R := by
  simp only [removePairFirst, removePairSecond, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

/-- The two controls cancel the selected X factors, with all other matrix
entries and spectator registers retained literally. -/
theorem removePair_product (V : Matrix Bit Bit ℂ) (H : Matrix α α ℂ)
    (R : Matrix β β ℂ) (hR : R * R = 1) :
    removePairSecond (α := α) R * removePairFirst (α := α) R *
      removePairSource (β := β) V H = removePairResult (β := β) V H := by
  simp only [removePairFirst, removePairSecond, removePairSource, removePairResult,
    ← Matrix.mul_kronecker_mul, one_mul, mul_one, DualRailHopping.XX, hR]

theorem removePair_double_bracket (a b : ℝ) (H : Matrix α α ℂ)
    (R : Matrix β β ℂ) (hR : R * R = 1) :
    hermitianBracket (removePairSecond (α := α) R)
      (hermitianBracket (removePairFirst (α := α) R)
        (removePairSource (β := β) (yzAxis a b) H)) =
      (-4 : ℂ) • removePairResult (β := β) (yzAxis a b) H := by
  rw [double_bracket_of_anticommute (removePair_first_anticommute a b H R)
    (removePair_second_anticommute a b H R) (removePair_controls_commute R),
    removePair_product _ _ _ hR]

/-- The fresh register consists of exactly r Pauli X factors. -/
def xPower (r : ℕ) : QubitMatrix r := PauliSamplingCoordinates.tensor (fun _ => pauliX)

@[simp] theorem xPower_square (r : ℕ) : xPower r * xPower r = 1 := by
  rw [xPower, ← PauliSamplingCoordinates.tensor_mul]
  simp only [DualRailHopping.XX, PauliSamplingCoordinates.tensor_one]

/-- Original pair-removal formula with the fresh homogeneous X word
constructed explicitly, so no involution or cancellation oracle remains. -/
theorem homogeneous_pair_removal (a b : ℝ) (H : Matrix α α ℂ) (m : ℕ) :
    hermitianBracket (removePairSecond (α := α) (xPower (m - 2)))
      (hermitianBracket (removePairFirst (α := α) (xPower (m - 2)))
        (removePairSource (β := Bits (m - 2)) (yzAxis a b) H)) =
      (-4 : ℂ) • removePairResult (β := Bits (m - 2)) (yzAxis a b) H :=
  removePair_double_bracket a b H _ (xPower_square _)

/-- Delete only the now-identity u,v and fresh registers by fixing every
one of them to a specified complete computational endpoint. -/
def pinRemovedPair (M : Matrix (((Bit × Bit) × Bit) × (α × β))
    (((Bit × Bit) × Bit) × (α × β)) ℂ) (u v : Bit) (r : β) :
    Matrix (Bit × α) (Bit × α) ℂ :=
  fun y x => M (((y.1,u),v),(y.2,r)) (((x.1,u),v),(x.2,r))

theorem pin_removePairResult (V : Matrix Bit Bit ℂ) (H : Matrix α α ℂ)
    (u v : Bit) (r : β) :
    pinRemovedPair (removePairResult (β := β) V H) u v r = V ⊗ₖ H := by
  ext y x
  simp [pinRemovedPair, removePairResult, Matrix.kronecker_apply]

/-- Two brackets, complete endpoint pins, and the fixed real rescaling
produce exactly the matrix with two fewer X factors. -/
theorem homogeneous_pair_removal_pin (a b : ℝ) (H : Matrix α α ℂ) (m : ℕ)
    (u v : Bit) (r : Bits (m - 2)) :
    (-1 / 4 : ℂ) • pinRemovedPair
      (hermitianBracket (removePairSecond (α := α) (xPower (m - 2)))
        (hermitianBracket (removePairFirst (α := α) (xPower (m - 2)))
          (removePairSource (β := Bits (m - 2)) (yzAxis a b) H))) u v r =
      yzAxis a b ⊗ₖ H := by
  rw [homogeneous_pair_removal]
  have hs : pinRemovedPair ((-4 : ℂ) • removePairResult (β := Bits (m - 2))
      (yzAxis a b) H) u v r = (-4 : ℂ) • pinRemovedPair
      (removePairResult (β := Bits (m - 2)) (yzAxis a b) H) u v r := rfl
  rw [hs, pin_removePairResult, smul_smul]
  norm_num

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
