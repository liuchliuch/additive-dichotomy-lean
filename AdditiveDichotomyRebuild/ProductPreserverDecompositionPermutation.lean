import AdditiveDichotomyRebuild.ProductPreserverDecompositionNormalization

/-! The orthogonal images of the physical single flips determine a global
site permutation and explicit diagonal unary phases. -/
namespace AdditiveDichotomyRebuild.ProductPreserverDecomposition

open GateSemantics PortTensorFactorization LocalAdjointProductRigidity ProjectiveTower
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem single_injective (n : ℕ) : Function.Injective (single (n := n)) := by
  classical
  intro i j he
  by_contra hij
  have h := congrFun he i
  simp [single,vacuum,Function.update_of_ne hij] at h

theorem single_ne_vacuum {n : ℕ} (i : Fin n) : single i ≠ vacuum n := by
  intro he
  have h := congrFun he i
  simp [single,vacuum] at h

theorem norm_one_ne_zero {a : ℂ} (ha : ‖a‖=1) : a ≠ 0 := by
  intro hz
  simp [hz] at ha

/-- Distinct input flips cannot be sent into the same unary ruling: their
actual columns are orthogonal and both phase coefficients are nonzero. -/
theorem single_output_injective {n : ℕ} {R : QubitMatrix n} (hR : IsUnitary R)
    (f : Fin n → Fin n) (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖=1)
    (hcol : ∀ i y, R y (single i) = a i * (if y=single (f i) then 1 else 0)) :
    Function.Injective f := by
  classical
  intro i j hij
  by_contra hne
  have hbits : single i ≠ single j := (single_injective n).ne hne
  have hm := congrFun (congrFun hR.1 (single i)) (single j)
  change (∑ y, star (R y (single i)) * R y (single j)) = _ at hm
  have hsum : (∑ y, star (R y (single i)) * R y (single j)) = star (a i) * a j := by
    rw [Finset.sum_eq_single (single (f i))]
    · simp [hcol,hij]
    · intro y _ hy
      simp [hcol,hy]
    · simp
  rw [hsum] at hm
  have hz : star (a i) * a j = 0 := by simpa [Matrix.one_apply,hbits] using hm
  exact (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (ha i)))
    (norm_one_ne_zero (ha j))) hz

theorem exists_site_permutation {n : ℕ} {R : QubitMatrix n} (hR : IsUnitary R)
    (hcol : ∀ i : Fin n, ∃ j : Fin n, ∃ a : ℂ, ‖a‖=1 ∧
      ∀ y, R y (single i) = a * (if y=single j then 1 else 0)) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ), (∀ i, ‖a i‖=1) ∧
      ∀ i y, R y (single i) = a i * (if y=single (σ i) then 1 else 0) := by
  classical
  choose f a ha hf using hcol
  have hi := single_output_injective hR f a ha hf
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨σ,a,ha,hf⟩

def diagonalPhaseFrame (a : ℂ) (ha : ‖a‖=1) : UnaryFrame :=
  CommonUnaryFrame.phaseFrame (star a) (by
    rw [star_star,star_mul_eq_norm_sq,ha]
    norm_num)

theorem diagonalPhaseFrame_apply (a : ℂ) (ha : ‖a‖=1) (y x : Bit) :
    (diagonalPhaseFrame a ha).matrix y x =
      if y=x then (if x=0 then 1 else a) else 0 := by
  fin_cases y <;> fin_cases x <;>
    simp [diagonalPhaseFrame,CommonUnaryFrame.phaseFrame,CommonUnaryFrame.phaseCorrection]

theorem tensor_diagonalPhase_apply {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖=1)
    (y x : Bits n) :
    tensorFactors (fun i => (diagonalPhaseFrame (a i) (ha i)).matrix) y x =
      if y=x then ∏ i, (if x i=0 then 1 else a i) else 0 := by
  classical
  simp only [tensorFactors,diagonalPhaseFrame_apply,Fintype.prod_ite_zero,← funext_iff]

theorem tensor_diagonalPhase_vacuum {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖=1)
    (y : Bits n) :
    tensorFactors (fun i => (diagonalPhaseFrame (a i) (ha i)).matrix) y (vacuum n) =
      (1 : QubitMatrix n) y (vacuum n) := by
  rw [tensor_diagonalPhase_apply]
  simp [vacuum,Matrix.one_apply]

theorem tensor_diagonalPhase_single {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖=1)
    (i : Fin n) (y : Bits n) :
    tensorFactors (fun j => (diagonalPhaseFrame (a j) (ha j)).matrix) y (single i) =
      a i * (if y=single i then 1 else 0) := by
  classical
  have hp : (∏ j : Fin n, if single i j=0 then (1:ℂ) else a j) = a i := by
    rw [Finset.prod_eq_single i]
    · simp [single]
    · intro j _ hji
      simp [single,Function.update_of_ne hji,vacuum]
    · simp
  rw [tensor_diagonalPhase_apply,hp]
  by_cases h : y=single i <;> simp [h]

theorem wireAction_vacuum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wireAction σ (vacuum n) = vacuum n := rfl

theorem wireAction_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    wireAction σ (single i) = single (σ i) := by
  classical
  funext j
  by_cases hj : j=σ i
  · subst j
    simp [wireAction,single]
  · have hi : σ.symm j ≠ i := fun he => hj (by simpa using congrArg σ he)
    simp [wireAction,single,Function.update_of_ne hi,Function.update_of_ne hj,vacuum]

/-- Constructed output-site phases, followed by the extracted physical
wire permutation, match the vacuum and all single-flip columns exactly. -/
theorem phase_permutation_columns {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖=1) :
    let V : Fin n → UnaryFrame := fun j => diagonalPhaseFrame (a (σ.symm j)) (ha (σ.symm j))
    let C := tensorFactors (fun j => (V j).matrix) * physicalPermutation σ
    (∀ y, C y (vacuum n) = (1 : QubitMatrix n) y (vacuum n)) ∧
      ∀ i y, C y (single i) = a i * (if y=single (σ i) then 1 else 0) := by
  classical
  dsimp only
  constructor
  · intro y
    rw [physicalPermutation,permutationMatrix_right_apply,wireAction_vacuum]
    exact tensor_diagonalPhase_vacuum _ _ y
  · intro i y
    rw [physicalPermutation,permutationMatrix_right_apply,wireAction_single,
      tensor_diagonalPhase_single,Equiv.symm_apply_apply]

end
end AdditiveDichotomyRebuild.ProductPreserverDecomposition
