import AdditiveDichotomyRebuild.NativeDesignPrimitivity
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! Actual joint-character blocks of a normal subgroup. Once simultaneous
unitary diagonal coordinates have been constructed, normality permutes the
literal common eigenspaces. All character values and block labels below
are extracted from the represented matrices themselves. -/
namespace AdditiveDichotomyRebuild.NativeNormalCharacterBlocks
open NativeDesignPrimitivity NativeDesignTensorIndecomposability
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Restriction of actual group conjugation to the actual normal subgroup. -/
def normalConjugation (A : Subgroup G) [A.Normal] (g : G) : Equiv.Perm A where
  toFun a := ⟨g*a.val*g⁻¹, Subgroup.Normal.conj_mem inferInstance a.val a.property g⟩
  invFun a := ⟨g⁻¹*a.val*g, Subgroup.Normal.conj_mem' inferInstance a.val a.property g⟩
  left_inv a := by apply Subtype.ext; simp [mul_assoc]
  right_inv a := by apply Subtype.ext; simp [mul_assoc]

/-- The permutation is induced by g⁻¹ a g on the argument of a character. -/
def characterPermutation (A : Subgroup G) [A.Normal] (g : G) : Equiv.Perm (A → ℂ) :=
  Equiv.arrowCongr (normalConjugation A g) (Equiv.refl ℂ)

def jointLabel (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : Subgroup G) (i : ι) : A → ℂ :=
  fun a => (ρ a.val).val i i

theorem diagonal_eq_jointLabel (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : Subgroup G)
    (hD : ∀ a : A, ∀ i j : ι, i ≠ j → (ρ a.val).val i j = 0) (a : A) :
    (ρ a.val).val = Matrix.diagonal (fun i => jointLabel ρ A i a) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [jointLabel]
  · simp [Matrix.diagonal_apply_ne _ hij,hD a i j hij]

/-- Each diagonal label is an actual multiplicative character of A. -/
def jointCharacter (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : Subgroup G)
    (hD : ∀ a : A, ∀ i j : ι, i ≠ j → (ρ a.val).val i j = 0) (i : ι) : A →* ℂ where
  toFun := jointLabel ρ A i
  map_one' := by simp [jointLabel]
  map_mul' a b := by
    change (ρ (a.val*b.val)).val i i = _
    rw [map_mul]
    change ((ρ a.val).val * (ρ b.val).val) i i = _
    rw [diagonal_eq_jointLabel ρ A hD a,diagonal_eq_jointLabel ρ A hD b]
    simp

/-- The coordinate blocks coincide with the actual simultaneous character
eigenvector equations, including empty character spaces. -/
theorem blockSpace_iff_joint_eigenvector (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : Subgroup G)
    (hD : ∀ a : A, ∀ i j : ι, i ≠ j → (ρ a.val).val i j = 0)
    (χ : A → ℂ) (v : ι → ℂ) :
    v ∈ blockSpace (jointLabel ρ A) χ ↔
      ∀ a : A, (ρ a.val).val.mulVec v = χ a • v := by
  classical
  constructor
  · intro hv a
    rw [diagonal_eq_jointLabel ρ A hD a]
    ext i
    by_cases hi : jointLabel ρ A i = χ
    · simp [Matrix.mulVec_diagonal,hi]
    · simp [Matrix.mulVec_diagonal,hv i hi]
  · intro hv i hi
    obtain ⟨a,ha⟩ : ∃ a : A, jointLabel ρ A i a ≠ χ a := by
      by_contra h
      push Not at h
      exact hi (funext h)
    have he := congrFun (hv a) i
    rw [diagonal_eq_jointLabel ρ A hD a] at he
    simp only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he
    exact (mul_eq_mul_right_iff.mp he).resolve_left ha

/-- Normality forces the group to permute the constructed actual joint
character eigenspaces. No block-system data is assumed. -/
theorem normal_maps_joint_blocks (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : Subgroup G) [A.Normal]
    (hD : ∀ a : A, ∀ i j : ι, i ≠ j → (ρ a.val).val i j = 0) (g : G) :
    MapsBlocks (ρ g).val (jointLabel ρ A) (characterPermutation A g) := by
  classical
  apply (mapsBlocks_iff_support _ _ _).mpr
  intro i j hij
  by_contra hne
  apply hij
  funext a
  let b : A := (normalConjugation A g).symm a
  have hmul : (ρ a.val).val * (ρ g).val = (ρ g).val * (ρ b.val).val := by
    have hg : a.val*g = g*b.val := by simp [b,normalConjugation,mul_assoc]
    calc
      _ = (ρ (a.val*g)).val := by rw [map_mul]; rfl
      _ = (ρ (g*b.val)).val := congrArg (fun x => (ρ x).val) hg
      _ = _ := by rw [map_mul]; rfl
  have he := congrArg (fun M : Matrix ι ι ℂ => M i j) hmul
  rw [diagonal_eq_jointLabel ρ A hD a,diagonal_eq_jointLabel ρ A hD b] at he
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  change jointLabel ρ A i a = jointLabel ρ A j b
  apply mul_right_cancel₀ hne
  simpa only [mul_comm] using he

/-- If the constructed character labels cannot split into a permuted
orthogonal block system, the whole normal subgroup acts by scalars. -/
theorem scalar_of_no_character_blocks (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : Subgroup G) [A.Normal] [Nonempty ι]
    (hD : ∀ a : A, ∀ i j : ι, i ≠ j → (ρ a.val).val i j = 0)
    (hprimitive : ¬ HasBlockSystem (fun g => (ρ g).val) (jointLabel ρ A)) :
    ∃ χ : A →* ℂ, ∀ a : A, (ρ a.val).val = χ a • (1 : Matrix ι ι ℂ) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  have heq : ∀ i j : ι, jointLabel ρ A i = jointLabel ρ A j := by
    intro i j
    by_contra h
    exact hprimitive ⟨⟨i,j,h⟩,fun g => ⟨characterPermutation A g,normal_maps_joint_blocks ρ A hD g⟩⟩
  refine ⟨jointCharacter ρ A hD i₀,?_⟩
  intro a
  rw [diagonal_eq_jointLabel ρ A hD a]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,
      mul_one,jointCharacter,MonoidHom.coe_mk,OneHom.coe_mk] using congrFun (heq i i₀) a
  · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply,hij]

/-- Scalar action is preserved when the actual unitary coordinates are
undone; this is an equality of the original represented matrices. -/
theorem scalar_of_unitary_conjugate (W : Matrix.unitaryGroup ι ℂ)
    (U : Matrix ι ι ℂ) (c : ℂ)
    (h : W.val * U * (W⁻¹).val = c • (1 : Matrix ι ι ℂ)) :
    U = c • (1 : Matrix ι ι ℂ) := by
  have hi : (W⁻¹).val * W.val = 1 := by
    change ((W⁻¹*W : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1
    simp
  have he := congrArg (fun M : Matrix ι ι ℂ => (W⁻¹).val * M * W.val) h
  simpa only [mul_assoc,←mul_assoc (W⁻¹).val W.val U,hi,one_mul,
    mul_smul_comm,smul_mul_assoc,mul_one] using he

end
end AdditiveDichotomyRebuild.NativeNormalCharacterBlocks
