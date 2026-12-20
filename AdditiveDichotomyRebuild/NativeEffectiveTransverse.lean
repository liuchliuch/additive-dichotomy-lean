import AdditiveDichotomyRebuild.NativeTransversePolynomialSoundness
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlSlicing
import AdditiveDichotomyRebuild.NativeEffectiveCleanControlBracket

/-! Effective soundness of transverse reduction. The fixed recipe is
interpreted up to a nonzero real scale. Its arbitrary normalizations are
used only in equalities, and no numerical approximation to them is supplied
to any control program. -/
namespace AdditiveDichotomyRebuild.NativeEffectiveTransverse

open GateSemantics NativeEffectiveCleanControl NativeCleanBlockPlacement
open WeakCompressionBounds NativeFreshAncillaComposition NativePolynomialCleanCompression
open NativeInversePlacement NativeTransversePolynomialSoundness NativeTransversePlacementCoordinates
open TransverseControlReduction EncodedNativeLieControls
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def commonTail {n : ℕ} (A : QubitMatrix (n+1)) (i : Fin (n+1)) (s : Bits n) :
    QubitMatrix 2 :=
  pinTail (hermitianBracket (firstOverlap A i) (secondOverlap A i)) s

def commonHead {n : ℕ} (A : QubitMatrix (n+1)) (i : Fin (n+1)) : QubitMatrix (n+n) :=
  pinHeadQubits (hermitianBracket (firstTailOverlap A i) (secondTailOverlap A i)) 0

theorem hermitianBracket_smul_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (A B : Matrix ι ι ℂ) :
    hermitianBracket (c • A) (c • B) = (c*c) • hermitianBracket A B := by
  simp only [hermitianBracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul,
    mul_assoc,mul_left_comm]
  rw [mul_comm Complex.I c]

theorem commonTail_smul {n : ℕ} (c : ℂ) (A : QubitMatrix (n+1))
    (i : Fin (n+1)) (s : Bits n) :
    commonTail (c • A) i s = (c*c) • commonTail A i s := by
  have hf : firstOverlap (c • A) i = c • firstOverlap A i := by
    ext y x
    simp only [firstOverlap,Matrix.smul_apply,smul_ite,smul_zero]
  have hs : secondOverlap (c • A) i = c • secondOverlap A i := by
    ext y x
    simp only [secondOverlap,Matrix.smul_apply,smul_ite,smul_zero]
  unfold commonTail
  rw [hf,hs,hermitianBracket_smul_both]
  rfl

theorem commonHead_smul {n : ℕ} (c : ℂ) (A : QubitMatrix (n+1)) (i : Fin (n+1)) :
    commonHead (c • A) i = (c*c) • commonHead A i := by
  have hf : firstTailOverlap (c • A) i = c • firstTailOverlap A i := by
    ext y x
    simp only [firstTailOverlap,Matrix.smul_apply,smul_ite,smul_zero]
  have hs : secondTailOverlap (c • A) i = c • secondTailOverlap A i := by
    ext y x
    simp only [secondTailOverlap,Matrix.smul_apply,smul_ite,smul_zero]
  unfold commonHead
  rw [hf,hs,hermitianBracket_smul_both]
  rfl

theorem commonTail_zero {n : ℕ} (i : Fin (n+1)) (s : Bits n) :
    commonTail 0 i s = 0 := by
  simpa only [zero_smul,zero_mul] using commonTail_smul 0 (0 : QubitMatrix (n+1)) i s

theorem commonHead_zero {n : ℕ} (i : Fin (n+1)) :
    commonHead 0 i = 0 := by
  simpa only [zero_smul,zero_mul] using commonHead_smul 0 (0 : QubitMatrix (n+1)) i

theorem exchangePorts_zero {n : ℕ} (i j : Fin n) :
    exchangePorts (0 : QubitMatrix n) i j = 0 := by
  ext y x
  rfl

/-- Actual placement in the Hermitian convention used by the recipe. -/
theorem skewPlace {G : GateLibrary} {k n : ℕ} (p : Placement k n) {A : QubitMatrix k}
    (hA : Generator G (skewOperator A)) : Generator G (skewOperator (place p A)) := by
  have h := Generator.place p hA
  unfold skewOperator at h ⊢
  rwa [operatorPlacement_matrix,place_smul] at h

theorem skewHermitianBracket {G : GateLibrary} {n : ℕ} {A B : QubitMatrix n}
    (hA : Generator G (skewOperator A)) (hB : Generator G (skewOperator B)) :
    Generator G (skewOperator (hermitianBracket A B)) := by
  change Generator G (skewOperator (DualRailHopping.bracket A B))
  rw [skewOperator_bracket]
  exact hA.bracket hB

theorem skewBlock {G : GateLibrary} {n q : ℕ} (a : Bits q) {A : QubitMatrix (n+q)}
    (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (computationalBlock (splitMatrix A) a)) := by
  have h := Generator.compress a hA
  unfold skewOperator at h ⊢
  rw [operatorSplitEquiv_toEuclideanCLM,compression_eq_computationalBlock] at h
  exact h

theorem skewExchangeAdd {G : GateLibrary} {n : ℕ} {A : QubitMatrix n}
    (i j : Fin n) (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (A + exchangePorts A i j)) := by
  rw [exchangePorts_eq_place,skewOperator_add]
  exact hA.add (skewPlace (Equiv.swap i j).toEmbedding hA)

theorem skewCommonTail {G : GateLibrary} {n : ℕ} {A : QubitMatrix (n+1)}
    (i : Fin (n+1)) (s : Bits n) (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (commonTail A i s)) := by
  unfold commonTail
  rw [pinTail_coordinates]
  apply skewBlock
  rw [reindex_hermitianBracket,firstOverlap_coordinates,secondOverlap_coordinates]
  exact skewHermitianBracket (skewPlace (firstPorts i) hA) (skewPlace (secondPorts i) hA)

theorem skewCommonHead {G : GateLibrary} {n : ℕ} {A : QubitMatrix (n+1)}
    (i : Fin (n+1)) (hA : Generator G (skewOperator A)) :
    Generator G (skewOperator (commonHead A i)) := by
  unfold commonHead
  rw [pinHeadQubits_coordinates]
  apply Generator.skewOrderedCompression
  rw [reindex_hermitianBracket,firstTailOverlap_coordinates,secondTailOverlap_coordinates]
  exact skewHermitianBracket (skewPlace (firstTailPorts i) hA) (skewPlace (secondTailPorts i) hA)

/-- Interpret the original recipe without executing any scalar
normalization. Only the matrix equalities use the recipe's real scalars. -/
theorem recipe_up_to_scale (P : (n : ℕ) → QubitMatrix n → Prop)
    (hEx : ∀ {n} {A : QubitMatrix n} (i j : Fin n), P n A → P n (A + exchangePorts A i j))
    (hTail : ∀ {n} {A : QubitMatrix (n+1)} (i : Fin (n+1)) (s : Bits n),
      P (n+1) A → P 2 (commonTail A i s))
    (hHead : ∀ {n} {A : QubitMatrix (n+1)} (i : Fin (n+1)),
      P (n+1) A → P (n+n) (commonHead A i))
    {m n : ℕ} {A : QubitMatrix m} {B : QubitMatrix n} (hA : P m A)
    (r : TransverseMatrixRecipe A B) (hB : B ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ P n ((c : ℂ) • B) := by
  induction r with
  | initial =>
    refine ⟨1,one_ne_zero,?_⟩
    simpa only [Complex.ofReal_one,one_smul] using hA
  | @scale n B c _ ih =>
    have hprev : B ≠ 0 := by
      intro h
      exact hB (by rw [h,smul_zero])
    have hc : c ≠ 0 := by
      intro h
      exact hB (by rw [h,Complex.ofReal_zero,zero_smul])
    obtain ⟨scale,hscale,h⟩ := ih hprev
    refine ⟨scale/c,div_ne_zero hscale hc,?_⟩
    rw [smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hc]
    exact h
  | @exchangeAdd n B i j _ ih =>
    have hprev : B ≠ 0 := by
      intro h
      exact hB (by rw [h,exchangePorts_zero,add_zero])
    obtain ⟨c,hc,h⟩ := ih hprev
    refine ⟨c,hc,?_⟩
    rw [smul_add,← exchangePorts_smul]
    exact hEx i j h
  | @commonTail n B i s _ ih =>
    have hprev : B ≠ 0 := by
      intro h
      exact hB (by change commonTail B i s = 0; rw [h,commonTail_zero])
    obtain ⟨c,hc,h⟩ := ih hprev
    refine ⟨c*c,mul_ne_zero hc hc,?_⟩
    have ht := hTail i s h
    rw [commonTail_smul,← Complex.ofReal_mul] at ht
    exact ht
  | @commonHead n B i _ ih =>
    have hprev : B ≠ 0 := by
      intro h
      exact hB (by change commonHead B i = 0; rw [h,commonHead_zero])
    obtain ⟨c,hc,h⟩ := ih hprev
    refine ⟨c*c,mul_ne_zero hc hc,?_⟩
    have ht := hHead i h
    rw [commonHead_smul,← Complex.ofReal_mul] at ht
    exact ht

theorem hopping_imag_entry :
    (DualRailHopping.hopping (DualRailHopping.code 0) (DualRailHopping.code 1)).im = 2 := by
  rw [DualRailHopping.hopping_on_code]
  simp [OneSitePauliAlgebra.pauliY,Matrix.smul_apply,smul_eq_mul,Complex.mul_im]

theorem hopping_ne_zero : DualRailHopping.hopping ≠ 0 := by
  intro h
  have he := hopping_imag_entry
  rw [h,Matrix.zero_apply,Complex.zero_im] at he
  norm_num at he

/-- Under the actual effective source premise, the original transverse
alternative gives either its homogeneous axis or nonzero hopping control.
No additional coefficient approximator is required for the latter. -/
theorem effective_transverse_alternatives {G : GateLibrary} {n : ℕ} {A : QubitMatrix (n+2)}
    (hT : ComputationalSlicing.IsTransverse A) (hH : A.conjTranspose = A) (hne : A ≠ 0)
    (hA : Generator G (skewOperator A)) :
    (∃ (c : ℝ) (P : UnaryMatrix), c ≠ 0 ∧ IsEquatorialAxis P ∧
      A = (c : ℂ) • PauliSamplingCoordinates.tensor (fun _ : Fin (n+2) => P)) ∨
      (∃ c : ℝ, c ≠ 0 ∧ Generator G (skewOperator ((c : ℂ) • DualRailHopping.hopping))) := by
  rcases transverse_alternatives hT hH hne with h | r
  · exact Or.inl h
  · exact Or.inr (recipe_up_to_scale
      (fun _ M => Generator G (skewOperator M))
      (fun {_ _} => skewExchangeAdd) (fun {_ _} => skewCommonTail) (fun {_ _} => skewCommonHead)
      hA r hopping_ne_zero)

end
end AdditiveDichotomyRebuild.NativeEffectiveTransverse
