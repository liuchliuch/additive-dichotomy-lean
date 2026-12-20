import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLThreeField
import AdditiveDichotomyRebuild.NativePSLRootOppositeWeights

/-! At the minimum row degree a block-Levi involution exchanges a
nonzero rank-one Fourier projector and its opposite. This excludes an
actual alternating invariant form in characteristic zero. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open CFSG.Blueprint CFSG.RankThree.GF2n.Stroth80 CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.SpecialLinear
open NativeResidualAlmostSimple AddChar
open scoped Matrix MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] {m : ℕ}

private def oppositeDiagonal (i j : Fin (m+1)) (x : Fin (m+1)) : F :=
  if x=i then -1 else if x=j then -1 else 1

private def oppositeLevi {i j : Fin (m+1)} (hij : i ≠ j) : SL(m+1,F) :=
  ⟨Matrix.diagonal (oppositeDiagonal i j),by
    rw [Matrix.det_diagonal]
    have hprod (x : Fin (m+1)) : oppositeDiagonal i j x =
        (if x=i then -(1:F) else 1)*(if x=j then -(1:F) else 1) := by
      unfold oppositeDiagonal
      by_cases hi : x=i
      · subst x
        simp [hij]
      · simp [hi]
    simp_rw [hprod,Finset.prod_mul_distrib]
    simp⟩

private theorem oppositeLevi_sq {i j : Fin (m+1)} (hij : i ≠ j) :
    oppositeLevi (F := F) hij*oppositeLevi (F := F) hij = 1 := by
  apply SpecialLinearGroup.coeMonoidHom_injective
  change Matrix.diagonal (oppositeDiagonal i j) * Matrix.diagonal (oppositeDiagonal i j) =
    (1 : Matrix (Fin (m+1)) (Fin (m+1)) F)
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext x
  unfold oppositeDiagonal
  split_ifs <;> simp

private theorem oppositeLevi_mulVec {i j : Fin (m+1)} (hij : i ≠ j) :
    ((oppositeLevi (F := F) hij : SL(m+1,F)) : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ
      (Pi.single i (1:F)) = -(Pi.single i (1:F)) := by
  change Matrix.diagonal (oppositeDiagonal i j) *ᵥ Pi.single i (1:F) = _
  ext x
  rw [Matrix.mulVec_diagonal]
  by_cases h : x=i
  · subst x
    simp [oppositeDiagonal]
  · simp [oppositeDiagonal,h]

private def rowFourierMat (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : SL(m+2,F) →* G) (w : LineRow m F) : Mat ι :=
  (Fintype.card (LineRow m F) : ℂ)⁻¹ • ∑ t : LineRow m F,
    AddChar.FiniteField.primitiveChar_to_Complex F (-(t ⬝ᵥ w)) •
      (ρ (β (slRowTranslation t))).val

private theorem toLin_rowFourierMat (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : SL(m+2,F) →* G) (w : LineRow m F) :
    Matrix.toLin' (rowFourierMat ρ β w) =
      slRowFourier ((MultiplicityBellForms.representation ρ).comp β) w := by
  simp only [rowFourierMat,slRowFourier,map_smul,map_sum]
  rfl

private theorem rowFourierMat_formAdjoint (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : SL(m+2,F) →* G) (w : LineRow m F) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose = (B : Mat ι)) :
    formAdjoint B (rowFourierMat ρ β w) = rowFourierMat ρ β (-w) := by
  let u := matrixUnitHom ρ
  have he (t : LineRow m F) : formAdjoint B (ρ (β (slRowTranslation t))).val =
      (ρ (β (slRowTranslation (-t)))).val := by
    change formAdjoint B (u (β (slRowTranslation t)) : Mat ι) =
      (u (β (slRowTranslation (-t))) : Mat ι)
    have hInv : (slRowTranslation t)⁻¹ = slRowTranslation (-t) :=
      (slRowTranslationHom (m := m) (F := F)).map_inv (Multiplicative.ofAdd t) |>.symm
    rw [formAdjoint_representation u B hB,← map_inv β,hInv]
  unfold rowFourierMat
  simp only [map_smul,map_sum,he]
  apply congrArg ((Fintype.card (LineRow m F) : ℂ)⁻¹ • ·)
  simpa only [Equiv.neg_apply,_root_.neg_dotProduct,_root_.dotProduct_neg,neg_neg] using
    ((Equiv.neg (LineRow m F)).bijective.sum_comp
      (fun t => AddChar.FiniteField.primitiveChar_to_Complex F (-(t ⬝ᵥ (-w))) •
        (ρ (β (slRowTranslation t))).val))

/-- If the original lifted row radical is nontrivial at the minimum row
degree, its invariant tensor cannot be skew-symmetric. -/
theorem no_skew_tensor_at_minimum_psl_row_degree
    (hm : 1 ≤ m) (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : SL(m+2,F) →* G)
    (hn : ∃ t : LineRow m F,
      ((MultiplicityBellForms.representation ρ).comp β) (slRowTranslation t) ≠ 1)
    (hD : Fintype.card ι = (Fintype.card F)^(m+1)-1) (B : MatUnit ι)
    (hSkew : (B : Mat ι).transpose = -(B : Mat ι))
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose = (B : Mat ι)) : False := by
  classical
  let i : Fin (m+1) := ⟨0,by omega⟩
  let j : Fin (m+1) := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => by cases congrArg Fin.val h
  let A := oppositeLevi (F := F) hij
  let g := β (embedSucc m F A)
  let U := matrixUnitHom ρ g
  let w : LineRow m F := Pi.single i 1
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let P := rowFourierMat ρ β w
  let Q := rowFourierMat ρ β (-w)
  have hAct : (A : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ w = -w := oppositeLevi_mulVec hij
  have hU : U*U=1 := by
    change matrixUnitHom ρ (β (embedSucc m F A)) *
      matrixUnitHom ρ (β (embedSucc m F A)) = 1
    rw [← map_mul,← map_mul,← map_mul,oppositeLevi_sq,map_one,map_one,map_one]
  have hSwap : (U : Mat ι)*Q = P*(U : Mat ι) := by
    apply Matrix.toLin'.injective
    change Matrix.toLin' ((U : Mat ι)*rowFourierMat ρ β (-w)) =
      Matrix.toLin' (rowFourierMat ρ β w*(U : Mat ι))
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,toLin_rowFourierMat,toLin_rowFourierMat]
    have hAction := slRowFourier_mul_embedSucc σ A (-w)
    rw [Matrix.mulVec_neg,hAct,neg_neg] at hAction
    have hσU : σ (embedSucc m F A)=Matrix.toLin' (U:Mat ι) := rfl
    simpa only [hσU,Module.End.mul_eq_comp] using hAction.symm
  have hRank : P.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toLin P (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι),Matrix.toLin_eq_toLin']
    change finrank ℂ (Matrix.toLin' (rowFourierMat ρ β w)).range = 1
    rw [toLin_rowFourierMat]
    exact slRow_weight_rank_one_of_minimum hm σ hn
      (by simpa only [Module.finrank_fintype_fun_eq_card] using hD)
      (Pi.single_ne_zero_iff.mpr one_ne_zero)
  exact no_alternating_tensor_of_opposite_rank_one_weights B U P Q hSkew (hB g) hU
    (rowFourierMat_formAdjoint ρ β w B hB) hSwap hRank


/-- The one remaining field of order three has no general-degree
moment-three image either: the line-minimum degree forces a symmetric
form and its projective order excludes that form. -/
theorem no_psl_three_field_of_general_moment_three [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hModel : LieModel A.simpleSubgroup .PSL n 3 1) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hFive,hD⟩ := psl_three_field_form_degree_eq_row_minimum ρ hρ hd B hB₀ hB hm A hn hModel
  obtain ⟨⟨U,rfl⟩,hSig⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hm
  rcases hSig with hSym | hSkew
  · exact no_psl_three_field_of_general_symmetric_form ρ hρ hd U hSym hB hm A hn hModel
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  obtain ⟨K,_,_,hK,e,b,hb,_⟩ := psl_actual_root_transport A (by omega)
    (by decide : 3 ≤ (3:ℕ)^1) (by omega) (by omega) hModel
  let β := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let t : LineRow k K := Pi.single ⟨0,by omega⟩ (1:K)
  have ht : t ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro h
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [h,map_one]
    have hx : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    have he := DFunLike.congr_fun hb (slRowTranslation t)
    change e (socleLiftProjection A (b (slRowTranslation t))) = _ at he
    rw [hx,map_one,map_one] at he
    exact projective_slRowTranslation_ne_one ht he.symm
  have hFc : Fintype.card K = 3 := Fintype.card_eq_nat_card.trans hK
  apply no_skew_tensor_at_minimum_psl_row_degree (by omega : 1 ≤ k) ρ β ⟨t,hσ⟩ _ U hSkew hB
  rw [hFc,hD,show k+2-1=k+1 by omega]

/-- General-degree form exclusion for every higher PSL model over a field
of order at least three. -/
theorem no_higher_psl_of_general_moment_three_field_ge_three [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ p^f)
    (hModel : LieModel A.simpleSubgroup .PSL n p f) : False := by
  by_cases ht : 4 ≤ p^f
  · exact no_higher_psl_of_general_moment_three ρ hρ hd B hB₀ hB hm A hn ht hModel
  have hq₃ : p^f = 3 := by omega
  have hp := hModel.admissible.1
  have hf := hModel.admissible.2.1
  have hp₃ : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (show p ∣ 3 by rw [← hq₃]; exact dvd_pow_self p (by omega))
  subst p
  have hf₁ : f = 1 := Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) (hq₃.trans (pow_one 3).symm)
  subst f
  exact no_psl_three_field_of_general_moment_three ρ hρ hd B hB₀ hB hm A hn hModel

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
