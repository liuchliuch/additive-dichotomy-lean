import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSLMinimumSkew
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleBinaryLinear
import AdditiveDichotomyRebuild.NativePSLBinaryPointRelations

/-! For an actual binary higher-linear image the row and flag averages
force a precise degree which excludes both moment branches. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativePSLRootFlagGeometry Representation Module Matrix
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem binary_power_sub_one_rat_cast (n : ℕ) :
    (((2:ℕ)^n-1 : ℕ) : ℚ) = (2:ℚ)^n-1 := by
  rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ (2:ℕ)^n),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

private theorem no_psl_binary_small_rank
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 128 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ} (hn : n=3 ∨ n=4)
    (h : LieModel A.simpleSubgroup .PSL n 2 1) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let S := A.simpleSubgroup
  obtain ⟨hCard,_,_,_,hOut⟩ := linear_model_outer_two_part_bound S n 2 1
    (h.statedClassicalModel_of_ne_zero (by omega))
  have hOrder : Nat.card (G ⧸ Subgroup.center G) ≤ 40320 := by
    have hI : S.index ∣ 2 := by
      have hi := (index_dvd_card_outer A).trans (hOut (by omega))
      simpa using hi
    have hS : Nat.card S ≤ 20160 := by
      rcases hn with rfl | rfl <;> rw [hCard] <;> decide
    rw [← S.card_mul_index]
    exact Nat.mul_le_mul hS (Nat.le_of_dvd (by decide) hI)
  have hQpos : (0:ℝ) < Nat.card (G ⧸ Subgroup.center G) := Nat.cast_pos.mpr Nat.card_pos
  have hCard' : Fintype.card ι ^ 4 < 4*Nat.card (G ⧸ Subgroup.center G) := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hQpos)
  exact (by decide : ¬ (128:ℕ)^4 < 4*40320)
    (((Nat.pow_le_pow_left hd 4).trans_lt hCard').trans_le (Nat.mul_le_mul_left 4 hOrder))

/-- The actual represented binary line has a nontrivial radical and
a vanishing average in a fourth-moment constituent of the stated size. -/
theorem psl_binary_component_exact_row_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) [Nonempty ι] (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [Representation.IsIrreducible W.toRepresentation]
    (hMin : (Fintype.card ι:ℚ)*((Fintype.card ι:ℚ)-1)/2-1 ≤ (finrank ℂ W.toSubmodule : ℚ))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m : ℕ} (hm : 3 ≤ m) (hK : LieModel A.simpleSubgroup .PSL (m+2) 2 1)
    (hRow : ∀ {F : Type} [Field F] [Fintype F] (b : SL(m+2,F) →* G),
      (traceFree (slRowAverageMat ρ b)).val ∈ W.toSubmodule)
    (hRoot : ∀ {F : Type} [Field F] [Fintype F] (b : SL(m+2,F) →* G) (X : RootPair F (m+2)),
      (traceFree (rootAverageMat ρ b X)).val ∈ W.toSubmodule) :
    Fintype.card ι = 2*((2:ℕ)^(m+1)-1) ∧
      finrank ℂ W.toSubmodule + 2 ≤ (2^(m+2)-1)*(2^(m+1)-1) := by
  obtain ⟨F,_,_,hF,u,b,hb,hMove⟩ := psl_actual_root_transport_including_binary A (by omega)
    (by omega) (by norm_num) (by norm_num) hK
  have hCardF : Fintype.card F = 2 := Fintype.card_eq_nat_card.trans (by simpa using hF)
  let β := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let i : Fin (m+1) := ⟨0,by omega⟩
  let t : LineRow m F := Pi.single i 1
  have ht : t ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro h
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [h,map_one]
    have h₁ : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    have he := DFunLike.congr_fun hb (slRowTranslation t)
    change u (socleLiftProjection A (b (slRowTranslation t))) = _ at he
    rw [h₁,map_one,map_one] at he
    exact projective_slRowTranslation_ne_one ht he.symm
  let d := Fintype.card ι
  let a : ℚ := 2^(m+1)
  have ha : (16:ℚ) ≤ a := by
    exact (by norm_num : (16:ℚ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hExp : (2:ℚ)^(m+2)=2*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
  have hLow := slRow_degree_lower (by omega : 1 ≤ m) σ ⟨t,hσ⟩
  rw [hCardF,Module.finrank_fintype_fun_eq_card] at hLow
  have hPos : 1 ≤ (2:ℕ)^(m+1) := Nat.one_le_two_pow
  have hlo : a-1 ≤ (d:ℚ) := by
    have h : (((2:ℕ)^(m+1)-1 : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
      exact_mod_cast hLow
    simpa only [binary_power_sub_one_rat_cast,a,d] using h
  have hAvg : slRowAverage σ = 0 := by
    by_contra hnon
    obtain ⟨N,hN,hWN⟩ := psl_original_component_bound_of_row_average
      ρ W A (by omega) hK hF u b hb (slRowAverage_not_scalar σ ⟨t,hσ⟩ hnon) (hRow β)
    norm_num at hN hWN
    rw [hExp] at hN
    have hWQ : (finrank ℂ W.toSubmodule:ℚ) ≤ 2*(N:ℚ) := by exact_mod_cast hWN
    rw [hN] at hWQ
    have hProd := mul_le_mul hlo (show a-2 ≤ (d:ℚ)-1 by linarith)
      (show (0:ℚ) ≤ a-2 by linarith) (show (0:ℚ) ≤ d by positivity)
    nlinarith [hMin.trans hWQ,
      mul_nonneg (show (0:ℚ) ≤ a-16 by linarith) (show (0:ℚ) ≤ a+5 by linarith)]
  obtain ⟨k,c,hk,hD,hc⟩ := slRow_degree_data (by omega : 1 ≤ m) σ ⟨t,hσ⟩
  rw [hc hAvg,add_zero,hCardF,Module.finrank_fintype_fun_eq_card] at hD
  have hK₁ : k ≠ 1 := by
    intro h₁
    rw [h₁,mul_one,pow_succ] at hD
    have hRec := degree_lower_binary_linear_actual_rectangle ρ hρ A hm hK
    have h8 : 8 ≤ (2:ℕ)^m :=
      (by decide : 8 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) hm)
    omega
  have hUpper := (psl_actual_root_component_flag_bound_including_binary ρ hρ W A
    (by omega) (by omega) (by norm_num) (by norm_num) hK hRoot).2
  norm_num at hUpper
  rw [hExp] at hUpper
  have htwo : k=2 := by
    by_contra h₂
    have hNat := Nat.mul_le_mul_left ((2:ℕ)^(m+1)-1) (show 3 ≤ k by omega)
    rw [hD,mul_comm] at hNat
    have hD₃ : 3*(a-1) ≤ (d:ℚ) := by
      have h : ((3*((2:ℕ)^(m+1)-1) : ℕ) : ℚ) ≤ (Fintype.card ι : ℚ) := by
        exact_mod_cast hNat
      simpa only [Nat.cast_mul,Nat.cast_ofNat,binary_power_sub_one_rat_cast,a,d] using h
    have hProd := mul_le_mul hD₃ (show 3*(a-1)-1 ≤ (d:ℚ)-1 by linarith)
      (show (0:ℚ) ≤ 3*(a-1)-1 by linarith) (show (0:ℚ) ≤ d by positivity)
    nlinarith [hMin.trans hUpper,mul_pos (show (0:ℚ) < a-1 by linarith)
      (show (0:ℚ) < a-3 by linarith)]
  refine ⟨by simpa only [htwo,mul_comm] using hD.symm,?_⟩
  exact psl_binary_component_flag_bound_of_zero_row ρ W (by omega) hCardF β
    hMove ⟨t,hσ⟩ hAvg (hRoot β)

/-- No binary higher-linear socle in any large actual fourth-moment-two image. -/
theorem no_higher_binary_psl_of_general_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hK : LieModel A.simpleSubgroup .PSL n 2 1) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hn₅ : 5 ≤ n
  swap
  · exact no_psl_binary_small_rank ρ hd (by rw [hmom]; norm_num) A (by omega) hK
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  let : Representation.IsIrreducible W.toRepresentation := traceZero_irreducible ρ (by omega) hmom
  let d := Fintype.card ι
  let a : ℚ := 2^(m+1)
  have hPos : 1 ≤ (2:ℕ)^(m+1) := Nat.one_le_two_pow
  have hD : (finrank ℂ W.toSubmodule : ℚ) = (d:ℚ)^2-1 := by
    change (finrank ℂ (TraceZero ι):ℚ) = _
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    push_cast
    rfl
  have hMin : (d:ℚ)*((d:ℚ)-1)/2-1 ≤ (finrank ℂ W.toSubmodule : ℚ) := by
    rw [hD]
    nlinarith [show (0:ℚ) ≤ d by positivity,sq_nonneg (d:ℚ)]
  have hRoot {F : Type} [Field F] [Fintype F] (b : SL(m+2,F) →* G)
      (X : RootPair F (m+2)) : (traceFree (rootAverageMat ρ b X)).val ∈ W.toSubmodule :=
    (traceFree _).property
  have hDegree := (psl_binary_component_exact_row_degree ρ hρ hd W hMin A (by omega) hK
    (fun b => (traceFree (slRowAverageMat ρ b)).property) hRoot).1
  have hUpper := (psl_actual_root_component_flag_bound_including_binary ρ hρ W A
    (by omega) (by omega) (by norm_num) (by norm_num) hK hRoot).2
  have he : (2:ℚ)^(m+2)=2*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
  have hDegreeQ : (d:ℚ) = 2*(a-1) := by
    have h : (Fintype.card ι : ℚ) = ((2*((2:ℕ)^(m+1)-1) : ℕ) : ℚ) := by
      exact_mod_cast hDegree
    simpa only [Nat.cast_mul,Nat.cast_ofNat,binary_power_sub_one_rat_cast,a,d] using h
  have ha : (16:ℚ) ≤ a :=
    (by norm_num : (16:ℚ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  norm_num at hUpper
  rw [hD,hDegreeQ,he] at hUpper
  nlinarith [mul_pos (show (0:ℚ) < a-1 by linarith) (show (0:ℚ) < a-2 by linarith)]


/-- No binary higher-linear socle in any large actual fourth-moment-three
image with its original nondegenerate invariant tensor. -/
theorem no_higher_binary_psl_of_general_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 128 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 3 ≤ n) (hK : LieModel A.simpleSubgroup .PSL n 2 1) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hn₅ : 5 ≤ n
  swap
  · exact no_psl_binary_small_rank ρ hd (by rw [hmom]; norm_num) A (by omega) hK
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB₀ hB hmom
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with hs | hs
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hs⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hs⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  let : Representation.IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) u hsC hsB hB hmom
  let d := Fintype.card ι
  have hWD : (finrank ℂ W.toSubmodule:ℚ) = (d:ℚ)*((d:ℚ)+(s:ℚ))/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless u hsC₂ hsB
  have hMin : (d:ℚ)*((d:ℚ)-1)/2-1 ≤ (finrank ℂ W.toSubmodule:ℚ) := by
    rw [hWD]
    have hsQ : (-1:ℚ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
    nlinarith [show (0:ℚ) ≤ d by positivity,
      mul_nonneg (show (0:ℚ) ≤ d by positivity) (show (0:ℚ) ≤ (s:ℚ)+1 by linarith)]
  have hMem (M : Mat ι) (hM : formAdjoint u M = M) :
      (traceFree M).val ∈ W.toSubmodule := by
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    change formAdjoint u (M-(Matrix.trace M/(d:ℂ)) • 1) =
      M-(Matrix.trace M/(d:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,hM]
  have hRow {F : Type} [Field F] [Fintype F] (b : SL(m+2,F) →* G) :
      (traceFree (slRowAverageMat ρ b)).val ∈ W.toSubmodule :=
    hMem _ (slRowAverageMat_formAdjoint_fixed ρ b u hB)
  have hRoot {F : Type} [Field F] [Fintype F] (b : SL(m+2,F) →* G)
      (X : RootPair F (m+2)) : (traceFree (rootAverageMat ρ b X)).val ∈ W.toSubmodule :=
    hMem _ (rootAverageMat_formAdjoint_fixed ρ b X u hB)
  obtain ⟨hDegree,hRank⟩ :=
    psl_binary_component_exact_row_degree ρ hρ hd W hMin A (by omega) hK hRow hRoot
  rcases hs with hs | hs
  · let a : ℚ := 2^(m+1)
    have ha : (16:ℚ) ≤ a :=
      (by norm_num : (16:ℚ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hExp : (2:ℚ)^(m+2)=2*a := by rw [show m+2=m+1+1 by omega,pow_succ]; ring
    have hPos : 1 ≤ (2:ℕ)^(m+1) := Nat.one_le_two_pow
    have hDegreeQ : (d:ℚ) = 2*(a-1) := by
      have h : (Fintype.card ι : ℚ) = ((2*((2:ℕ)^(m+1)-1) : ℕ) : ℚ) := by
        exact_mod_cast hDegree
      simpa only [Nat.cast_mul,Nat.cast_ofNat,binary_power_sub_one_rat_cast,a,d] using h
    have hPos₂ : 1 ≤ (2:ℕ)^(m+2) := Nat.one_le_two_pow
    have hUpper : (finrank ℂ W.toSubmodule:ℚ)+2 ≤
        ((2:ℚ)^(m+2)-1)*(a-1) := by
      have h : ((finrank ℂ W.toSubmodule+2 : ℕ) : ℚ) ≤
          (((2^(m+2)-1)*(2^(m+1)-1) : ℕ) : ℚ) := by
        exact_mod_cast hRank
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        binary_power_sub_one_rat_cast,a] using h
    rw [hWD,hDegreeQ,hExp,hs] at hUpper
    norm_num at hUpper
    nlinarith
  · have hSkew : (u : Mat ι).transpose = -(u : Mat ι) := by
      simpa [hs] using hsB
    have hDouble := degree_lower_binary_linear_actual_rectangle_of_skew ρ hρ A
      (by omega) hK u hSkew hB
    rw [hDegree,pow_succ] at hDouble
    have h8 : 8 ≤ (2:ℕ)^m :=
      (by decide : 8 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
