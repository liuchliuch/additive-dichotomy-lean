import AdditiveDichotomyRebuild.FiniteExponentialProducts
import AdditiveDichotomyRebuild.UnitaryCommutatorStability
import AdditiveDichotomyRebuild.PerfectBracketCoordinates

namespace AdditiveDichotomyRebuild.PerfectCommutatorCorrection
open WeakCompressionBounds LieProductFormulaBounds GroupCommutatorBounds
open FiniteExponentialProducts
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev Op := E →L[ℂ] E

/-- Signed square root, including the zero coefficient. -/
def signedRoot (c : ℝ) : ℝ := if 0≤c then Real.sqrt |c| else -Real.sqrt |c|

@[simp] theorem abs_signedRoot (c : ℝ) : |signedRoot c|=Real.sqrt |c| := by
  unfold signedRoot
  split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg |c|)]

theorem root_mul_signedRoot (c : ℝ) : Real.sqrt |c| * signedRoot c=c := by
  have hs := Real.sq_sqrt (abs_nonneg c)
  unfold signedRoot
  split_ifs with hc
  · rw [abs_of_nonneg hc] at hs ⊢
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hc)] at hs ⊢
    nlinarith

def leftGenerator (A : Op (E:=E)) (c : ℝ) : Op (E:=E) := Real.sqrt |c| • A
def rightGenerator (B : Op (E:=E)) (c : ℝ) : Op (E:=E) := signedRoot c • B

def leftFactor (A : Op (E:=E)) (c : ℝ) : Op (E:=E) := NormedSpace.exp (leftGenerator A c)
def rightFactor (B : Op (E:=E)) (c : ℝ) : Op (E:=E) := NormedSpace.exp (rightGenerator B c)

def correctionTerm (A B : Op (E:=E)) (c : ℝ) : Op (E:=E) := c • bracket A B

def localCorrection (A B : Op (E:=E)) (c : ℝ) : Op (E:=E) :=
  UnitaryCommutatorStability.commutator (leftFactor A c) (rightFactor B c)

def factorConstant (C L : ℝ) : ℝ := 2*L*Real.sqrt C
def termConstant (C L : ℝ) : ℝ := 2*C*L^2

def correctionConstant (h : ℕ) (C L : ℝ) : ℝ :=
  14*(h:ℝ)*(factorConstant C L)^3 + 3*(h:ℝ)*((h:ℝ)*termConstant C L)^2

def correctionRadius (h : ℕ) (C L : ℝ) : ℝ :=
  min 1 (min ((1/(2*(factorConstant C L+1)))^2) (1/(1+(h:ℝ)*termConstant C L)))

theorem factorConstant_nonneg {C L : ℝ} (_hC : 0≤C) (hL : 0≤L) :
    0≤factorConstant C L := by unfold factorConstant; positivity

theorem termConstant_nonneg {C L : ℝ} (hC : 0≤C) (_hL : 0≤L) :
    0≤termConstant C L := by unfold termConstant; positivity

theorem correctionRadius_pos (h : ℕ) {C L : ℝ} (hC : 0≤C) (hL : 0≤L) :
    0<correctionRadius h C L := by
  have hf := factorConstant_nonneg hC hL
  have ht := termConstant_nonneg hC hL
  unfold correctionRadius
  positivity

theorem radius_small_bounds (h : ℕ) {C L δ : ℝ} (hC : 0≤C) (hL : 0≤L)
    (hδ : 0≤δ) (hsmall : δ≤correctionRadius h C L) :
    δ≤1 ∧ factorConstant C L*Real.sqrt δ≤1/2 ∧ (h:ℝ)*termConstant C L*δ≤1 := by
  have hf := factorConstant_nonneg hC hL
  have ht := termConstant_nonneg hC hL
  unfold correctionRadius at hsmall
  have hd1 : δ≤1 := hsmall.trans (min_le_left _ _)
  have hd2 : δ≤(1/(2*(factorConstant C L+1)))^2 :=
    hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : δ≤1/(1+(h:ℝ)*termConstant C L) :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hd1,?_,?_⟩
  · have hs : Real.sqrt δ≤1/(2*(factorConstant C L+1)) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,hd2⟩
    calc
      _ ≤ (factorConstant C L+1)*Real.sqrt δ := by gcongr; linarith
      _ ≤ (factorConstant C L+1)*(1/(2*(factorConstant C L+1))) := by gcongr
      _ = 1/2 := by field_simp
  · have hn : 0≤(h:ℝ)*termConstant C L := by positivity
    calc
      _ ≤ (1+(h:ℝ)*termConstant C L)*δ := by nlinarith
      _ ≤ (1+(h:ℝ)*termConstant C L)*(1/(1+(h:ℝ)*termConstant C L)) := by gcongr
      _ = 1 := by field_simp

omit [CompleteSpace E] in
theorem generators_bracket (A B : Op (E:=E)) (c : ℝ) :
    bracket (leftGenerator A c) (rightGenerator B c)=correctionTerm A B c := by
  have hs : signedRoot c * Real.sqrt |c| = c := by rw [mul_comm,root_mul_signedRoot]
  simp only [leftGenerator,rightGenerator,correctionTerm,bracket,smul_mul_smul_comm,
    root_mul_signedRoot,hs,smul_sub]

theorem generators_skew (A B : Op (E:=E))
    (hA : A∈skewAdjoint (Op (E:=E))) (hB : B∈skewAdjoint (Op (E:=E))) (c : ℝ) :
    leftGenerator A c∈skewAdjoint (Op (E:=E)) ∧ rightGenerator B c∈skewAdjoint (Op (E:=E)) :=
  ⟨real_smul_skewAdjoint A hA _,real_smul_skewAdjoint B hB _⟩

theorem factors_unitary (A B : Op (E:=E))
    (hA : A∈skewAdjoint (Op (E:=E))) (hB : B∈skewAdjoint (Op (E:=E))) (c : ℝ) :
    leftFactor A c∈unitary (Op (E:=E)) ∧ rightFactor B c∈unitary (Op (E:=E)) := by
  let : NormedAlgebra ℚ (Op (E:=E)) := .restrictScalars ℚ ℂ _
  exact ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (generators_skew A B hA hB c).1,
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (generators_skew A B hA hB c).2⟩

theorem localCorrection_eq_groupCommutator (A B : Op (E:=E))
    (hA : A∈skewAdjoint (Op (E:=E))) (hB : B∈skewAdjoint (Op (E:=E))) (c : ℝ) :
    localCorrection A B c=groupCommutator (leftGenerator A c) (rightGenerator B c) := by
  let : NormedAlgebra ℚ (Op (E:=E)) := .restrictScalars ℚ ℂ _
  have ha := skewAdjoint.mem_iff.mp (generators_skew A B hA hB c).1
  have hb := skewAdjoint.mem_iff.mp (generators_skew A B hA hB c).2
  simp only [localCorrection,UnitaryCommutatorStability.commutator,leftFactor,rightFactor,
    NormedSpace.star_exp,ha,hb,groupCommutator]

theorem root_coefficient_bound {c C δ : ℝ} (hC : 0≤C) (hc : |c|≤C*δ) :
    Real.sqrt |c|≤Real.sqrt C*Real.sqrt δ := by
  rw [← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt hc

omit [CompleteSpace E] in
theorem generator_norm_bounds (A B : Op (E:=E)) {c C L δ : ℝ}
    (hC : 0≤C) (_hL : 0≤L) (hc : |c|≤C*δ) (ha : ‖A‖≤L) (hb : ‖B‖≤L) :
    ‖leftGenerator A c‖≤L*Real.sqrt C*Real.sqrt δ ∧
    ‖rightGenerator B c‖≤L*Real.sqrt C*Real.sqrt δ := by
  have hr := root_coefficient_bound hC hc
  constructor
  · simp only [leftGenerator,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg |c|)]
    calc
      _ ≤ (Real.sqrt C*Real.sqrt δ)*L := by gcongr
      _ = _ := by ring
  · simp only [rightGenerator,norm_smul,Real.norm_eq_abs,abs_signedRoot]
    calc
      _ ≤ (Real.sqrt C*Real.sqrt δ)*L := by gcongr
      _ = _ := by ring

theorem localCorrection_error (A B : Op (E:=E))
    (hA : A∈skewAdjoint (Op (E:=E))) (hB : B∈skewAdjoint (Op (E:=E)))
    {c C L δ : ℝ} (hC : 0≤C) (hL : 0≤L) (hδ : 0≤δ)
    (hc : |c|≤C*δ) (ha : ‖A‖≤L) (hb : ‖B‖≤L)
    (hsmall : factorConstant C L*Real.sqrt δ≤1/2) :
    ‖localCorrection A B c-NormedSpace.exp (correctionTerm A B c)‖ ≤
      14*(factorConstant C L)^3*δ*Real.sqrt δ := by
  have hn := generator_norm_bounds A B hC hL hc ha hb
  have hs : ‖leftGenerator A c‖+‖rightGenerator B c‖≤factorConstant C L*Real.sqrt δ := by
    unfold factorConstant
    nlinarith [hn.1,hn.2]
  rw [localCorrection_eq_groupCommutator A B hA hB]
  have he := groupCommutator_error _ _ (generators_skew A B hA hB c).1
    (generators_skew A B hA hB c).2 (hs.trans hsmall)
  rw [generators_bracket] at he
  calc
    _ ≤ 14*(‖leftGenerator A c‖+‖rightGenerator B c‖)^3 := he
    _ ≤ 14*(factorConstant C L*Real.sqrt δ)^3 := by gcongr
    _ = _ := by
      have hsqrt := Real.sq_sqrt hδ
      calc
        _ = 14*(factorConstant C L)^3*((Real.sqrt δ)^2)*Real.sqrt δ := by ring
        _ = _ := by rw [hsqrt]

theorem factors_near_identity (A B : Op (E:=E)) {c C L δ : ℝ}
    (hC : 0≤C) (hL : 0≤L) (hc : |c|≤C*δ) (ha : ‖A‖≤L) (hb : ‖B‖≤L)
    (hsmall : factorConstant C L*Real.sqrt δ≤1/2) :
    ‖leftFactor A c-1‖≤factorConstant C L*Real.sqrt δ ∧
    ‖rightFactor B c-1‖≤factorConstant C L*Real.sqrt δ := by
  have hn := generator_norm_bounds A B hC hL hc ha hb
  have hs : ‖leftGenerator A c‖+‖rightGenerator B c‖≤factorConstant C L*Real.sqrt δ := by
    unfold factorConstant
    nlinarith [hn.1,hn.2]
  have hx : ‖leftGenerator A c‖≤1 := by linarith [norm_nonneg (rightGenerator B c)]
  have hy : ‖rightGenerator B c‖≤1 := by linarith [norm_nonneg (leftGenerator A c)]
  constructor
  · exact (norm_exp_sub_one_le _ hx).trans (by unfold factorConstant; nlinarith [hn.1])
  · exact (norm_exp_sub_one_le _ hy).trans (by unfold factorConstant; nlinarith [hn.2])

theorem correctionTerm_norm (A B : Op (E:=E)) {c C L δ : ℝ}
    (hC : 0≤C) (hL : 0≤L) (hδ : 0≤δ)
    (hc : |c|≤C*δ) (ha : ‖A‖≤L) (hb : ‖B‖≤L) :
    ‖correctionTerm A B c‖≤termConstant C L*δ := by
  simp only [correctionTerm,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ (C*δ)*(2*L*L) := by
      apply mul_le_mul hc ((norm_bracket_le A B).trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by unfold termConstant; ring


theorem mapped_prod_unitary {ι : Type*} (xs : List ι) (F : ι→Op (E:=E))
    (hF : ∀i,F i∈unitary (Op (E:=E))) : (xs.map F).prod∈unitary (Op (E:=E)) := by
  apply (unitary _).list_prod_mem
  intro Y hY
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hY
  exact hF i

/-- Actual unitary product telescoping, with the order carried by the list. -/
theorem list_product_error_uniform {ι : Type*} (xs : List ι) (F G : ι→Op (E:=E))
    (hF : ∀i,F i∈unitary (Op (E:=E))) (hG : ∀i,G i∈unitary (Op (E:=E)))
    {e : ℝ} (he : ∀i,‖F i-G i‖≤e) :
    ‖(xs.map F).prod-(xs.map G).prod‖≤(xs.length:ℝ)*e := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hid : ((i::xs).map F).prod-((i::xs).map G).prod =
        F i*((xs.map F).prod-(xs.map G).prod)+(F i-G i)*(xs.map G).prod := by
      simp only [List.map_cons,List.prod_cons]
      noncomm_ring
    rw [hid,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖F i*((xs.map F).prod-(xs.map G).prod)‖+‖(F i-G i)*(xs.map G).prod‖ := norm_add_le _ _
      _ = ‖(xs.map F).prod-(xs.map G).prod‖+‖F i-G i‖ := by
        rw [CStarRing.norm_mem_unitary_mul _ (hF i),
          CStarRing.norm_mul_mem_unitary _ (mapped_prod_unitary xs G hG)]
      _ ≤ (xs.length:ℝ)*e+e := add_le_add ih (he i)
      _ = _ := by ring

def correctionTerms {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ) : List (Op (E:=E)) :=
  List.ofFn (fun i=>correctionTerm (A i) (B i) (c i))

def correctionProduct {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ) : Op (E:=E) :=
  (List.ofFn (fun i=>localCorrection (A i) (B i) (c i))).prod

omit [CompleteSpace E] in
theorem correctionTerms_sum {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ) :
    (correctionTerms A B c).sum=∑i,c i • bracket (A i) (B i) := by
  simp only [correctionTerms,correctionTerm,List.sum_ofFn]

theorem correctionTerms_skew {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ)
    (hA : ∀i,A i∈skewAdjoint (Op (E:=E))) (hB : ∀i,B i∈skewAdjoint (Op (E:=E))) :
    ∀Y∈correctionTerms A B c,Y∈skewAdjoint (Op (E:=E)) := by
  intro Y hY
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
  exact real_smul_skewAdjoint _ (bracket_skewAdjoint _ _ (hA i) (hB i)) (c i)

theorem correctionTerms_sumNorm {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ)
    {C L δ : ℝ} (hC : 0≤C) (hL : 0≤L) (hδ : 0≤δ)
    (hc : ∀i,|c i|≤C*δ) (ha : ∀i,‖A i‖≤L) (hb : ∀i,‖B i‖≤L) :
    sumNorm (correctionTerms A B c)≤(h:ℝ)*termConstant C L*δ := by
  simp only [sumNorm,correctionTerms,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑i:Fin h,termConstant C L*δ := Finset.sum_le_sum (fun i _=>
      correctionTerm_norm (A i) (B i) hC hL hδ (hc i) (ha i) (hb i))
    _ = _ := by simp; ring

theorem correctionProduct_flowProduct_error {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ)
    (hA : ∀i,A i∈skewAdjoint (Op (E:=E))) (hB : ∀i,B i∈skewAdjoint (Op (E:=E)))
    {C L δ : ℝ} (hC : 0≤C) (hL : 0≤L) (hδ : 0≤δ)
    (hc : ∀i,|c i|≤C*δ) (ha : ∀i,‖A i‖≤L) (hb : ∀i,‖B i‖≤L)
    (hsmall : factorConstant C L*Real.sqrt δ≤1/2) :
    ‖correctionProduct A B c-flowProduct (correctionTerms A B c)‖≤
      (h:ℝ)*(14*(factorConstant C L)^3*δ*Real.sqrt δ) := by
  let : NormedAlgebra ℚ (Op (E:=E)) := .restrictScalars ℚ ℂ _
  have hu (i : Fin h) : localCorrection (A i) (B i) (c i)∈unitary (Op (E:=E)) :=
    UnitaryCommutatorStability.commutator_mem_unitary
      (factors_unitary _ _ (hA i) (hB i) _).1 (factors_unitary _ _ (hA i) (hB i) _).2
  have hv (i : Fin h) : NormedSpace.exp (correctionTerm (A i) (B i) (c i))∈unitary (Op (E:=E)) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      (real_smul_skewAdjoint _ (bracket_skewAdjoint _ _ (hA i) (hB i)) (c i))
  have he := list_product_error_uniform (List.ofFn (fun i:Fin h=>i))
    (fun i=>localCorrection (A i) (B i) (c i))
    (fun i=>NormedSpace.exp (correctionTerm (A i) (B i) (c i))) hu hv
    (fun i=>localCorrection_error _ _ (hA i) (hB i) hC hL hδ (hc i) (ha i) (hb i) hsmall)
  simpa only [List.map_ofFn,List.length_ofFn,correctionProduct,flowProduct,correctionTerms,
    Function.comp_def] using he

/-- Explicit fixed constants and a strictly positive radius yield the
source analytic correction estimate for the actual finite bracket sum. -/
theorem correctionProduct_error {h : ℕ} (A B : Fin h→Op (E:=E)) (c : Fin h→ℝ)
    (hA : ∀i,A i∈skewAdjoint (Op (E:=E))) (hB : ∀i,B i∈skewAdjoint (Op (E:=E)))
    {C L δ : ℝ} (hC : 0≤C) (hL : 0≤L) (hδ : 0≤δ)
    (hc : ∀i,|c i|≤C*δ) (ha : ∀i,‖A i‖≤L) (hb : ∀i,‖B i‖≤L)
    (hsmall : δ≤correctionRadius h C L) :
    ‖correctionProduct A B c-NormedSpace.exp (∑i,c i • bracket (A i) (B i))‖≤
      correctionConstant h C L*δ*Real.sqrt δ := by
  have hs := radius_small_bounds h hC hL hδ hsmall
  have ht0 := termConstant_nonneg hC hL
  have hterms := correctionTerms_sumNorm A B c hC hL hδ hc ha hb
  have hfirst := correctionProduct_flowProduct_error A B c hA hB hC hL hδ hc ha hb hs.2.1
  have hsecond := flowProduct_sum_error (correctionTerms A B c)
    (correctionTerms_skew A B c hA hB) (hterms.trans hs.2.2)
  have hsecond' : ‖flowProduct (correctionTerms A B c)-
      NormedSpace.exp (∑i,c i • bracket (A i) (B i))‖≤
      (3*(h:ℝ)*((h:ℝ)*termConstant C L)^2)*δ^2 := by
    rw [correctionTerms_sum] at hsecond
    have hlen : (correctionTerms A B c).length=h := List.length_ofFn
    rw [hlen] at hsecond
    calc
      _ ≤ 3*(h:ℝ)*(sumNorm (correctionTerms A B c))^2 := hsecond
      _ ≤ 3*(h:ℝ)*((h:ℝ)*termConstant C L*δ)^2 := by
        gcongr
        exact sumNorm_nonneg _
      _ = _ := by ring
  have hδsqrt : δ≤Real.sqrt δ := by
    have hsq := Real.sq_sqrt hδ
    have hsn := Real.sqrt_nonneg δ
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hs.1)]
  have hδsq : δ^2≤δ*Real.sqrt δ := by nlinarith [mul_le_mul_of_nonneg_left hδsqrt hδ]
  have hsecond'' : ‖flowProduct (correctionTerms A B c)-
      NormedSpace.exp (∑i,c i • bracket (A i) (B i))‖≤
      (3*(h:ℝ)*((h:ℝ)*termConstant C L)^2)*(δ*Real.sqrt δ) :=
    hsecond'.trans (mul_le_mul_of_nonneg_left hδsq (by positivity))
  calc
    _ ≤ ‖correctionProduct A B c-flowProduct (correctionTerms A B c)‖+
        ‖flowProduct (correctionTerms A B c)-NormedSpace.exp (∑i,c i • bracket (A i) (B i))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (h:ℝ)*(14*(factorConstant C L)^3*δ*Real.sqrt δ)+
        (3*(h:ℝ)*((h:ℝ)*termConstant C L)^2)*(δ*Real.sqrt δ) := add_le_add hfirst hsecond''
    _ = _ := by unfold correctionConstant; ring

/-- Complete analytic construction for an actual X and its actual finite
bracket coordinates. The factors are the displayed exponential flows. -/
theorem perfect_commutator_correction {h : ℕ} (A B : Fin h→Op (E:=E))
    (hA : ∀i,A i∈skewAdjoint (Op (E:=E))) (hB : ∀i,B i∈skewAdjoint (Op (E:=E)))
    {C L : ℝ} (hC : 0≤C) (hL : 0≤L) (ha : ∀i,‖A i‖≤L) (hb : ∀i,‖B i‖≤L)
    (X : Op (E:=E)) (c : Fin h→ℝ) (hX : X=∑i,c i • bracket (A i) (B i))
    {δ : ℝ} (hδ : 0≤δ) (hc : ∀i,|c i|≤C*δ) (hsmall : δ≤correctionRadius h C L) :
    ‖correctionProduct A B c-NormedSpace.exp X‖≤correctionConstant h C L*δ*Real.sqrt δ ∧
    ∀i, leftFactor (A i) (c i)∈unitary (Op (E:=E)) ∧
      rightFactor (B i) (c i)∈unitary (Op (E:=E)) ∧
      ‖leftFactor (A i) (c i)-1‖≤factorConstant C L*Real.sqrt δ ∧
      ‖rightFactor (B i) (c i)-1‖≤factorConstant C L*Real.sqrt δ := by
  constructor
  · rw [hX]
    exact correctionProduct_error A B c hA hB hC hL hδ hc ha hb hsmall
  · intro i
    have hu := factors_unitary _ _ (hA i) (hB i) (c i)
    have hn := factors_near_identity (A i) (B i) hC hL (hc i) (ha i) (hb i)
      (radius_small_bounds h hC hL hδ hsmall).2.1
    exact ⟨hu.1,hu.2,hn.1,hn.2⟩

end
end AdditiveDichotomyRebuild.PerfectCommutatorCorrection
