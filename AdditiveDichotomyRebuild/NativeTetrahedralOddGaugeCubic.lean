import AdditiveDichotomyRebuild.NativePhysicalV4OddGauge
import AdditiveDichotomyRebuild.NativeTetrahedralRotationLabels
import AdditiveDichotomyRebuild.NativeCanonicalWeilCenter
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! On an odd physical width the three collective Pauli axes act on
the gauge factor. The cubic rotation acts on that factor and on one
literal logical block, whose cubic charge dimensions follow from traces. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open NativePhysicalV4Sector NativeParitySectorWireAction BlockAlignment
open NativeCanonicalWeilCenter PauliSamplingCoordinates Matrix Module
open TransverseControlReduction PauliNormalForm
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix Kronecker BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev OddLogicalMatrix (n : ℕ) := Matrix (parityLabels n 0) (parityLabels n 0) ℂ
abbrev OddGaugeMatrix (n : ℕ) := Matrix (Bit × parityLabels n 0) (Bit × parityLabels n 0) ℂ

/-- The original matrix reindexed along the parity gauge identification. -/
def oddGaugeMatrix {n : ℕ} (hn : Odd n) :
    QubitMatrix n ≃ₐ[ℂ] OddGaugeMatrix n :=
  Matrix.reindexAlgEquiv ℂ ℂ (oddGaugeEquiv hn)

private theorem gauge_parity {n : ℕ} (hn : Odd n) (x : Bit × parityLabels n 0) :
    weight ((oddGaugeEquiv hn).symm x) % 2 = x.1.val :=
  congrArg (fun v : Bit × parityLabels n 0 => v.1.val) ((oddGaugeEquiv hn).apply_symm_apply x)

private theorem gauge_logical_label {n : ℕ} (hn : Odd n) (x : Bit × parityLabels n 0) :
    evenLogicalLabel hn ((oddGaugeEquiv hn).symm x) = x.2 :=
  congrArg Prod.snd ((oddGaugeEquiv hn).apply_symm_apply x)

private theorem gauge_flip {n : ℕ} (hn : Odd n) (x : Bit × parityLabels n 0) :
    oddGaugeEquiv hn (flipAll ((oddGaugeEquiv hn).symm x)) = (flipBit x.1,x.2) := by
  apply Prod.ext
  · apply Fin.ext
    change weight (flipAll ((oddGaugeEquiv hn).symm x)) % 2 = (flipBit x.1).val
    rw [flipAll_parity_odd hn,gauge_parity]
    rcases bit_eq_zero_or_one x.1 with he | he <;> simp [he,flipBit]
  · exact (evenLogicalLabel_flipAll hn _).trans (gauge_logical_label hn x)

private theorem unary_X_entry (x y : Bit) : pauliX x y = if x=flipBit y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp [pauliX,flipBit]

private theorem unary_Z_entry (x y : Bit) : pauliZ x y = if x=y then (-1:ℂ)^y.val else 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [pauliZ]

@[simp] theorem oddGauge_globalX {n : ℕ} (hn : Odd n) :
    oddGaugeMatrix hn (globalX n) = pauliX ⊗ₖ (1 : OddLogicalMatrix n) := by
  classical
  ext y x
  have hY : (oddGaugeEquiv hn).symm y = flipAll ((oddGaugeEquiv hn).symm x) ↔
      y.1 = flipBit x.1 ∧ y.2=x.2 := by
    rw [← (oddGaugeEquiv hn).apply_eq_iff_eq,Equiv.apply_symm_apply,gauge_flip,Prod.ext_iff]
  change globalX n ((oddGaugeEquiv hn).symm y) ((oddGaugeEquiv hn).symm x) =
    pauliX y.1 x.1 * (1 : OddLogicalMatrix n) y.2 x.2
  rw [globalX_eq_flipAllPerm]
  change (if (oddGaugeEquiv hn).symm y = flipAll ((oddGaugeEquiv hn).symm x) then 1 else 0) = _
  simp only [hY,unary_X_entry,Matrix.one_apply]
  by_cases h₁ : y.1=flipBit x.1 <;> by_cases h₂ : y.2=x.2 <;> simp [h₁,h₂]

@[simp] theorem oddGauge_globalZ {n : ℕ} (hn : Odd n) :
    oddGaugeMatrix hn (globalZ n) = pauliZ ⊗ₖ (1 : OddLogicalMatrix n) := by
  classical
  ext y x
  change tensorPower pauliZ n ((oddGaugeEquiv hn).symm y) ((oddGaugeEquiv hn).symm x) =
    pauliZ y.1 x.1 * (1 : OddLogicalMatrix n) y.2 x.2
  simp only [tensorZ_apply,(oddGaugeEquiv hn).symm.apply_eq_iff_eq,Prod.ext_iff,
    unary_Z_entry,Matrix.one_apply]
  have h : (-1:ℂ)^weight ((oddGaugeEquiv hn).symm x) = (-1:ℂ)^x.1.val := by
    have he := (tensorZ_diag_eq_iff_parity ((oddGaugeEquiv hn).symm x) x.1).mpr (gauge_parity hn x)
    simpa [tensorZ_apply] using he
  rw [h]
  by_cases h₁ : y.1=x.1 <;> by_cases h₂ : y.2=x.2 <;> simp [h₁,h₂]

/-- The physical collective (Y) has this phase on the parity gauge. -/
def oddGaugeYSign (n : ℕ) : ℂ := (-1:ℂ)^((n-1)/2)

private theorem oddGaugeYSign_sq (n : ℕ) : oddGaugeYSign n*oddGaugeYSign n=1 := by
  unfold oddGaugeYSign
  rw [← mul_pow]
  norm_num

private theorem oddGaugeYSign_eq (n : ℕ) :
    oddGaugeYSign n = if Even ((n-1)/2) then 1 else -1 := by
  unfold oddGaugeYSign
  split_ifs with he
  · obtain ⟨a,ha⟩ := he
    have hEq : (n-1)/2=a+a := by omega
    rw [hEq,pow_add,←mul_pow]
    norm_num
  · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp he
    have hEq : (n-1)/2=a+a+1 := by omega
    rw [hEq,pow_succ,pow_add,←mul_pow]
    norm_num

private theorem i_pow_of_odd {n : ℕ} (hn : Odd n) : Complex.I^n = oddGaugeYSign n*Complex.I := by
  obtain ⟨k,hk⟩ := hn
  have h : (n-1)/2=k := by omega
  have hk' : n=2*k+1 := by omega
  rw [oddGaugeYSign,h,hk',pow_succ,pow_mul,Complex.I_sq]

private theorem unary_Z_mul_X : pauliZ*pauliX = Complex.I • pauliY := by
  change unaryPauli 3 * unaryPauli 1 = _
  exact unaryPauli_product 3 1

@[simp] theorem oddGauge_globalY {n : ℕ} (hn : Odd n) :
    oddGaugeMatrix hn (globalY n) = oddGaugeYSign n • (pauliY ⊗ₖ (1 : OddLogicalMatrix n)) := by
  classical
  have h := congrArg (oddGaugeMatrix hn) (globalZ_mul_globalX n)
  rw [map_mul,oddGauge_globalZ,oddGauge_globalX,←Matrix.mul_kronecker_mul,
    one_mul,unary_Z_mul_X,Matrix.smul_kronecker,map_smul,i_pow_of_odd hn] at h
  have hI : Complex.I • (oddGaugeYSign n • oddGaugeMatrix hn (globalY n)) =
      Complex.I • (pauliY ⊗ₖ (1 : OddLogicalMatrix n)) := by
    simpa [smul_smul,mul_comm] using h.symm
  have hs := congrArg (fun M : OddGaugeMatrix n => Complex.I⁻¹ • M) hI
  simp only [smul_smul,←mul_assoc,inv_mul_cancel₀ Complex.I_ne_zero,one_mul,one_smul] at hs
  have ht := congrArg (fun M : OddGaugeMatrix n => oddGaugeYSign n • M) hs
  simpa only [smul_smul,oddGaugeYSign_sq,one_smul] using ht

/-- The transported logical lift is the identity on the gauge factor. -/
@[simp] theorem oddGauge_logicalLift {n : ℕ} (hn : Odd n) (L : OddLogicalMatrix n) :
    oddGaugeMatrix hn (oddLogicalLift hn L) = (1 : UnaryMatrix) ⊗ₖ L := by
  classical
  ext y x
  change (if weight ((oddGaugeEquiv hn).symm y) % 2 = weight ((oddGaugeEquiv hn).symm x) % 2 then
    L (evenLogicalLabel hn ((oddGaugeEquiv hn).symm y))
      (evenLogicalLabel hn ((oddGaugeEquiv hn).symm x)) else 0) = (1 : UnaryMatrix) y.1 x.1 * L y.2 x.2
  rw [gauge_parity,gauge_parity,gauge_logical_label,gauge_logical_label,Matrix.one_apply]
  by_cases he : y.1=x.1
  · simp [he]
  · have hn' : y.1.val ≠ x.1.val := fun h => he (Fin.ext h)
    simp [he,hn']

private def gaugeCubicFrame (n : ℕ) : UnaryMatrix :=
  if Even ((n-1)/2) then 1 else pauliY

/-- The cubic factor on the first, physical gauge bit. Its frame
accounts for the collective (Y) phase at the given width. -/
def oddGaugeCubic (n : ℕ) : UnaryMatrix :=
  gaugeCubicFrame n*cubicRotation*gaugeCubicFrame n

private theorem gaugeCubicFrame_square (n : ℕ) :
    gaugeCubicFrame n*gaugeCubicFrame n=1 := by
  unfold gaugeCubicFrame
  split_ifs
  · simp
  · exact unaryPauli_square 2

private theorem gaugeCubicFrame_adjoint (n : ℕ) :
    (gaugeCubicFrame n).conjTranspose=gaugeCubicFrame n := by
  unfold gaugeCubicFrame
  split_ifs
  · simp
  · exact unaryPauli_hermitian 2

private theorem gaugeCubicFrame_unitary (n : ℕ) : IsUnitary (gaugeCubicFrame n) := by
  constructor <;> rw [gaugeCubicFrame_adjoint,gaugeCubicFrame_square]

private theorem gaugeCubicFrame_mul_X (n : ℕ) :
    gaugeCubicFrame n*pauliX=oddGaugeYSign n • (pauliX*gaugeCubicFrame n) := by
  rw [oddGaugeYSign_eq]
  unfold gaugeCubicFrame
  split_ifs
  · simp
  · have he : pauliY*pauliX*pauliY = (-1:ℂ) • pauliX := by
      simpa [axialSign,unaryPauli] using unary_halfTurn 2 1
    calc
      _ = (pauliY*pauliX*pauliY)*pauliY := by
        rw [mul_assoc (pauliY*pauliX),show pauliY*pauliY=1 from unaryPauli_square 2,mul_one]
      _ = _ := by rw [he,smul_mul_assoc]

private theorem gaugeCubicFrame_mul_Z (n : ℕ) :
    gaugeCubicFrame n*pauliZ=oddGaugeYSign n • (pauliZ*gaugeCubicFrame n) := by
  rw [oddGaugeYSign_eq]
  unfold gaugeCubicFrame
  split_ifs
  · simp
  · have he : pauliY*pauliZ*pauliY = (-1:ℂ) • pauliZ := by
      simpa [axialSign,unaryPauli] using unary_halfTurn 2 3
    calc
      _ = (pauliY*pauliZ*pauliY)*pauliY := by
        rw [mul_assoc (pauliY*pauliZ),show pauliY*pauliY=1 from unaryPauli_square 2,mul_one]
      _ = _ := by rw [he,smul_mul_assoc]

private theorem gaugeCubicFrame_commutes_Y (n : ℕ) : Commute (gaugeCubicFrame n) pauliY := by
  unfold gaugeCubicFrame
  split_ifs
  · exact Commute.one_left _
  · exact Commute.refl _

private theorem cubicRotation_mul_X : cubicRotation * pauliX = pauliY*cubicRotation := by
  simpa [cubicRotation,unaryPauli,axisCycle,Equiv.swap_apply_def,neg_mul,mul_neg]
    using congrArg Neg.neg (rotation_mul_pauli 1)

private theorem cubicRotation_mul_Z : cubicRotation * pauliZ = pauliX*cubicRotation := by
  simpa [cubicRotation,unaryPauli,axisCycle,Equiv.swap_apply_def,neg_mul,mul_neg]
    using congrArg Neg.neg (rotation_mul_pauli 3)

theorem oddGaugeCubic_mul_X (n : ℕ) :
    oddGaugeCubic n*pauliX=oddGaugeYSign n • (pauliY*oddGaugeCubic n) := by
  let D := gaugeCubicFrame n
  calc
    oddGaugeCubic n*pauliX = (D*cubicRotation)*(D*pauliX) := mul_assoc _ _ _
    _ = oddGaugeYSign n • (D*(cubicRotation*pauliX)*D) := by
      rw [gaugeCubicFrame_mul_X,mul_smul_comm]
      congr 1
      simp only [D,mul_assoc]
    _ = oddGaugeYSign n • (pauliY*oddGaugeCubic n) := by
      rw [cubicRotation_mul_X,←mul_assoc D,(gaugeCubicFrame_commutes_Y n).eq]
      simp only [D,oddGaugeCubic,mul_assoc]

theorem oddGaugeCubic_mul_Z (n : ℕ) : oddGaugeCubic n*pauliZ=pauliX*oddGaugeCubic n := by
  let D := gaugeCubicFrame n
  calc
    oddGaugeCubic n*pauliZ = (D*cubicRotation)*(D*pauliZ) := mul_assoc _ _ _
    _ = oddGaugeYSign n • ((D*pauliX)*(cubicRotation*D)) := by
      rw [gaugeCubicFrame_mul_Z,mul_smul_comm]
      congr 1
      simpa only [D,mul_assoc] using
        congrArg (fun T : UnaryMatrix => D*T*D) cubicRotation_mul_Z
    _ = pauliX*oddGaugeCubic n := by
      rw [gaugeCubicFrame_mul_X,smul_mul_assoc,smul_smul,oddGaugeYSign_sq,one_smul]
      simp only [D,oddGaugeCubic,mul_assoc]

theorem oddGaugeCubic_unitary (n : ℕ) : IsUnitary (oddGaugeCubic n) :=
  ((gaugeCubicFrame_unitary n).mul cubicRotation_unitary).mul (gaugeCubicFrame_unitary n)

private theorem oddGaugeCubic_pow (n j : ℕ) :
    oddGaugeCubic n ^ j = gaugeCubicFrame n*cubicRotation^j*gaugeCubicFrame n := by
  let D := gaugeCubicFrame n
  induction j with
  | zero => simpa only [pow_zero,mul_one] using (gaugeCubicFrame_square n).symm
  | succ j ih =>
      rw [pow_succ (oddGaugeCubic n),ih,pow_succ cubicRotation]
      change (D*cubicRotation^j*D)*(D*cubicRotation*D)=D*(cubicRotation^j*cubicRotation)*D
      have hD : D*D=1 := gaugeCubicFrame_square n
      calc
        _ = ((D*cubicRotation^j)*((D*D)*cubicRotation))*D := by simp only [mul_assoc]
        _ = _ := by simp only [hD,one_mul,mul_assoc]

theorem oddGaugeCubic_cube (n : ℕ) : oddGaugeCubic n^3=1 := by
  rw [oddGaugeCubic_pow,cubicRotation_cube,mul_one,gaugeCubicFrame_square]

theorem oddGaugeCubic_trace (n : ℕ) : Matrix.trace (oddGaugeCubic n) = -1 := by
  rw [oddGaugeCubic,Matrix.trace_mul_cycle,gaugeCubicFrame_square,one_mul,cubicRotation_trace]

theorem oddGaugeCubic_det (n : ℕ) : (oddGaugeCubic n).det = 1 := by
  have hRotation : rotation.det = 1 := by
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      norm_num [rotation,Matrix.one_apply,pauliX,pauliY,pauliZ,Complex.mul_re,
        Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hR : cubicRotation.det = 1 := by
    rw [cubicRotation,Matrix.det_neg,hRotation]
    norm_num [Bit]
  have hD := congrArg Matrix.det (gaugeCubicFrame_square n)
  rw [Matrix.det_mul,Matrix.det_one] at hD
  rw [oddGaugeCubic,Matrix.det_mul,Matrix.det_mul,hR,mul_one,hD]

theorem oddGaugeCubic_zero_zero_ne (n : ℕ) : oddGaugeCubic n 0 0 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  unfold oddGaugeCubic gaugeCubicFrame at hr
  split_ifs at hr <;>
    norm_num [cubicRotation,rotation,pauliX,pauliY,pauliZ,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,
      Complex.div_im,Complex.normSq_apply,Complex.I_mul_I] at hr

/-- Tripling an odd physical width exchanges the two possible spinor
cubic frames. -/
theorem oddGaugeCubic_triple {n : ℕ} (hn : Odd n) :
    oddGaugeCubic (3*n) = pauliY * oddGaugeCubic n * pauliY := by
  have he : (3*n-1)/2 = (n-1)/2+n := by obtain ⟨j,hj⟩ := hn; omega
  have hF : gaugeCubicFrame (3*n) = pauliY*gaugeCubicFrame n := by
    unfold gaugeCubicFrame
    rw [he]
    by_cases h : Even ((n-1)/2)
    · have h' : ¬Even ((n-1)/2+n) := by
        rw [Nat.even_iff] at h ⊢
        have h₀ := Nat.odd_iff.mp hn
        omega
      simp only [h,h',if_true,if_false,mul_one]
    · have h' : Even ((n-1)/2+n) := by
        rw [Nat.even_iff] at h ⊢
        have h₀ := Nat.odd_iff.mp hn
        omega
      simpa [h,h',unaryPauli] using (unaryPauli_square 2).symm
  have hc := (gaugeCubicFrame_commutes_Y n).eq
  rw [oddGaugeCubic,oddGaugeCubic,hF]
  calc
    _ = (pauliY*gaugeCubicFrame n)*cubicRotation*(gaugeCubicFrame n*pauliY) := by rw [hc]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem unary_trace_square (D : UnaryMatrix) (hu : IsUnitary D)
    (hD : D^3=1) (ht : Matrix.trace D=(-1:ℂ)) : Matrix.trace (D^2) = -1 := by
  have he : D^2=D.conjTranspose := by
    calc
      D^2 = (D^2*D)*D.conjTranspose := by rw [mul_assoc,hu.2,mul_one]
      _ = _ := by rw [← pow_succ D 2,hD,one_mul]
  rw [he,Matrix.trace_conjTranspose,ht]
  simp

theorem oddGaugeCubic_trace_square (n : ℕ) : Matrix.trace (oddGaugeCubic n^2) = -1 :=
  unary_trace_square _ (oddGaugeCubic_unitary n) (oddGaugeCubic_cube n) (oddGaugeCubic_trace n)

private theorem collective_cubic_pow (D : UnaryMatrix) (n j : ℕ) :
    (tensorPower D n)^j = tensorPower (D^j) n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ (tensorPower D n),ih,←TensorFrameReflection.tensorPower_mul,pow_succ]

private theorem collective_cubic_cube (n : ℕ) : (tensorPower cubicRotation n)^3=1 := by
  rw [collective_cubic_pow,cubicRotation_cube,tensorPower_one]

private theorem collective_cubic_mul_X (n : ℕ) :
    tensorPower cubicRotation n*globalX n=globalY n*tensorPower cubicRotation n := by
  change tensorPower cubicRotation n*tensorPower pauliX n =
    tensorPower pauliY n*tensorPower cubicRotation n
  rw [←TensorFrameReflection.tensorPower_mul,←TensorFrameReflection.tensorPower_mul,cubicRotation_mul_X]

private theorem collective_cubic_mul_Z (n : ℕ) :
    tensorPower cubicRotation n*globalZ n=globalX n*tensorPower cubicRotation n := by
  change tensorPower cubicRotation n*tensorPower pauliZ n =
    tensorPower pauliX n*tensorPower cubicRotation n
  rw [←TensorFrameReflection.tensorPower_mul,←TensorFrameReflection.tensorPower_mul,cubicRotation_mul_Z]

private def gaugeReducedCollective {n : ℕ} (hn : Odd n) : OddGaugeMatrix n :=
  (((oddGaugeCubic n)^2) ⊗ₖ (1 : OddLogicalMatrix n))*oddGaugeMatrix hn (tensorPower cubicRotation n)

private theorem cubic_gauge_inverse_intertwines {n : ℕ}
    (P Q : UnaryMatrix) (h : oddGaugeCubic n*P=Q*oddGaugeCubic n) :
    oddGaugeCubic n^2*Q=P*oddGaugeCubic n^2 := by
  let C := oddGaugeCubic n
  have hL : C^2*C=1 := (pow_succ C 2).symm.trans (oddGaugeCubic_cube n)
  have hR : C*C^2=1 := (pow_succ' C 2).symm.trans (oddGaugeCubic_cube n)
  change C^2*Q=P*C^2
  change C*P=Q*C at h
  calc
    _ = (C^2*(Q*C))*C^2 := by simp only [mul_assoc,hR,mul_one]
    _ = _ := by rw [←h,←mul_assoc (C^2),hL,one_mul]

private theorem gaugeReduced_commutation {n : ℕ} (hn : Odd n) :
    CommutesWithGlobals ((oddGaugeMatrix hn).symm (gaugeReducedCollective hn)) := by
  classical
  let W := oddGaugeMatrix hn
  let U := W (tensorPower cubicRotation n)
  let C := oddGaugeCubic n
  let Iₗ : OddLogicalMatrix n := 1
  have hAX : U*(pauliX ⊗ₖ Iₗ)=(oddGaugeYSign n • (pauliY ⊗ₖ Iₗ))*U := by
    have he := congrArg W (collective_cubic_mul_X n)
    simpa only [W,U,Iₗ,map_mul,oddGauge_globalX,oddGauge_globalY] using he
  have hAZ : U*(pauliZ ⊗ₖ Iₗ)=(pauliX ⊗ₖ Iₗ)*U := by
    have he := congrArg W (collective_cubic_mul_Z n)
    simpa only [W,U,Iₗ,map_mul,oddGauge_globalZ,oddGauge_globalX] using he
  have hCX : ((C^2) ⊗ₖ Iₗ)*(oddGaugeYSign n • (pauliY ⊗ₖ Iₗ)) =
      (pauliX ⊗ₖ Iₗ)*((C^2) ⊗ₖ Iₗ) := by
    rw [←Matrix.smul_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,
      cubic_gauge_inverse_intertwines pauliX (oddGaugeYSign n • pauliY)
        (by simpa only [smul_mul_assoc] using oddGaugeCubic_mul_X n)]
  have hCZ : ((C^2) ⊗ₖ Iₗ)*(pauliX ⊗ₖ Iₗ)=(pauliZ ⊗ₖ Iₗ)*((C^2) ⊗ₖ Iₗ) := by
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
      cubic_gauge_inverse_intertwines pauliZ pauliX (oddGaugeCubic_mul_Z n)]
  constructor
  · apply W.injective
    simp only [W,map_mul,AlgEquiv.apply_symm_apply,oddGauge_globalX,gaugeReducedCollective]
    change (((C^2) ⊗ₖ Iₗ)*U)*(pauliX ⊗ₖ Iₗ) = (pauliX ⊗ₖ Iₗ)*(((C^2) ⊗ₖ Iₗ)*U)
    rw [mul_assoc,hAX,←mul_assoc,hCX,mul_assoc]
  · apply W.injective
    simp only [W,map_mul,AlgEquiv.apply_symm_apply,oddGauge_globalZ,gaugeReducedCollective]
    change (((C^2) ⊗ₖ Iₗ)*U)*(pauliZ ⊗ₖ Iₗ) = (pauliZ ⊗ₖ Iₗ)*(((C^2) ⊗ₖ Iₗ)*U)
    rw [mul_assoc,hAZ,←mul_assoc,hCZ,mul_assoc]

/-- The literal even-parity block after removing the unary gauge factor. -/
def oddLogicalCubic {n : ℕ} (hn : Odd n) : OddLogicalMatrix n :=
  tensorZParityRestriction 0 ((oddGaugeMatrix hn).symm (gaugeReducedCollective hn))

theorem oddGauge_collectiveCubic {n : ℕ} (hn : Odd n) :
    oddGaugeMatrix hn (tensorPower cubicRotation n) = oddGaugeCubic n ⊗ₖ oddLogicalCubic hn := by
  classical
  have h := congrArg (oddGaugeMatrix hn)
    (oddLogicalLift_of_commutes hn (gaugeReduced_commutation hn))
  rw [AlgEquiv.apply_symm_apply] at h
  change oddGaugeMatrix hn (oddLogicalLift hn (oddLogicalCubic hn)) = gaugeReducedCollective hn at h
  rw [oddGauge_logicalLift] at h
  let C := oddGaugeCubic n
  let J : OddLogicalMatrix n := 1
  calc
    _ = (C ⊗ₖ J)*gaugeReducedCollective hn := by
      change _=(C ⊗ₖ J)*(((C^2) ⊗ₖ J)*_)
      rw [←mul_assoc,←Matrix.mul_kronecker_mul,mul_one,←pow_succ' C 2,oddGaugeCubic_cube,
        Matrix.one_kronecker_one,one_mul]
    _ = _ := by rw [←h,←Matrix.mul_kronecker_mul,mul_one,one_mul]

@[simp] theorem oddGaugeMatrix_adjoint {n : ℕ} (hn : Odd n) (A : QubitMatrix n) :
    oddGaugeMatrix hn A.conjTranspose = (oddGaugeMatrix hn A).conjTranspose := rfl

private theorem gauge_identity_kronecker_injective (n : ℕ) :
    Function.Injective (fun B : OddLogicalMatrix n => (1 : UnaryMatrix) ⊗ₖ B) := by
  intro A B h
  ext y x
  have he := congrArg (fun M : OddGaugeMatrix n => M (0,y) (0,x)) h
  simpa only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul] using he

theorem oddLogicalCubic_unitary {n : ℕ} (hn : Odd n) : IsUnitary (oddLogicalCubic hn) := by
  have hPhys := TensorFrameReflection.tensorPower_isUnitary cubicRotation_unitary n
  have hGauge := oddGaugeCubic_unitary n
  constructor
  · have he := congrArg (oddGaugeMatrix hn) hPhys.1
    rw [map_mul,map_one,oddGaugeMatrix_adjoint,oddGauge_collectiveCubic,Matrix.conjTranspose_kronecker,
      ←Matrix.mul_kronecker_mul,hGauge.1,←Matrix.one_kronecker_one] at he
    exact gauge_identity_kronecker_injective n he
  · have he := congrArg (oddGaugeMatrix hn) hPhys.2
    rw [map_mul,map_one,oddGaugeMatrix_adjoint,oddGauge_collectiveCubic,Matrix.conjTranspose_kronecker,
      ←Matrix.mul_kronecker_mul,hGauge.2,←Matrix.one_kronecker_one] at he
    exact gauge_identity_kronecker_injective n he

private theorem kron_power {n : ℕ} (A : UnaryMatrix) (B : OddLogicalMatrix n) (j : ℕ) :
    (A ⊗ₖ B)^j = (A^j) ⊗ₖ (B^j) := by
  induction j with
  | zero => simp [Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ,pow_succ A,pow_succ B,ih,Matrix.mul_kronecker_mul]

private theorem trace_oddGaugeMatrix {n : ℕ} (hn : Odd n) (A : QubitMatrix n) :
    Matrix.trace (oddGaugeMatrix hn A) = Matrix.trace A := by
  change (∑ x, A ((oddGaugeEquiv hn).symm x) ((oddGaugeEquiv hn).symm x)) = ∑ x, A x x
  exact Fintype.sum_equiv (oddGaugeEquiv hn).symm _ _ (fun _ => rfl)

theorem oddLogicalCubic_cube {n : ℕ} (hn : Odd n) : (oddLogicalCubic hn)^3=1 := by
  have h := congrArg (oddGaugeMatrix hn) (collective_cubic_cube n)
  rw [map_one,map_pow,oddGauge_collectiveCubic,kron_power,oddGaugeCubic_cube,
    ←Matrix.one_kronecker_one] at h
  exact gauge_identity_kronecker_injective n h

private theorem trace_collective_cubic {n : ℕ} (hn : Odd n) (D : UnaryMatrix)
    (hD : Matrix.trace D = (-1:ℂ)) : Matrix.trace (tensorPower D n) = -1 := by
  rw [FiniteCharacterAsymptotics.trace_tensorPower,hD]
  obtain ⟨a,ha⟩ := hn
  have h : n=2*a+1 := by omega
  rw [h,pow_succ,pow_mul]
  norm_num

theorem oddLogicalCubic_trace {n : ℕ} (hn : Odd n) : Matrix.trace (oddLogicalCubic hn) = 1 := by
  have h := trace_oddGaugeMatrix hn (tensorPower cubicRotation n)
  rw [oddGauge_collectiveCubic,Matrix.trace_kronecker,oddGaugeCubic_trace,
    trace_collective_cubic hn _ cubicRotation_trace,neg_one_mul] at h
  exact neg_injective h

theorem oddLogicalCubic_trace_square {n : ℕ} (hn : Odd n) :
    Matrix.trace ((oddLogicalCubic hn)^2) = 1 := by
  have h := trace_oddGaugeMatrix hn ((tensorPower cubicRotation n)^2)
  have hs := unary_trace_square _ cubicRotation_unitary cubicRotation_cube cubicRotation_trace
  rw [map_pow,oddGauge_collectiveCubic,kron_power,Matrix.trace_kronecker,
    oddGaugeCubic_trace_square,collective_cubic_pow,trace_collective_cubic hn _ hs,
    neg_one_mul] at h
  exact neg_injective h

def oddLogicalCubicOperator {n : ℕ} (hn : Odd n) : Module.End ℂ (parityLabels n 0 → ℂ) :=
  Matrix.toLinAlgEquiv' (oddLogicalCubic hn)

theorem oddLogicalCubicOperator_cube {n : ℕ} (hn : Odd n) :
    (oddLogicalCubicOperator hn)^3=1 := by
  rw [oddLogicalCubicOperator,←map_pow,oddLogicalCubic_cube,map_one]

theorem oddLogicalCubicOperator_trace {n : ℕ} (hn : Odd n) :
    LinearMap.trace ℂ (parityLabels n 0 → ℂ) (oddLogicalCubicOperator hn)=1 :=
  (Matrix.trace_toLin'_eq _).trans (oddLogicalCubic_trace hn)

theorem oddLogicalCubicOperator_trace_square {n : ℕ} (hn : Odd n) :
    LinearMap.trace ℂ (parityLabels n 0 → ℂ) ((oddLogicalCubicOperator hn)^2)=1 := by
  rw [oddLogicalCubicOperator,←map_pow]
  exact (Matrix.trace_toLin'_eq _).trans (oddLogicalCubic_trace_square hn)

private theorem odd_logical_finrank {n : ℕ} (hn : Odd n) :
    Module.finrank ℂ (parityLabels n 0 → ℂ) = 2^(n-1) := by
  have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [Module.finrank_fintype_fun_eq_card,card_parityLabels,Nat.succ_sub_one]

theorem oddLogicalCubic_eigenspace_formula {n : ℕ} (hn : Odd n) (ζ : ℂ) (hζ : ζ^3=1) :
    (Module.finrank ℂ ((oddLogicalCubicOperator hn).eigenspace ζ) : ℂ) =
      ((2:ℂ)^(n-1)+ζ^2+ζ)/3 := by
  rw [finrank_eigenspace_cubic _ _ (oddLogicalCubicOperator_cube hn) hζ,
    oddLogicalCubicOperator_trace,oddLogicalCubicOperator_trace_square,
    mul_one,mul_one,odd_logical_finrank hn,Nat.cast_pow,Nat.cast_ofNat]

/-- The trivial cubic charge has the extra logical dimension. -/
theorem oddLogicalCubic_eigenspace_one {n : ℕ} (hn : Odd n) :
    Module.finrank ℂ ((oddLogicalCubicOperator hn).eigenspace 1) = (2^(n-1)+2)/3 := by
  let d := Module.finrank ℂ ((oddLogicalCubicOperator hn).eigenspace 1)
  have h : (d:ℂ) = ((2:ℂ)^(n-1)+1^2+1)/3 :=
    oddLogicalCubic_eigenspace_formula hn 1 (by norm_num)
  have hh : ((3*d:ℕ):ℂ)=((2^(n-1)+2:ℕ):ℂ) := by
    push_cast
    linear_combination 3*h
  have hnat : 3*d=2^(n-1)+2 := by exact_mod_cast hh
  change d=_
  omega

/-- The two primitive cubic charges have equal logical dimension. -/
theorem oddLogicalCubic_eigenspace_nontrivial {n : ℕ} (hn : Odd n)
    (ζ : ℂ) (hζ : ζ^3=1) (hne : ζ≠1) :
    Module.finrank ℂ ((oddLogicalCubicOperator hn).eigenspace ζ) = (2^(n-1)-1)/3 := by
  let d := Module.finrank ℂ ((oddLogicalCubicOperator hn).eigenspace ζ)
  have hz : (ζ-1)*(ζ^2+ζ+1)=0 := by linear_combination hζ
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have h : (d:ℂ) = ((2:ℂ)^(n-1)+ζ^2+ζ)/3 :=
    oddLogicalCubic_eigenspace_formula hn ζ hζ
  have hh : ((3*d+1:ℕ):ℂ)=((2^(n-1):ℕ):ℂ) := by
    push_cast
    linear_combination 3*h+hz'
  have hnat : 3*d+1=2^(n-1) := by exact_mod_cast hh
  change d=_
  omega

private theorem oddGaugeCubic_left_kronecker_injective (n : ℕ) :
    Function.Injective (fun A : OddLogicalMatrix n => oddGaugeCubic n ⊗ₖ A) := by
  have hne : oddGaugeCubic n ≠ 0 := by
    intro he
    have ht := oddGaugeCubic_trace n
    rw [he,Matrix.trace_zero] at ht
    norm_num at ht
  obtain ⟨i,j,hij⟩ : ∃ i j, oddGaugeCubic n i j ≠ 0 := by
    by_contra! he
    exact hne (Matrix.ext he)
  intro A B h
  ext y x
  exact mul_left_cancel₀ hij (congrArg (fun M : OddGaugeMatrix n => M (i,y) (j,x)) h)

theorem oddLogicalLift_commutes_collective_cubic_iff {n : ℕ} (hn : Odd n) (A : OddLogicalMatrix n) :
    Commute (tensorPower cubicRotation n) (oddLogicalLift hn A) ↔ Commute (oddLogicalCubic hn) A := by
  change tensorPower cubicRotation n*oddLogicalLift hn A=oddLogicalLift hn A*tensorPower cubicRotation n ↔ _
  rw [←(oddGaugeMatrix hn).injective.eq_iff,map_mul,map_mul,oddGauge_logicalLift,
    oddGauge_collectiveCubic,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    mul_one,one_mul,(oddGaugeCubic_left_kronecker_injective n).eq_iff]
  rfl

private theorem cubic_collective_eq_neg {n : ℕ} (hn : Odd n) :
    tensorPower cubicRotation n = -collectiveRotation n := by
  change tensorPower (-rotation) n = -tensorPower rotation n
  rw [←neg_one_smul ℂ rotation,BulkMultiplicityOccurrence.tensorPower_smul]
  obtain ⟨a,ha⟩ := hn
  have h : n=2*a+1 := by omega
  rw [h,pow_succ,pow_mul]
  norm_num

/-- The actual tetrahedral fixed matrices on odd widths are the
ordinary commutant of the literal logical cubic. -/
theorem fixed_iff_oddLogicalLift_cubic_commutant {n : ℕ} (hn : Odd n) (U : QubitMatrix n) :
    Fixed U ↔ ∃ L : OddLogicalMatrix n, U = oddLogicalLift hn L ∧ Commute (oddLogicalCubic hn) L := by
  constructor
  · intro h
    have hg : CommutesWithGlobals U := ⟨h.1.symm,h.2.1.symm⟩
    have hL := oddLogicalLift_of_commutes hn hg
    refine ⟨tensorZParityRestriction 0 U,hL.symm,?_⟩
    apply (oddLogicalLift_commutes_collective_cubic_iff hn _).mp
    rw [hL,cubic_collective_eq_neg hn]
    exact h.2.2.neg_left
  · rintro ⟨L,rfl,hL⟩
    have hg := oddLogicalLift_commutes hn L
    refine ⟨hg.1.symm,hg.2.symm,?_⟩
    have he := ((oddLogicalLift_commutes_collective_cubic_iff hn L).mpr hL).neg_left
    simpa only [cubic_collective_eq_neg hn,neg_neg] using he

end
end AdditiveDichotomyRebuild.NativeTetrahedral
