import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeProjective

/-! A three-coordinate cubic distinguishes the two possible field actions
by a projectively invariant trace. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics Module NativeCanonicalWeilCenter NativeTetrahedral
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives NativeFlowPlacementFamily
open TensorFrameReflection ProjectiveTower
open scoped Matrix ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- For an element whose cube is one, cubing the trace removes the
projective phase of an alternative representative of order dividing three. -/
theorem trace_cube_eq_of_projective_conj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B C : MatUnit ι) (hA : A^3=1) (hB : B^3=1)
    (h : project (C*A*C⁻¹)=project B) : (A.val.trace)^3=(B.val.trace)^3 := by
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp h
  have hcomm : Commute (scalarHom c) B := FormConventionBridge.scalarMatrixUnit_commute c B
  have hcCube := congrArg (fun M : MatUnit ι => M^3) hc
  change (MulAut.conj C A)^3=(scalarHom c*B)^3 at hcCube
  rw [←map_pow,hA,map_one,hcomm.mul_pow,hB,mul_one,←map_pow] at hcCube
  let i : ι := Classical.choice inferInstance
  have hc₁ : (c:ℂ)^3=1 := by
    have he := congrArg (fun M : MatUnit ι => M.val i i) hcCube.symm
    simpa [scalarHom_val,smul_pow] using he
  have htr := congrArg (fun M : MatUnit ι => M.val.trace) hc
  have hCinv : ((C⁻¹ : MatUnit ι) : Mat ι)*(C:Mat ι)=1 := C.inv_val
  simp only [Units.val_mul,scalarHom_val,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul] at htr
  rw [Matrix.trace_mul_comm (C.val*A.val) ((C⁻¹ : MatUnit ι) : Mat ι),←Matrix.mul_assoc,hCinv,Matrix.one_mul] at htr
  rw [htr,mul_pow,hc₁,one_mul]

private theorem canonicalTrace_sq : (canonicalCubicUnary^2).trace=(-1:ℂ) := by
  have h : canonicalCubicUnary^2=canonicalCubicUnaryᴴ := by
    calc
      _ = (canonicalCubicUnary^2*canonicalCubicUnary)*canonicalCubicUnaryᴴ := by
        rw [Matrix.mul_assoc,canonicalCubicUnary_unitary.2,Matrix.mul_one]
      _ = _ := by rw [←pow_succ,canonicalCubicUnary_cube,Matrix.one_mul]
  simp [h,canonicalCubicUnary_trace]

private theorem localTensorTrace (a b : ℕ) :
    (tensorPower (canonicalCubicUnary^a) 3*tensorPower (canonicalCubicUnary^b) 3).trace=
      ((canonicalCubicUnary^(a+b)).trace)^3 := by
  rw [←tensorPower_mul,←pow_add,FiniteCharacterAsymptotics.trace_tensorPower]

/-- The indicated cube root of unity acts on exactly three coordinates. -/
def threeCoordinateCubic {n : ℕ} (p : Placement 3 n) : MatUnit (Bits n) :=
  placementUnitHom p (cubicChargeUnit 3)

theorem threeCoordinateCubic_pow {n : ℕ} (p : Placement 3 n) (j : ℕ) :
    ((threeCoordinateCubic p)^j : QubitMatrix n)=place p (tensorPower (canonicalCubicUnary^j) 3) := by
  rw [threeCoordinateCubic,placementUnitHom_val]
  change (place p (tensorPower canonicalCubicUnary 3))^j=_
  induction j with
  | zero => rw [pow_zero,pow_zero,tensorPower_one,place_one]
  | succ j ih => rw [pow_succ,ih,pow_succ,tensorPower_mul,place_mul]

theorem threeCoordinateCubic_cube {n : ℕ} (p : Placement 3 n) : (threeCoordinateCubic p)^3=1 := by
  apply Units.ext
  change (threeCoordinateCubic p : QubitMatrix n)^3=1
  rw [threeCoordinateCubic_pow,canonicalCubicUnary_cube,tensorPower_one,place_one]

theorem threeCoordinateCubic_commute {n : ℕ} (p : Placement 3 n) (j : ℕ) :
    Commute (cubicChargeUnit n) ((threeCoordinateCubic p)^j) := by
  change cubicChargeUnit n*(threeCoordinateCubic p)^j=(threeCoordinateCubic p)^j*cubicChargeUnit n
  apply Units.ext
  change tensorPower canonicalCubicUnary n * (threeCoordinateCubic p : QubitMatrix n)^j =
    (threeCoordinateCubic p : QubitMatrix n)^j * tensorPower canonicalCubicUnary n
  rw [threeCoordinateCubic_pow]
  exact (tensorPower_commute_place p canonicalCubicUnary
    (A := tensorPower (canonicalCubicUnary^j) 3) (by
    rw [tensorPower_pow_local]
    exact (Commute.refl _).pow_right j)).eq
  where
    tensorPower_pow_local (m : ℕ) : tensorPower (canonicalCubicUnary^m) 3=(tensorPower canonicalCubicUnary 3)^m := by
      induction m with
      | zero => rw [pow_zero,pow_zero,tensorPower_one]
      | succ m ih => rw [pow_succ,tensorPower_mul,ih,pow_succ]

/-- Both literal restrictions have exactly computable traces. -/
theorem canonical_three_coordinate_charge_trace {n : ℕ} (hn : 3≤n) (p : Placement 3 n)
    (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) (j : Fin 2) :
    let X := (threeCoordinateCubic p)^(j.val+1)
    let R := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit X
      (threeCoordinateCubic_commute p (j.val+1)))
    (R:Mat (cubicChargeIndex n ζ)).trace=
      (-(2:ℂ)^(n-3)-(-1:ℂ)^n)/3-3*(-1:ℂ)^n*(if j=0 then ζ else ζ^2) := by
  dsimp only
  classical
  let D := collectiveOperator canonicalCubicUnary n
  have hD : D^3=1 := by rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  have hz : ζ^2+ζ+1=0 := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
    (sub_ne_zero.mpr hζ₀)
  have hs : (-1:ℂ)^(n-3)=-(-1:ℂ)^n := by
    conv_rhs => rw [show n=(n-3)+3 by omega,pow_add]
    ring
  let Z : MatUnit (Bits n) := (threeCoordinateCubic p)^(j.val+1)
  let A : Module.End ℂ (Bits n→ℂ) := Matrix.toLinAlgEquiv' (Z:QubitMatrix n)
  let E := D.eigenspace ζ
  let Θ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
  have hAC : Commute D A :=
    (threeCoordinateCubic_commute p (j.val+1)).map
      ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp
        (Units.coeHom (QubitMatrix n)))
  let S := commutingEigenspaceRestriction D A ζ hAC
  have hVal : (cubicChargeRestrictionUnit n ζ
      (cubicChargeCentralizingUnit Z (threeCoordinateCubic_commute p (j.val+1)))).val = Θ S := by
    exact cubicChargeRestrictionUnit_val ζ Z (threeCoordinateCubic_commute p (j.val+1))
  have hΘtr (B : Module.End ℂ E) : (Θ B).trace=LinearMap.trace ℂ E B := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ E)]
    rfl
  have hRT : (cubicChargeRestrictionUnit n ζ
      (cubicChargeCentralizingUnit Z (threeCoordinateCubic_commute p (j.val+1)))).val.trace =
      LinearMap.trace ℂ E S :=
    (congrArg Matrix.trace hVal).trans (hΘtr S)
  have hFourier : LinearMap.trace ℂ E S =
      (LinearMap.trace ℂ (Bits n→ℂ) A+ζ^2*LinearMap.trace ℂ (Bits n→ℂ) (D*A)+
        ζ*LinearMap.trace ℂ (Bits n→ℂ) (D^2*A))/3 :=
    trace_commutingEigenspaceRestriction D A ζ hAC hD hζ
  rw [hRT,hFourier]
  let X := place p (tensorPower (canonicalCubicUnary^(j.val+1)) 3)
  have hA : A=Matrix.toLinAlgEquiv' X := by
    exact congrArg (fun M : QubitMatrix n => Matrix.toLinAlgEquiv' M)
      (threeCoordinateCubic_pow p (j.val+1))
  have htraceMatrix (M : QubitMatrix n) :
      LinearMap.trace ℂ (Bits n→ℂ) (Matrix.toLinAlgEquiv' M)=M.trace :=
    Matrix.trace_toLin'_eq M
  have htrace₀ : LinearMap.trace ℂ (Bits n→ℂ) (Matrix.toLinAlgEquiv' X)=
      ((canonicalCubicUnary^(j.val+1)).trace)^3*(2:ℂ)^(n-3) := by
    rw [htraceMatrix]
    have h := trace_placed_tensor_product p (1:UnaryMatrix) (tensorPower (canonicalCubicUnary^(j.val+1)) 3)
    simpa [X,tensorPower_one,FiniteCharacterAsymptotics.trace_tensorPower,Matrix.trace_one,Bit] using h
  have htrace₁ : LinearMap.trace ℂ (Bits n→ℂ) (D*Matrix.toLinAlgEquiv' X)=
      ((canonicalCubicUnary^(1+(j.val+1))).trace)^3*(-(-1:ℂ)^n) := by
    change LinearMap.trace ℂ (Bits n→ℂ)
      (Matrix.toLinAlgEquiv' (tensorPower canonicalCubicUnary n)*Matrix.toLinAlgEquiv' X)=_
    rw [←map_mul,htraceMatrix,show X=place p (tensorPower (canonicalCubicUnary^(j.val+1)) 3) from rfl,
      trace_placed_tensor_product,canonicalCubicUnary_trace,hs]
    exact congrArg (fun z : ℂ => z*(-(-1:ℂ)^n)) (by simpa using localTensorTrace 1 (j.val+1))
  have htrace₂ : LinearMap.trace ℂ (Bits n→ℂ) (D^2*Matrix.toLinAlgEquiv' X)=
      ((canonicalCubicUnary^(2+(j.val+1))).trace)^3*(-(-1:ℂ)^n) := by
    rw [show D^2=collectiveOperator (canonicalCubicUnary^2) n from collectiveOperator_pow _ _ _]
    change LinearMap.trace ℂ (Bits n→ℂ)
      (Matrix.toLinAlgEquiv' (tensorPower (canonicalCubicUnary^2) n)*Matrix.toLinAlgEquiv' X)=_
    rw [←map_mul,htraceMatrix,show X=place p (tensorPower (canonicalCubicUnary^(j.val+1)) 3) from rfl,
      trace_placed_tensor_product,canonicalTrace_sq,hs,localTensorTrace]
  rw [hA,htrace₀,htrace₁,htrace₂]
  have h₄ : canonicalCubicUnary^4=canonicalCubicUnary := by
    rw [pow_succ,canonicalCubicUnary_cube,one_mul]
  fin_cases j
  · norm_num [canonicalCubicUnary_trace,canonicalTrace_sq,canonicalCubicUnary_cube,Matrix.trace_one,Bit]
    linear_combination ((-1:ℂ)^n/3)*hz
  · norm_num [canonicalCubicUnary_trace,canonicalTrace_sq,canonicalCubicUnary_cube,h₄,Matrix.trace_one,Bit]
    linear_combination ((-1:ℂ)^n/3)*hz

/-- The trace cube distinguishes opposite three-coordinate cubics on a
specified nonreal charge when the natural dimension is at least eight. -/
theorem canonical_three_coordinate_charge_trace_cube_ne {n : ℕ} (hn : 8≤n) (p : Placement 3 n)
    (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) :
    let X := threeCoordinateCubic p
    let R (j : ℕ) := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (X^j)
      (threeCoordinateCubic_commute p j))
    ((R 1).val.trace)^3≠((R 2).val.trace)^3 := by
  dsimp only
  classical
  let s := (-1:ℂ)^n
  let a := (-(2:ℂ)^(n-3)-s)/3
  let b := -3*s
  have hs : s≠0 := pow_ne_zero _ (by norm_num)
  have hs₂ : s^2=1 := by
    change ((-1:ℂ)^n)^2=1
    rw [←pow_mul,mul_comm n 2,pow_mul]
    norm_num
  have hsmall : 32≤(2:ℕ)^(n-3) := by
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 5≤n-3)
  have hsmall' : (32:ℂ)≤(2:ℂ)^(n-3) := by exact_mod_cast hsmall
  have hs' : s=1 ∨ s=-1 := by
    have he : (s-1)*(s+1)=0 := by linear_combination hs₂
    exact (mul_eq_zero.mp he).elim (fun h => Or.inl (sub_eq_zero.mp h))
      (fun h => Or.inr (by linear_combination h))
  have ha : a≠0 := by rcases hs' with h | h <;> dsimp [a] <;> rw [h] <;> linarith
  have hab : a-b≠0 := by rcases hs' with h | h <;> dsimp [a,b] <;> rw [h] <;> linarith
  have hb : b≠0 := mul_ne_zero (by norm_num) hs
  have hz : ζ^2+ζ+1=0 := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
    (sub_ne_zero.mpr hζ₀)
  have hzz : ζ-ζ^2≠0 := by
    intro he
    have hmul : ζ*(1-ζ)=0 := by linear_combination he
    rcases mul_eq_zero.mp hmul with he | he
    · simp [he] at hζ
    · exact hζ₀ (sub_eq_zero.mp he).symm
  have hf (x : ℂ) (hx : x^2+x+1=0) (hx₃ : x^3=1) :
      (a+b*x)^3=(a^3-3*a*b^2+b^3)+3*a*b*(a-b)*x := by
    linear_combination 3*a*b^2*hx+b^3*hx₃
  have hz₂ : (ζ^2)^2+ζ^2+1=0 := by
    rw [←pow_mul,show (2*2:ℕ)=3+1 by decide,pow_add,hζ,one_mul,pow_one]
    linear_combination hz
  have hz₂₃ : (ζ^2)^3=1 := by rw [←pow_mul,mul_comm 2 3,pow_mul,hζ,one_pow]
  have h₁ := canonical_three_coordinate_charge_trace (by omega) p ζ hζ hζ₀ 0
  have h₂ := canonical_three_coordinate_charge_trace (by omega) p ζ hζ hζ₀ 1
  simp only [Fin.val_zero,Fin.val_one,zero_add,ite_true,if_neg (by decide : (1:Fin 2)≠0)] at h₁ h₂
  rw [h₁,h₂]
  change (a-3*s*ζ)^3≠(a-3*s*ζ^2)^3
  have hform (x : ℂ) : a-3*s*x=a+b*x := by dsimp only [b]; ring
  rw [hform ζ,hform (ζ^2)]
  rw [hf ζ hz hζ,hf (ζ^2) hz₂ hz₂₃]
  intro he
  have hc : 3*a*b*(a-b)*(ζ-ζ^2)=0 := by linear_combination he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) hab) hzz) hc

/-- No projective matrix conjugation exchanges the canonical restrictions
of the cubic and its field-involuted inverse. -/
theorem canonical_three_coordinate_charge_not_projectively_conjugate {n : ℕ}
    (hn : 8≤n) (p : Placement 3 n) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (C : MatUnit (cubicChargeIndex n ζ)) :
    let X := threeCoordinateCubic p
    let R (j : ℕ) := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (X^j)
      (threeCoordinateCubic_commute p j))
    project (C*R 1*C⁻¹)≠project (R 2) := by
  dsimp only
  let X := threeCoordinateCubic p
  let R (j : ℕ) := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (X^j)
    (threeCoordinateCubic_commute p j))
  letI : Nonempty (cubicChargeIndex n ζ) := by
    suffices h : 0<finrank ℂ (cubicChargeEigenspace n ζ) from ⟨⟨0,h⟩⟩
    have hd := nonreal_cubic_sector_degree n ζ hζ hζ₀
    have hp : 256≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
    by_contra! hz
    have hz' : finrank ℂ (cubicChargeEigenspace n ζ)=0 := by omega
    change 3*(finrank ℂ (cubicChargeEigenspace n ζ):ℤ)=(2:ℤ)^n-(-1)^n at hd
    rw [hz'] at hd
    have hp' : (256:ℤ)≤(2:ℤ)^n := by exact_mod_cast hp
    have hs : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n=-1 := by
      have hsq : ((-1:ℤ)^n)^2=1 := by rw [←pow_mul,mul_comm n 2,pow_mul]; norm_num
      have hh : (((-1:ℤ)^n)-1)*(((-1:ℤ)^n)+1)=0 := by linear_combination hsq
      exact (mul_eq_zero.mp hh).elim (fun h => Or.inl (sub_eq_zero.mp h))
        (fun h => Or.inr (by omega))
    rcases hs with hs | hs <;> omega
  have hR (j : ℕ) : (R j)^3=1 := by
    rw [show R j=cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (X^j)
      (threeCoordinateCubic_commute p j)) from rfl,←map_pow]
    have he : (cubicChargeCentralizingUnit (X^j) (threeCoordinateCubic_commute p j))^3=1 := by
      apply Subtype.ext
      change (X^j)^3=1
      rw [←pow_mul,mul_comm j 3,pow_mul,threeCoordinateCubic_cube,one_pow]
    rw [he,map_one]
  intro he
  exact canonical_three_coordinate_charge_trace_cube_ne hn p ζ hζ hζ₀
    (trace_cube_eq_of_projective_conj _ _ C (hR 1) (hR 2) he)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
