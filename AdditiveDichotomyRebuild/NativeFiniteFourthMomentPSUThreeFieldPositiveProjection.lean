import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherActualSpectrum

/-! The original order-three cyclic average gives the ordinary point projection. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {G ι I : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype I] [DecidableEq I]

def orderThreeRootAverage (ρ : G →* Matrix.unitaryGroup ι ℂ) (t : G) : Mat ι :=
  (3:ℂ)⁻¹ • (1+(ρ t).val+(ρ t⁻¹).val)

private theorem orderThreeRootAverage_inverse (ρ : G →* Matrix.unitaryGroup ι ℂ) (t : G) :
    orderThreeRootAverage ρ t⁻¹=orderThreeRootAverage ρ t := by
  simp only [orderThreeRootAverage,inv_inv]
  congr 1
  abel

private theorem orderThreeRootAverage_conj (ρ : G →* Matrix.unitaryGroup ι ℂ) (g t : G) :
    conjugationRepresentation (matrixUnitHom ρ) g (orderThreeRootAverage ρ t) =
      orderThreeRootAverage ρ (g*t*g⁻¹) := by
  let u := matrixUnitHom ρ
  have h (x : G) : conjugationRepresentation u g (u x : Mat ι)= (u (g*x*g⁻¹) : Mat ι) := by
    change (u g : Mat ι)*(u x : Mat ι)*(↑(u g)⁻¹ : Mat ι)=_
    rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul]
  have h1 : conjugationRepresentation u g (1 : Mat ι)=1 := by simpa using h (1:G)
  change conjugationRepresentation u g ((3:ℂ)⁻¹ • (1+(u t : Mat ι)+(u t⁻¹ : Mat ι))) = _
  rw [map_smul,map_add,map_add,h1,h,h]
  change _=(3:ℂ)⁻¹ • (1+(u (g*t*g⁻¹):Mat ι)+(u ((g*t*g⁻¹)⁻¹):Mat ι))
  rw [show g*t⁻¹*g⁻¹=(g*t*g⁻¹)⁻¹ by group]

private theorem orderThreeRootAverage_form (ρ : G →* Matrix.unitaryGroup ι ℂ) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι)) (t : G) :
    formAdjoint B (orderThreeRootAverage ρ t)=orderThreeRootAverage ρ t := by
  let u := matrixUnitHom ρ
  change formAdjoint B ((3:ℂ)⁻¹ • (1+(u t:Mat ι)+(u t⁻¹:Mat ι)))=_
  rw [map_smul,map_add,map_add,formAdjoint_one,
    formAdjoint_representation u B hB,formAdjoint_representation u B hB]
  exact orderThreeRootAverage_inverse ρ t

/-- From the same literal root pair used for the signed projection, the
cyclic average gives the ordinary point projection and all its traces. -/
theorem actual_order_three_positive_projection_with_trace
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3≤Fintype.card ι)
    (B : MatUnit ι) {s : ℂ} (hs : s=1 ∨ s= -1)
    (hsB : (B:Mat ι).transpose=s • (B:Mat ι))
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose=(B:Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (η : G →* Equiv.Perm I) (t : I → G)
    (hconj : ∀ g x, g*t x*g⁻¹=t (η g x) ∨ g*t x*g⁻¹=(t (η g x))⁻¹)
    (x₀ : I) (hn : ∀ c : ℂ, orderThreeRootAverage ρ (t x₀)≠c • 1) :
    ∃ P : Matrix I I ℂ, P*P=P ∧ P*rankThreeAllOnes I=0 ∧
      P.trace=(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+s)/2-1 ∧
      (∀ g x y, P (η g x) (η g y)=P x y) ∧
      ∀ g, LinearMap.trace ℂ _ ((formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation g)=
        ∑ x, P (η g⁻¹ x) x := by
  classical
  letI : MulAction G I :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x=x; rw [map_one]; rfl
      mul_smul := fun g k x => by change η (g*k) x=η g (η k x); rw [map_mul]; rfl }
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  letI : IsIrreducible W.toRepresentation := formFixedTraceless_irreducible_of_moment_three
    ρ hd B hs hsB hB hM
  let M (x : I) := orderThreeRootAverage ρ (t x)
  let V (x : I) : W.toSubmodule := ⟨(traceFree (M x)).val,(mem_formFixedTraceless B _).mpr
    ⟨(traceFree (M x)).property,by
      change formAdjoint B (M x-(Matrix.trace (M x)/(Fintype.card ι:ℂ)) • 1)=_
      rw [map_sub,map_smul,formAdjoint_one,show formAdjoint B (M x)=M x from
        orderThreeRootAverage_form ρ B hB _]; rfl⟩⟩
  have hV (g : G) (x : I) : V (η g x)=W.toRepresentation g (V x) := by
    apply Subtype.ext
    change (traceFree (M (η g x))).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (M x)).val
    rw [traceFree_conjugation,orderThreeRootAverage_conj]
    rcases hconj g x with he | he
    · rw [he]
    · rw [he,orderThreeRootAverage_inverse]
  have hV₀ : V x₀≠0 := by
    intro he
    have hw : (traceFree (M x₀)).val=0 := congrArg Subtype.val he
    exact hn _ (sub_eq_zero.mp hw)
  have hSpan := span_eq_top_of_irreducible_orbit W.toRepresentation hV₀ V
    (fun g => ⟨η g x₀,hV g x₀⟩)
  have hs₂ : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hW : 1<finrank ℂ W.toSubmodule := by
    have hd' : (3:ℚ)≤Fintype.card ι := by exact_mod_cast hd
    have hDim : (finrank ℂ W.toSubmodule : ℚ)=
        (Fintype.card ι:ℚ)*((Fintype.card ι:ℚ)+((if s=1 then 1 else -1):ℚ))/2-1 := by
      apply Rat.cast_injective (α := ℂ)
      push_cast
      rcases hs with rfl | rfl <;> norm_num <;> exact finrank_formFixedTraceless B hs₂ hsB
    have hprod := mul_nonneg (show (0:ℚ)≤(Fintype.card ι:ℚ)-3 by linarith)
      (show (0:ℚ)≤(Fintype.card ι:ℚ)+2 by linarith)
    exact_mod_cast (show (1:ℚ)<finrank ℂ W.toSubmodule by
      rcases hs with rfl | rfl <;> norm_num at hDim <;> nlinarith)
  have hSum : ∑ x : I, V x=0 := invariant_eq_zero_of_irreducible W.toRepresentation hW _ (by
    intro g
    simp_rw [map_sum,← hV]
    exact Equiv.sum_comp (η g) V)
  obtain ⟨P,hPP,hPJ,hPt,hP,hTrace⟩ :=
    point_orbit_projection_with_trace W.toRepresentation V hV hSpan hSum
  exact ⟨P,hPP,hPJ,hPt.trans (finrank_formFixedTraceless B hs₂ hsB),hP,hTrace⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
