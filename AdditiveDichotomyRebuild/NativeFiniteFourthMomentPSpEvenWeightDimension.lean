import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpCrossWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenWeightedParameters
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Pairwise nonreciprocal characters give independent families of
literal weighted matrices on the symplectic points. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open Module Representation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {F : Type} {G ι : Type*} [Field F] [Fintype F] [CharP F 2] [Group G]
  [Fintype ι] [DecidableEq ι] {a : ℕ}

private theorem weighted_root_inv_eq_conjTranspose (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G) (v : LongRootSpace a F) :
    primitiveWeightedRoot η⁻¹ ρ β v=(primitiveWeightedRoot η ρ β v)ᴴ := by
  have he (t : F) : ((ρ (β (spTransvection v t))).val)ᴴ=(ρ (β (spTransvection v t))).val := by
    have he' : (spTransvection v t)⁻¹=spTransvection v t := by
      rw [spTransvection_inv,CharTwo.neg_eq]
    change ((ρ (β (spTransvection v t)))⁻¹).val=_
    rw [←map_inv,←map_inv,he']
  change (∑ t : F, (η⁻¹ : MulChar F ℂ) t • (ρ (β (spTransvection v t))).val) =
    (∑ t : F, η t • (ρ (β (spTransvection v t))).val)ᴴ
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,MulChar.star_apply',he]

/-- The actual weighted matrix at the natural point. -/
def evenWeightedPoint (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G) (x : SpPoint a F) : Mat ι :=
  primitiveWeightedRoot η ρ β (pointRep x)

/-- The actual scalar of the weighted point action. -/
def evenPointCharacter (η : MulChar F ℂ) : Fˣ →* ℂˣ :=
  squareParameterCharacter η

private theorem evenPointCharacter_inv (η : MulChar F ℂ) :
    evenPointCharacter η⁻¹=(evenPointCharacter η)⁻¹ := by
  apply MonoidHom.ext
  intro s
  apply Units.ext
  simp only [evenPointCharacter,squareParameterCharacter,MonoidHom.inv_apply,
    MonoidHom.comp_apply,Units.val_inv_eq_inv_val,powMonoidHom_apply,MulChar.coe_toUnitHom,
    MulChar.inv_apply_eq_inv',inv_inv]

/-- Concrete transport by an actual linear symplectic element. -/
theorem evenWeightedPoint_covariant (η : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (g : StatedSp a F) (x : SpPoint a F) :
    let c := Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
    conjugationRepresentation (matrixUnitHom ρ) (β g) (evenWeightedPoint η ρ β x) =
      (evenPointCharacter η c : ℂ)⁻¹ • evenWeightedPoint η ρ β (g • x) := by
  let c : Fˣ := Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
  have hc : spAct g (pointRep x)=(c:F) • pointRep (g • x) := spPointScale_spec g x
  have he (t : F) : β g*β (spTransvection (pointRep x) t)*(β g)⁻¹ =
      β (spTransvection (spAct g (pointRep x)) ((1:Fˣ).val*t)) := by
    change _=β (spTransvection (spEnd g (pointRep x)) ((1:Fˣ).val*t))
    have h := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj g (pointRep x) t)
    simpa only [map_mul,map_inv,Units.val_one,one_mul] using h
  unfold evenWeightedPoint
  rw [primitiveWeightedRoot_conjugates η ρ β (β g) _ _ 1 he,hc,
    primitiveWeightedRoot_smul η ρ β _ c,Units.val_one,map_one,inv_one,one_smul]
  rfl

private theorem weightedPoint_cross_covariant (η ν : MulChar F ℂ)
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (g : StatedSp a F) (x y : SpPoint a F) :
    let c (z : SpPoint a F) := Units.mk0 (spPointScale g z) (spPointScale_ne_zero g z)
    let M (u v : SpPoint a F) :=
      Matrix.trace (evenWeightedPoint η ρ β u*(evenWeightedPoint ν ρ β v)ᴴ)
    M (g • x) (g • y)=
      (evenPointCharacter η (c x):ℂ)*(evenPointCharacter ν (c y):ℂ)⁻¹*M x y := by
  dsimp only
  let c (z : SpPoint a F) := Units.mk0 (spPointScale g z) (spPointScale_ne_zero g z)
  let S := conjugationRepresentation (matrixUnitHom ρ) (β g)
  have h₁ := evenWeightedPoint_covariant η ρ β g x
  have h₂ := evenWeightedPoint_covariant ν⁻¹ ρ β g y
  dsimp only at h₁ h₂
  simp only [evenPointCharacter_inv,MonoidHom.inv_apply,Units.val_inv_eq_inv_val] at h₂
  have hinv (z : SpPoint a F) :
      evenWeightedPoint ν⁻¹ ρ β z=(evenWeightedPoint ν ρ β z)ᴴ :=
    weighted_root_inv_eq_conjTranspose ν ρ β (pointRep z)
  rw [←hinv,←hinv]
  have htrace (U V : Mat ι) : Matrix.trace (S U*S V)=Matrix.trace (U*V) := by
    let k := matrixUnitHom ρ (β g)
    change Matrix.trace (((k:Mat ι)*U*(↑k⁻¹:Mat ι))*((k:Mat ι)*V*(↑k⁻¹:Mat ι)))=_
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (↑k⁻¹:Mat ι) (k:Mat ι) (V*(↑k⁻¹:Mat ι)),Units.inv_mul,Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using Matrix.trace_units_conj k (U*V)
  let p : ℂ := (evenPointCharacter η (c x):ℂ)
  let q : ℂ := (evenPointCharacter ν (c y):ℂ)
  have hp : p ≠ 0 := (evenPointCharacter η (c x)).ne_zero
  have hq : q ≠ 0 := (evenPointCharacter ν (c y)).ne_zero
  have h := htrace (evenWeightedPoint η ρ β x) (evenWeightedPoint ν⁻¹ ρ β y)
  change Matrix.trace
      ((conjugationRepresentation (matrixUnitHom ρ) (β g)) (evenWeightedPoint η ρ β x) *
       (conjugationRepresentation (matrixUnitHom ρ) (β g)) (evenWeightedPoint ν⁻¹ ρ β y)) = _ at h
  simp only [inv_inv] at h₂
  rw [h₁,h₂,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul] at h
  change (p⁻¹*q) * Matrix.trace
    (evenWeightedPoint η ρ β (g • x)*evenWeightedPoint ν⁻¹ ρ β (g • y)) = _ at h
  change _=p*q⁻¹*_
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hp) hq)
  rw [h]
  field_simp [hp,hq] <;> ring

/-- A family of distinct reciprocal pairs of line characters contributes
the full number of points for each chosen character to the dimension
of every subspace containing the actual weighted roots. -/
theorem even_weighted_points_finrank_lower {I : Type} [Fintype I]
    (ha : 2 ≤ a) (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (β : StatedSp a F →* G) (hβ : Function.Injective β)
    (W : Submodule ℂ (Mat ι))
    (η : I → MulChar F ℂ) (hη : ∀ i, η i ≠ 1)
    (hη₂ : ∀ i, ∃ s : Fˣ, (evenPointCharacter (η i) s)^2 ≠ 1)
    (hEq : Function.Injective (fun i => evenPointCharacter (η i)))
    (hInv : ∀ i j, i ≠ j → evenPointCharacter (η i) ≠ (evenPointCharacter (η j))⁻¹)
    [Fintype (SpPoint a F)]
    (hW : ∀ i x, evenWeightedPoint (η i) ρ β x ∈ W) :
    Fintype.card I * Fintype.card (SpPoint a F) ≤ finrank ℂ W := by
  classical
  let X := SpPoint a F
  let e (i : I) (x : X) := evenWeightedPoint (η i) ρ β x
  let c (g : StatedSp a F) (x : X) :=
    Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
  have hc (g : StatedSp a F) (x : X) :
      spAct g (pointRep x)=(c g x : F) • pointRep (g • x) := spPointScale_spec g x
  let M (i j : I) : Matrix X X ℂ := fun x y => Matrix.trace (e i x*(e j y)ᴴ)
  have hM (i j : I) (g : StatedSp a F) (x y : X) :
      M i j (g • x) (g • y)=
        (evenPointCharacter (η i) (c g x):ℂ)*(evenPointCharacter (η j) (c g y):ℂ)⁻¹*M i j x y :=
    weightedPoint_cross_covariant (η i) (η j) ρ β g x y
  have hdiag (i : I) : ∃ u : ℂ, M i i=u • 1 :=
    spPoint_primitive_matrix_scalar ha (evenPointCharacter (η i)) (hη₂ i) c hc (M i i) (hM i i)
  have hoff (i j : I) (h : i ≠ j) : M i j=0 := by
    have hn : evenPointCharacter (η i) ≠ 1 := by
      intro h
      obtain ⟨s,hs⟩ := hη₂ i
      exact hs (by rw [h,MonoidHom.one_apply,one_pow])
    exact spPoint_cross_weight_matrix_eq_zero (evenPointCharacter (η i)) (evenPointCharacter (η j))
      hn (fun he => h (hEq he)) (hInv i j h) c hc (M i j) (hM i j)
  let v (p : I×X) : W := ⟨e p.1 p.2,hW p.1 p.2⟩
  have hli : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro ξ h p
    have hsum : (∑ q : I×X, ξ q • (v q).val)=0 := by
      simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero] using congrArg Subtype.val h
    have hh := congrArg (fun A : Mat ι => Matrix.trace (A*(e p.1 p.2)ᴴ)) hsum
    rw [Finset.sum_mul,zero_mul,Matrix.trace_sum,Matrix.trace_zero] at hh
    simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at hh
    change (∑ q : I×X, ξ q*M q.1 p.1 q.2 p.2)=0 at hh
    obtain ⟨u,hu⟩ := hdiag p.1
    have hne : M p.1 p.1 p.2 p.2 ≠ 0 := by
      have he := (even_root_weight_traceless_ne_zero (η p.1) (hη p.1) ρ hρ β hβ
        (pointRep_ne_zero p.2)).2
      exact fun hz => he (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz)
    rw [Finset.sum_eq_single p] at hh
    · exact (mul_eq_zero.mp hh).resolve_right hne
    · intro q _ hqp
      by_cases hi : q.1=p.1
      · have hx : q.2 ≠ p.2 := fun h => hqp (Prod.ext hi h)
        rw [hi,hu,Matrix.smul_apply,Matrix.one_apply_ne hx,smul_zero,mul_zero]
      · rw [hoff q.1 p.1 hi,Matrix.zero_apply,mul_zero]
    · simp
  simpa only [Fintype.card_prod] using hli.fintype_card_le_finrank

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
