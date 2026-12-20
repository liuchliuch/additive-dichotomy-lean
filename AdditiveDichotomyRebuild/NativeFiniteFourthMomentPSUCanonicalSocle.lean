import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUCanonicalJordan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSURootGeneration
import AdditiveDichotomyRebuild.NativeCanonicalWeilProjectiveDescent
import AdditiveDichotomyRebuild.NativeMatrixJordanConjugacy

/-! Original and canonical charge projective images coincide, after the
explicit complex-linear or conjugate-linear similarity. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module GateSemantics ProjectiveTower NativeResidualAlmostSimple
open CFSG.Blueprint CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeClassTwoOperatorSystemRepresentatives NativeCanonicalPauliFrame
open NativeCanonicalWeilCenter NativeCyclicChargeNormalizer
open NativeCanonicalWeilTypes NativePauliNormalizerTrace CFSG.LieType.BorelTits
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem range_eq_generated_of_closure_top {X H Y : Type*} [Group H] [Group Y]
    (f : H→*Y) (T : X→H) (hT : Subgroup.closure (Set.range T)=⊤) :
    f.range=Subgroup.closure (Set.range (f ∘ T)) := by
  rw [f.range_eq_map,←hT,MonoidHom.map_closure,← Set.range_comp]

/-- The basis change manufactured by the full Jordan equivalence. -/
abbrev jordanTargetCoordinates {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis ι ℂ (κ→ℂ)) : Mat κ ≃ₐ[ℂ] Mat ι :=
  (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=κ)).trans (LinearMap.toMatrixAlgEquiv b)

/-- The actual socle representations, in canonical charge coordinates,
have the same projective image in the linear or contragredient case. -/
theorem psu_two_moment_two_canonical_socle
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ}
    (h : UnitaryFieldData 2 1 F) (hε : ε≤1) (hn : 8≤2*r+ε)
    (hK : LieModel K .PSU (2*r+ε) 2 1) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (p : Placement 4 (2*r+ε)) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε→socleLift A)
    (η : G→*Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1) (hTnc : ∀ L, (T L).val∉Subgroup.center G)
    (hT : ∀ L, u (socleLiftProjection A (T L))=hypProjectiveLineTransvection h (by omega) L)
    (hη : ∀ g L, g*(T L).val*g⁻¹=(T (η g L)).val)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g=hypProjLineAction h r ε q) :
    let n := 2*r+ε
    let κ := cubicChargeIndex n ζ
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (hU : ∀ g, project (U g)=«Π» g)
      (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
      (b : Basis ι ℂ (κ→ℂ)) (D : MatUnit ι) (S : G→*MatUnit κ),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (((∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          (D:Mat ι)*(ρ g).val*(↑D⁻¹:Mat ι))) ∨
       (∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          ((D:Mat ι)*(ρ g⁻¹).val*(↑D⁻¹:Mat ι))ᵀ)) ∧
      ((project.comp S).comp (socleLift A).subtype).range=
        (cubicChargeProjectiveAction ζ «Π» U hU hC).range ∧
      ∀ (g : socleLift A) (z : hypSU h r ε),
        hypProj h r ε z=u (socleLiftProjection A g) →
        project (S g.val)=cubicChargeProjectiveAction ζ «Π» U hU hC z := by
  classical
  let n := 2*r+ε
  let κ := cubicChargeIndex n ζ
  obtain ⟨J,«Π»,U,V,hVC,Φ,hJsurj,hJs,hUd,hVproj,hΦT,hΦ₁,_,hΦJ⟩ :=
    psu_two_moment_two_canonical_jordan ρ hρ hd hm A eK h hε hn hK hF w hw p ζ hζ hζ₀
      u T η hT₂ hTnc hT hη hinner
  let hU (g : hypSU h r ε) := (hUd g).1
  let hC (g : hypSU h r ε) := (hUd g).2.1
  let σ := cubicChargeProjectiveAction ζ «Π» U hU hC
  letI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hDegree := psu_two_moment_two_exact_degree ρ hρ hd hm A eK hn hK
  have hCard : Fintype.card ι=Fintype.card κ := by
    rw [Fintype.card_fin]
    have hSource : 3*(Fintype.card ι:ℤ)=(2:ℤ)^n-(-1)^n := hDegree
    have hTarget : 3*(finrank ℂ (cubicChargeEigenspace n ζ):ℤ)=(2:ℤ)^n-(-1)^n :=
      nonreal_cubic_sector_degree n ζ hζ hζ₀
    have hcast : (Fintype.card ι:ℤ)=(finrank ℂ (cubicChargeEigenspace n ζ):ℤ) :=
      mul_left_cancel₀ (by norm_num : (3:ℤ)≠0) (hSource.trans hTarget.symm)
    exact_mod_cast hcast
  obtain ⟨b,D,hb⟩ := matrix_jordan_basis_conjugacy Φ hCard hΦJ
  let Q := jordanTargetCoordinates b
  let R : G→*Mat ι := (Units.coeHom _).comp (matrixUnitHom ρ)
  let M := hypUnitaryLineTransvection h (by omega : 3≤n)
  let σ₀ := QuotientGroup.lift (hypScalars h r ε) σ
    (hypScalars_le_ker_cubicChargeProjectiveAction h ζ hζ hF w hw J hJs «Π» U hU hC (fun g => (hUd g).2.2))
  let π := u.toMonoidHom.comp (socleLiftProjection A)
  have hcompare (S : G→*MatUnit κ)
      (hS : ∀ L, (S (T L).val:Mat κ)=Φ (R (T L).val)) :
      ((project.comp S).comp (socleLift A).subtype).range=σ.range ∧
      ∀ (g : socleLift A) (z : hypSU h r ε),
        hypProj h r ε z=u (socleLiftProjection A g) → project (S g.val)=σ z := by
    let ψ := (project.comp S).comp (socleLift A).subtype
    have hEq (L : UnitaryLines h r ε) : ψ (T L)=σ (M L) := by
      rw [cubicChargeProjectiveAction_eq ζ «Π» U hU hC (M L) (V L) (hVC L) (hVproj L)]
      apply congrArg project
      apply Units.ext
      change (S (T L).val : Mat κ) =
        (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (V L) (hVC L)) : Mat κ)
      rw [hS L,cubicChargeRestrictionUnit_val]
      exact hΦT L
    have hgen := psu_two_original_line_lifts_generate h A hn u T hT
    have hmatch : ψ=σ₀.comp π := MonoidHom.eq_of_eqOn_dense hgen (by
      rintro _ ⟨L,rfl⟩
      change ψ (T L)=σ₀ (u (socleLiftProjection A (T L)))
      rw [hT]
      exact hEq L)
    refine ⟨?_,?_⟩
    · change ψ.range=σ.range
      rw [range_eq_generated_of_closure_top ψ T hgen,
        range_eq_generated_of_closure_top σ M (hypUnitaryLineTransvections_generate h hn)]
      exact congrArg Subgroup.closure (congrArg Set.range (funext hEq))
    · intro g z hz
      change ψ g=σ₀ (hypProj h r ε z)
      rw [hmatch,MonoidHom.comp_apply,hz]
      rfl
  have hconj_mul (X Y : Mat ι) :
      (D:Mat ι)*(X*Y)*(↑D⁻¹:Mat ι)=
      ((D:Mat ι)*X*(↑D⁻¹:Mat ι))*((D:Mat ι)*Y*(↑D⁻¹:Mat ι)) := by
    have hD : (↑D⁻¹:Mat ι)*(D:Mat ι)=1 := by simp [←Units.val_mul]
    symm
    calc
      _ = (D:Mat ι)*X*((↑D⁻¹:Mat ι)*(D:Mat ι))*Y*(↑D⁻¹:Mat ι) := by simp only [mul_assoc]
      _ = _ := by rw [hD,mul_one]; simp only [mul_assoc]
  have hQmul (X Y : Mat κ) : Q (X*Y)=Q X*Q Y := map_mul Q X Y
  rcases hb with hb | hb
  · have hbQ (X : Mat ι) : Q (Φ X)=(D:Mat ι)*X*(↑D⁻¹:Mat ι) := by
      change LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (Φ X)) = _
      exact hb X
    have hmul (X Y : Mat ι) : Φ (X*Y)=Φ X*Φ Y := by
      apply Q.injective
      rw [hQmul,hbQ,hbQ,hbQ]
      exact hconj_mul X Y
    let f : G→*Mat κ :=
      { toFun := fun g => Φ (R g)
        map_one' := by rw [map_one,hΦ₁]
        map_mul' x y := by rw [map_mul,hmul] }
    let S := f.toHomUnits
    exact ⟨J,«Π»,U,hU,hC,b,D,S,hJsurj,hJs,fun g => (hUd g).2.2,
      Or.inl (fun g => hbQ (R g)),hcompare S (fun _ => rfl)⟩
  · have hb' (X : Mat ι) : Q (Φ X)=((D:Mat ι)*X*(↑D⁻¹:Mat ι))ᵀ := by
      change LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' (Φ X)) = _
      have hh := congrArg Matrix.transpose (hb X)
      simpa only [Matrix.transpose_transpose] using hh
    have hmul (X Y : Mat ι) : Φ (X*Y)=Φ Y*Φ X := by
      apply Q.injective
      rw [hQmul,hb',hb',hb',←Matrix.transpose_mul]
      apply congrArg Matrix.transpose
      exact hconj_mul X Y
    let f : G→*Mat κ :=
      { toFun := fun g => Φ (R g⁻¹)
        map_one' := by rw [inv_one,map_one,hΦ₁]
        map_mul' x y := by rw [_root_.mul_inv_rev,map_mul,hmul] }
    let S := f.toHomUnits
    refine ⟨J,«Π»,U,hU,hC,b,D,S,hJsurj,hJs,fun g => (hUd g).2.2,
      Or.inr (fun g => hb' (R g⁻¹)),hcompare S ?_⟩
    intro L
    change Φ (R ((T L).val)⁻¹)=Φ (R (T L).val)
    have hI : (T L)⁻¹=T L := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hT₂ L)
    rw [show ((T L).val)⁻¹=(T L).val from congrArg Subtype.val hI]

/-- Choose the actual binary-unitary model and its root lifts from the
specified Lie-model witness. The charge may be either nonidentity cube root. -/
theorem psu_two_moment_two_canonical_socle_of_lie_model
    (ρ : G→*Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (eK : A.simpleSubgroup ≃* K) {r ε : ℕ} (hε : ε≤1) (hn : 8≤2*r+ε)
    (hK : LieModel K .PSU (2*r+ε) 2 1) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) :
    let n := 2*r+ε
    let κ := cubicChargeIndex n ζ
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2)
      (h : UnitaryFieldData 2 1 F) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
      (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (hU : ∀ g, project (U g)=«Π» g)
      (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
      (b : Basis ι ℂ (κ→ℂ)) (D : MatUnit ι) (S : G→*MatUnit κ),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      ((∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          (D:Mat ι)*(ρ g).val*(↑D⁻¹:Mat ι)) ∨
       (∀ g : G, jordanTargetCoordinates b (S g : Mat κ)=
          ((D:Mat ι)*(ρ g⁻¹).val*(↑D⁻¹:Mat ι))ᵀ)) ∧
      ((project.comp S).comp (socleLift A).subtype).range=
        (cubicChargeProjectiveAction ζ «Π» U hU hC).range := by
  classical
  obtain ⟨F,_,_,h,u,T,η,hT,hη,hinner⟩ :=
    psu_two_actual_line_transvections_with_lift A eK (by omega : 1≤r) hε hn hK
  letI : CharP F 2 := h.charP
  have hF : Nat.card F=4 := by simpa using h.card
  obtain ⟨a,ha⟩ := h.exists_bar_ne
  have ha₀ : a≠0 := fun he => ha (by simp [he])
  have ha₁ : a≠1 := fun he => ha (by simp [he])
  let w := Units.mk0 a ha₀
  have hw : w≠1 := fun he => ha₁ (congrArg Units.val he)
  let p : Placement 4 (2*r+ε) := Fin.castLEEmb (by omega)
  obtain ⟨J,«Π»,U,hU,hC,b,D,S,hJ,hJs,hact,hS,heq,_⟩ :=
    psu_two_moment_two_canonical_socle ρ hρ hd hm A eK h hε hn hK hF w hw p ζ hζ hζ₀ u T η
      (fun L => (hT L).1) (fun L => (hT L).2.1) (fun L => (hT L).2.2) hη hinner
  exact ⟨F,inferInstance,inferInstance,inferInstance,h,hF,w,hw,J,«Π»,U,hU,hC,b,D,S,hJ,hJs,hact,hS,heq⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
