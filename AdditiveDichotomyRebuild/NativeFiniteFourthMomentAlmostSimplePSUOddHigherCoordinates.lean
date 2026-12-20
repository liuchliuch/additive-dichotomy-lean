import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherModelRoots

/-! The actual coordinate changes between the two Axiom unitary models. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Matrix Module
open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Universal.Unitary.SUExtras
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open scoped Matrix MatrixGroups Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [Finite F] {p f m r ε : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F = (p^f)^2) (h : UnitaryFieldData p f F)
local notation "σ" => unitaryInvolution F p f
local notation "V" => (HypIndex r ε → F)
local notation "Z" => center0 σ (unitaryInvolution_involutive hF) (m := m)

private def coordinateDimension {a b : ℕ} (e : a=b) : (Fin a → F) ≃ₗ[F] (Fin b → F) := by
  subst b
  exact LinearEquiv.refl _ _

private def specialUnitaryDimension {a b : ℕ} (e : a=b) : SU σ a ≃* SU σ b := by
  subst b
  exact MulEquiv.refl _

def projectiveUnitaryDimension {a b : ℕ} (e : a=b) :
    StatedProj (StatedSU a (p^f) F) ≃* StatedProj (StatedSU b (p^f) F) := by
  subst b
  exact MulEquiv.refl _

private theorem coordinateDimension_form {a b : ℕ} (e : a=b) (x y : Fin a → F) :
    aform σ (coordinateDimension e x) (coordinateDimension e y) = aform σ x y := by
  subst b
  rfl

private theorem coordinateDimension_action {a b : ℕ} (e : a=b)
    (g : SU σ a) (x : Fin a → F) :
    mat σ b (specialUnitaryDimension e g) *ᵥ coordinateDimension e x =
      coordinateDimension e (mat σ a g *ᵥ x) := by
  subst b
  rfl

private theorem projectiveUnitaryDimension_proj {a b : ℕ} (e : a=b) (g : SU σ a) :
    projectiveUnitaryDimension (F := F) (p := p) (f := f) e (standardProjective hF g) =
      standardProjective hF (specialUnitaryDimension e g) := by
  subst b
  rfl

/-- The antidiagonal center projects onto the full root at a concrete line
in Axiom's natural action. Both quotient projections agree under the
same choice of Witt and hyperbolic coordinates. -/
theorem exists_projective_unitary_center_line_with_lift
    (hm : m+2 = 2*r+ε) (hn : 1 ≤ 2*r+ε) :
    ∃ (u : StatedProj (StatedSU (m+2) (p^f) F) ≃* hypPSU h r ε)
      (L : hypIsotropicLines h r ε) (j : SU σ (m+2) ≃* hypSU h r ε),
      Set.range (fun z : Z => u (standardProjective hF z.val)) = lineRootElements h L ∧
        ∀ g, u (standardProjective hF g)=hypProj h r ε (j g) := by
  obtain ⟨R,hR⟩ := exists_isHypTransport (r := r) (ε := ε) h
  let P := (exists_wittMatrix hF (2*r+ε)).choose
  have hP := (exists_wittMatrix hF (2*r+ε)).choose_spec
  let C := coordinateDimension (F := F) hm
  let D := specialUnitaryDimension (F := F) (p := p) (f := f) hm
  let pL := DistribMulAction.toLinearEquiv F (Fin (2*r+ε) → F) P
  let T := C.trans (pL.trans (transportEquiv h hR).symm)
  let j := D.trans ((equivStatedSU hF (2*r+ε)).trans (hypTransport h hR).symm)
  let u₀ := hypPSUEquivStatedProj h hR hn
  let u := (projectiveUnitaryDimension (F := F) (p := p) (f := f) hm).trans u₀.symm
  have hform (x y : Fin (m+2) → F) : hypForm h r ε (T x) (T y) = aform σ x y := by
    change hypForm h r ε (transportInv h R *ᵥ (P.val *ᵥ C x))
      (transportInv h R *ᵥ (P.val *ᵥ C y)) = _
    rw [hypForm_transportInv hR,wittMatrix_isometry h P hP,coordinateDimension_form]
  have hact (g : SU σ (m+2)) (x : Fin (m+2) → F) :
      j g • T x = T (mat σ (m+2) g *ᵥ x) := by
    change ((hypTransport h hR).symm (equivStatedSU hF (2*r+ε) (D g))).val.val *ᵥ
      (transportInv h R *ᵥ (P.val *ᵥ C x)) =
        transportInv h R *ᵥ (P.val *ᵥ C (mat σ (m+2) g *ᵥ x))
    rw [coe_hypTransport_symm,← mulVec_mulVec,← mulVec_mulVec,
      mulVec_mulVec (P.val *ᵥ C x) R (transportInv h R),mul_transportInv hR,
      one_mulVec,← coordinateDimension_action hm]
    exact congrArg (fun y => transportInv h R *ᵥ y)
      (wittMatrix_intertwines P hP (D g) (C x))
  have huv (g : SU σ (m+2)) : u (standardProjective hF g) = hypProj h r ε (j g) := by
    apply u₀.injective
    change u₀ (u₀.symm (projectiveUnitaryDimension hm (standardProjective hF g))) = _
    rw [MulEquiv.apply_symm_apply,projectiveUnitaryDimension_proj,
      hypPSUEquivStatedProj_hypProj]
    change standardProjective hF (D g) =
      QuotientGroup.mk (hypTransport h hR ((hypTransport h hR).symm
        (equivStatedSU hF (2*r+ε) (D g))))
    rw [MulEquiv.apply_symm_apply]
    rfl
  have h0 : (e0 : Fin (m+2) → F) ≠ 0 := by
    intro he
    have he' := congrFun he (0 : Fin (m+2))
    simpa [e0] using he'
  have hTv : T e0 ≠ 0 := fun he => h0 (T.injective (he.trans T.map_zero.symm))
  have hIso : hypForm h r ε (T e0) (T e0) = 0 := by
    rw [hform,aform_e0_left,e0_apply_of_ne (zero_ne_last (m := m)).symm]
  let L : hypIsotropicLines h r ε :=
    ⟨F ∙ T e0, span_mem_hypIsotropicLines h hTv hIso⟩
  refine ⟨u,L,j,?_,huv⟩
  simp_rw [huv]
  exact projective_root_image_of_isometry hF h T j hform hact L rfl

/-- The projective point attached to the distinguished antidiagonal center. -/
theorem exists_projective_unitary_center_line
    (hm : m+2 = 2*r+ε) (hn : 1 ≤ 2*r+ε) :
    ∃ (u : StatedProj (StatedSU (m+2) (p^f) F) ≃* hypPSU h r ε)
      (L : hypIsotropicLines h r ε),
      Set.range (fun z : Z => u (standardProjective hF z.val)) = lineRootElements h L := by
  obtain ⟨u,L,j,hL,hj⟩ := exists_projective_unitary_center_line_with_lift hF h hm hn
  exact ⟨u,L,hL⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
