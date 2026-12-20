import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear

/-! Actual projective representatives respect label multiplication. This is
derived from the nondegenerate commutator eigenspaces rather than assumed. -/
namespace AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameProjective
open NativeExtraspecialOperatorBasis NativeSymplecticPauliNormalization
  NativeExtraspecialPauliFrameBilinear FiniteBinarySymplecticBasis Module
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (s : System P ι)

theorem prescribed_eigenvector (r : P) (A : Mat ι)
    (heigen : ∀ g, conjugateLinear (s.representative g) A = (s.pairing r g : ℂ) • A) :
    ∃ c : ℂ, A = c • (s.representative r : Mat ι) := by
  have hzero : ∀ q : P, q ≠ r → (operatorBasis s).coord q A = 0 := by
    intro q hqr
    by_contra hq
    obtain ⟨g, hg⟩ := pairing_separates s hqr
    have h := congrArg ((operatorBasis s).coord q) (heigen g)
    simp only [coordinate_conjugation, map_smul, smul_eq_mul] at h
    exact hg (Units.ext (mul_right_cancel₀ hq h))
  refine ⟨(operatorBasis s).coord r A, ?_⟩
  calc
    A = ∑ q, (operatorBasis s).coord q A • (s.representative q : Mat ι) := by
      simpa only [Basis.coord_apply, operatorBasis_apply] using ((operatorBasis s).sum_repr A).symm
    _ = _ := by
      apply Finset.sum_eq_single r
      · intro q _ hqr
        rw [hzero q hqr, zero_smul]
      · simp

theorem project_representative_one : project (s.representative 1) = 1 := by
  obtain ⟨c, hc⟩ := scalar_of_commutes_representatives s (s.representative 1 : Mat ι)
    (fun g => by
      have h := (mul_inv_eq_iff_eq_mul).mp (s.conjugation g 1)
      simpa only [map_one, MonoidHom.one_apply, one_mul, Units.val_mul] using
        congrArg (fun U : MatUnit ι => (U : Mat ι)) h)
  have hn : c ≠ 0 := by
    intro hz
    exact Units.ne_zero (s.representative 1) (by simpa only [hz, zero_smul] using hc)
  have he : s.representative 1 = scalarHom (Units.mk0 c hn) := Units.ext hc
  rw [he, project_scalar]

theorem project_representative_mul (p q : P) :
    project (s.representative (p * q)) = project (s.representative p) * project (s.representative q) := by
  have heigen (g : P) :
      conjugateLinear (s.representative g)
        ((s.representative p : Mat ι) * (s.representative q : Mat ι)) =
      (s.pairing (p * q) g : ℂ) •
        ((s.representative p : Mat ι) * (s.representative q : Mat ι)) := by
    have hc : s.representative p * scalarHom (s.pairing q g) =
        scalarHom (s.pairing q g) * s.representative p :=
      (FormConventionBridge.scalarMatrixUnit_commute _ _).symm
    have hu : s.representative g * (s.representative p * s.representative q) *
        (s.representative g)⁻¹ =
        scalarHom (s.pairing (p * q) g) * (s.representative p * s.representative q) := by
      calc
        _ = (s.representative g * s.representative p * (s.representative g)⁻¹) *
            (s.representative g * s.representative q * (s.representative g)⁻¹) := by group
        _ = (scalarHom (s.pairing p g) * scalarHom (s.pairing q g)) *
            (s.representative p * s.representative q) := by
          rw [s.conjugation, s.conjugation]
          simp only [mul_assoc]
          rw [← mul_assoc (s.representative p), hc]
          simp only [mul_assoc]
        _ = _ := by rw [map_mul, MonoidHom.mul_apply, map_mul]
    have hv := congrArg (fun U : MatUnit ι => (U : Mat ι)) hu
    simpa only [conjugateLinear_apply, Units.val_mul, scalarHom_val,
      smul_mul_assoc, one_mul] using hv
  obtain ⟨c, hc⟩ := prescribed_eigenvector s (p * q) _ heigen
  have hn : c ≠ 0 := by
    intro hz
    apply Units.ne_zero (s.representative p * s.representative q)
    simpa only [hz, zero_smul, Units.val_mul] using hc
  have he : project (s.representative p * s.representative q) =
      project (s.representative (p * q)) := by
    apply (project_eq_iff _ _).mpr
    refine ⟨Units.mk0 c hn, ?_⟩
    apply Units.ext
    simpa only [Units.val_mul, scalarHom_val, Units.val_mk0, smul_mul_assoc, one_mul] using hc
  rw [← map_mul]
  exact he.symm

def labelProjective : P →* ProjectiveMatrixGroup ι where
  toFun p := project (s.representative p)
  map_one' := project_representative_one s
  map_mul' := project_representative_mul s

@[simp] theorem labelProjective_apply (p : P) :
    labelProjective s p = project (s.representative p) := rfl

omit [Fintype P] [DecidableEq P] in
/-- Any actual subgroup containing the internally chosen binary linear basis
contains every label. There is no separate generator certificate. -/
theorem subgroup_eq_top_of_basis [Fact (∀ p : P, p * p = 1)]
    {κ : Type*} (b : Basis κ F₂ (Additive P)) (H : Subgroup P)
    (h : ∀ i, (b i).toMul ∈ H) : H = ⊤ := by
  apply top_unique
  intro p _
  have hm : Additive.ofMul p ∈ Submodule.span F₂ (Set.range b) := by
    rw [b.span_eq]; trivial
  have hall (x : Additive P) (hx : x ∈ Submodule.span F₂ (Set.range b)) : x.toMul ∈ H := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => exact H.one_mem
    | add x y _ _ hx hy => exact H.mul_mem hx hy
    | smul c x _ hx =>
        fin_cases c
        · simp
        · simpa using hx
  exact hall _ hm

end
end AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameProjective
