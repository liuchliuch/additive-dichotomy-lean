import AdditiveDichotomyRebuild.NativeCanonicalWeilTransvectionTraces
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUAxisAction

/-! A literal trace choice removes the scalar ambiguity of every
projective cubic Clifford transvection simultaneously. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower Module NativeCanonicalWeilCenter
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteFourthMomentAlmostSimple NativeCanonicalWeilTrace
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The same nonzero matrix trace selects a unique matrix representative
within an actual projective fiber. -/
theorem matrixUnit_eq_of_project_trace (U V : MatUnit ι)
    (h : project U=project V)
    (htr : (U:Mat ι).trace=(V:Mat ι).trace) (hne : (V:Mat ι).trace≠0) : U=V := by
  haveI : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · letI := hι
      exact False.elim (hne (Matrix.trace_eq_zero_of_isEmpty _))
    · exact hι
  obtain ⟨c,hc⟩ := (project_eq_iff U V).mp h
  have hv : (U:Mat ι)=(c:ℂ) • (V:Mat ι) := by
    simpa only [Units.val_mul,scalarHom_val,Matrix.smul_mul,Matrix.one_mul] using congrArg Units.val hc
  rw [hv,Matrix.trace_smul,smul_eq_mul] at htr
  have hcval : (c : ℂ) = 1 := by
    apply mul_right_cancel₀ hne
    simpa only [one_mul] using htr
  have hc₁ : c=1 := Units.ext hcval
  rwa [hc₁,map_one,one_mul] at hc

/-- A reference involution of nonzero trace normalizes the whole
transitive conjugacy orbit, including its exact equivariance under all
chosen projective representatives. -/
theorem exists_trace_normalized_root_family {H X : Type*} [Group H] [MulAction H X]
    (U : H→MatUnit ι) (q : X→ProjectiveMatrixGroup ι) (D : MatUnit ι)
    (hD : ∀ g, Commute D (U g)) (x₀ : X) (V₀ : MatUnit ι)
    (hV : project V₀=q x₀) (hV₂ : V₀^2=1) (hVD : Commute D V₀)
    (τ : ℂ) (hτ : τ≠0) (hVtr : (V₀:Mat ι).trace=τ)
    (hTrans : ∀ x, ∃ g : H, g • x₀=x)
    (hQ : ∀ g x, q (g • x)=project (U g)*q x*(project (U g))⁻¹) :
    ∃ V : X→MatUnit ι,
      (∀ x, project (V x)=q x ∧ (V x)^2=1 ∧ Commute D (V x) ∧ ((V x):Mat ι).trace=τ) ∧
      (∀ g x, V (g • x)=U g*V x*(U g)⁻¹) := by
  classical
  choose g hg using hTrans
  let V (x : X) := U (g x)*V₀*(U (g x))⁻¹
  have hVproj (x : X) : project (V x)=q x := by
    rw [show q x=q (g x • x₀) from congrArg q (hg x).symm,hQ,←hV]
    simp [V,map_mul,map_inv]
  have hVpow (x : X) : (V x)^2=1 := by
    change (MulAut.conj (U (g x)) V₀)^2=1
    rw [←map_pow,hV₂,map_one]
  have hVcomm (x : X) : Commute D (V x) :=
    ((hD (g x)).mul_right hVD).mul_right (hD (g x)).inv_right
  have hVtrace (x : X) : ((V x):Mat ι).trace=τ :=
    (Matrix.trace_units_conj (U (g x)) (V₀:Mat ι)).trans hVtr
  refine ⟨V,fun x => ⟨hVproj x,hVpow x,hVcomm x,hVtrace x⟩,?_⟩
  intro k x
  apply matrixUnit_eq_of_project_trace
  · rw [hVproj,hQ,map_mul,map_mul,map_inv,hVproj]
  · exact (hVtrace (k • x)).trans ((Matrix.trace_units_conj (U k) (V x : Mat ι)).trans (hVtrace x)).symm
  · rw [show ((U k * V x * (U k)⁻¹ : MatUnit ι):Mat ι).trace=τ from
      (Matrix.trace_units_conj (U k) (V x : Mat ι)).trans (hVtrace x)]
    exact hτ

/-- Exact product and conjugation formulas for the actual charge
restriction. -/
theorem commutingEigenspaceRestriction_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D A B : Module.End ℂ V) (ζ : ℂ) (hA : Commute D A) (hB : Commute D B) :
    commutingEigenspaceRestriction D (A*B) ζ (hA.mul_right hB)=
      commutingEigenspaceRestriction D A ζ hA * commutingEigenspaceRestriction D B ζ hB := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

/-- Twist traces are invariant under conjugation by operators that
centralize the collective cubic. -/
theorem canonical_charge_trace_conjugate {n : ℕ} (ζ : ℂ) (hζ : ζ^3=1)
    (D A U : MatUnit (Bits n)) (hD : (D:QubitMatrix n)^3=1)
    (hA : Commute D A) (hU : Commute D U) :
    let E := (Matrix.toLinAlgEquiv' (D:QubitMatrix n) : Module.End ℂ (Bits n→ℂ))
    LinearMap.trace ℂ (Module.End.eigenspace E ζ)
      (commutingEigenspaceRestriction E (Matrix.toLinAlgEquiv' (↑(U*A*U⁻¹):QubitMatrix n)) ζ
        (((hU.mul_right hA).mul_right hU.inv_right).map
          ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp (Units.coeHom _)))) =
    LinearMap.trace ℂ (Module.End.eigenspace E ζ)
      (commutingEigenspaceRestriction E (Matrix.toLinAlgEquiv' (A:QubitMatrix n)) ζ
        (hA.map ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)).toMonoidHom.comp (Units.coeHom _)))) := by
  intro E
  have hE : E^3=1 := by dsimp only [E]; rw [←map_pow,hD,map_one]
  rw [trace_commutingEigenspaceRestriction _ _ _ _ hE hζ,
    trace_commutingEigenspaceRestriction _ _ _ _ hE hζ]
  have hw (m : ℕ) : ((D:QubitMatrix n)^m*(↑(U*A*U⁻¹):QubitMatrix n)).trace =
      ((D:QubitMatrix n)^m*(A:QubitMatrix n)).trace := by
    have he : D^m*(U*A*U⁻¹)=U*(D^m*A)*U⁻¹ := by
      rw [←mul_assoc (D^m) (U*A) U⁻¹,←mul_assoc (D^m) U A,(hU.pow_left m).eq,mul_assoc U]
    change (↑(D^m*(U*A*U⁻¹)):QubitMatrix n).trace=_
    rw [he]
    exact Matrix.trace_units_conj U ((D:QubitMatrix n)^m*(A:QubitMatrix n))
  have h₀ := hw 0
  have h₁ := hw 1
  have h₂ := hw 2
  simp only [pow_zero,Matrix.one_mul] at h₀
  simp only [pow_one] at h₁
  have htrace (X : QubitMatrix n) :
      LinearMap.trace ℂ (Bits n → ℂ) (Matrix.toLinAlgEquiv' X) = X.trace :=
    Matrix.trace_toLin'_eq X
  dsimp only [E]
  simp only [←map_pow,←map_mul,htrace]
  rw [h₀,h₁,h₂]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
