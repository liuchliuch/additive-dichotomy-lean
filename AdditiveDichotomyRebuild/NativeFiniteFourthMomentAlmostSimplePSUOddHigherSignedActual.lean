import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed
import AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift
import AdditiveDichotomyRebuild.NativeExtraspecialOperatorBasis
import AdditiveDichotomyRebuild.NativePauliMomentOrbits

/-! Signed projection of the actual differences of order-three root matrices. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeCoprimeCentralRootLift NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives
open Module Representation Matrix
open scoped Classical Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {G ι I : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ) (B : MatUnit ι)

private def rootDifference (t : G) : Mat ι :=
  (ρ t).val-(ρ t⁻¹).val

private theorem rootDifference_inverse (t : G) :
    rootDifference ρ t⁻¹ = -(rootDifference ρ t) := by
  simp [rootDifference,neg_sub]

private theorem rootDifference_antifixed
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose=(B : Mat ι)) (t : G) :
    rootDifference ρ t ∈ formAntiFixed B := by
  apply (mem_formAntiFixed _ _).mpr
  let u := matrixUnitHom ρ
  change formAdjoint B ((u t : Mat ι)-(u t⁻¹ : Mat ι)) =
    -((u t : Mat ι)-(u t⁻¹ : Mat ι))
  rw [map_sub,formAdjoint_representation u B hB,formAdjoint_representation u B hB,
    inv_inv,neg_sub]

private theorem rootDifference_ne_zero (hρ : Function.Injective ρ)
    {t : G} (ht : t ^ 3=1) (ht₀ : t≠1) :
    rootDifference ρ t≠0 := by
  intro h
  have he : t=t⁻¹ := hρ (Subtype.ext (sub_eq_zero.mp h))
  have h₂ : t^2=1 := by
    calc
      t^2 = t*t := pow_two t
      _ = t*t⁻¹ := congrArg (fun x : G => t*x) he
      _ = 1 := mul_inv_cancel t
  apply ht₀
  rwa [show (3:ℕ)=2+1 by decide,pow_add,h₂,pow_one,one_mul] at ht

private theorem rootDifference_conjugation (g t : G) :
    conjugationRepresentation (matrixUnitHom ρ) g (rootDifference ρ t) =
      rootDifference ρ (g*t*g⁻¹) := by
  let u := matrixUnitHom ρ
  have hu (x : G) : conjugationRepresentation u g (u x : Mat ι) = (u (g*x*g⁻¹) : Mat ι) := by
    change (u g : Mat ι)*(u x : Mat ι)*(↑(u g)⁻¹ : Mat ι)=_
    rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul]
  change conjugationRepresentation u g ((u t : Mat ι)-(u t⁻¹ : Mat ι)) = _
  rw [map_sub,hu,hu]
  change (u (g*t*g⁻¹) : Mat ι)-(u (g*t⁻¹*g⁻¹) : Mat ι) = _
  rw [show g*t⁻¹*g⁻¹=(g*t*g⁻¹)⁻¹ by group]
  rfl

variable [Fintype I] [DecidableEq I] [Nonempty I]

/-- If conjugation permutes actual order-three root pairs, their matrix
differences yield a signed projection in the negative form-adjoint constituent. -/
theorem actual_root_difference_signed_projection_with_trace [Nonempty ι]
    (hρ : Function.Injective ρ) (hd : 3 ≤ Fintype.card ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose=(B : Mat ι))
    {s : ℂ} (hs : s=1 ∨ s = -1) (hsB : (B : Mat ι).transpose=s • (B : Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (η : G →* Equiv.Perm I) (t : I → G)
    (ht : ∀ x, (t x)^3=1 ∧ t x≠1)
    (hconj : ∀ g x, g*t x*g⁻¹=t (η g x) ∨ g*t x*g⁻¹=(t (η g x))⁻¹) :
    let c (g : G) (x : I) := if g*t x*g⁻¹=t (η g x) then (1:ℂ) else -1
    ∃ P : Matrix I I ℂ, P*P=P ∧
      P.trace=(Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)-s)/2 ∧
      (∀ g x y, P (η g x) (η g y)=(c g x*c g y)*P x y) ∧
      ∀ g, LinearMap.trace ℂ (formAntiFixed B)
        ((formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation g)=
        ∑ x, c g (η g⁻¹ x)*P (η g⁻¹ x) x := by
  classical
  let W := formAntiFixedSubrep (matrixUnitHom ρ) B hB
  let σ := W.toRepresentation
  letI : IsIrreducible σ := formAntiFixed_irreducible_of_moment_three ρ hd B hs hsB hB hM
  let L (x : I) : W.toSubmodule := ⟨rootDifference ρ (t x),rootDifference_antifixed ρ B hB _⟩
  letI : MulAction G I :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x=x; rw [map_one]; rfl
      mul_smul := fun g k x => by change η (g*k) x=η g (η k x); rw [map_mul]; rfl }
  let c (g : G) (x : I) := if g*t x*g⁻¹=t (η g x) then (1:ℂ) else -1
  have hL₀ (x : I) : L x≠0 := fun he =>
    rootDifference_ne_zero ρ hρ (ht x).1 (ht x).2 (congrArg Subtype.val he)
  have hL (g : G) (x : I) : σ g (L x)=c g x • L (g • x) := by
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (rootDifference ρ (t x)) =
      c g x • rootDifference ρ (t (η g x))
    rw [rootDifference_conjugation]
    by_cases he : g*t x*g⁻¹=t (η g x)
    · simp [c,he]
    · have hd := (hconj g x).resolve_left he
      rw [hd,rootDifference_inverse]
      simp [c,he]
  have hc₁ (x : I) : c 1 x=1 := by simp [c]
  have hc₂ (g : G) (x : I) : c g x*c g x=1 := by unfold c; split <;> norm_num
  have hc (g k : G) (x : I) : c (g*k) x=c g (k • x)*c k x := by
    apply smul_left_injective ℂ (hL₀ ((g*k) • x))
    change c (g*k) x • L ((g*k) • x) =
      (c g (k • x)*c k x) • L ((g*k) • x)
    rw [← hL (g*k) x,map_mul,Module.End.mul_apply,hL k x,map_smul,
      hL g (k • x),smul_smul,mul_comm (c k x) (c g (k • x)),mul_smul g k x]
  let U : Subrepresentation σ := ⟨Submodule.span ℂ (Set.range L),by
    intro g x hx
    refine Submodule.span_induction (p := fun w _ => σ g w ∈ Submodule.span ℂ (Set.range L)) ?_
      (by simp) (fun _ _ _ _ hp hq => by simpa only [map_add] using add_mem hp hq)
      (fun a _ _ hp => by simpa only [map_smul] using Submodule.smul_mem _ a hp) hx
    rintro _ ⟨y,rfl⟩
    rw [hL]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)⟩
  have hU : U≠⊥ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty I)
    intro he
    have hm : L x∈U := Submodule.subset_span ⟨x,rfl⟩
    rw [he] at hm
    change L x ∈ (⊥ : Submodule ℂ W.toSubmodule) at hm
    exact hL₀ x ((Submodule.mem_bot ℂ).mp hm)
  have hspan : Submodule.span ℂ (Set.range L)=⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hU)
  have hc₀ (g : G) (x : I) : c g x≠0 := fun hh => by simpa [hh] using hc₂ g x
  obtain ⟨P,hPP,htr,hP,htrace⟩ :=
    weighted_point_orbit_projection_with_trace σ L c hc₁ hc hc₀ hL hspan
  have hs₂ : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨P,hPP,htr.trans (finrank_formAntiFixed B hs₂ hsB),?_,htrace⟩
  intro g x y
  change P (g • x) (g • y)=(c g x*c g y)*P x y
  simpa only [inv_eq_of_mul_eq_one_left (hc₂ g y)] using hP g x y


theorem actual_root_difference_signed_projection [Nonempty ι]
    (hρ : Function.Injective ρ) (hd : 3 ≤ Fintype.card ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose=(B : Mat ι))
    {s : ℂ} (hs : s=1 ∨ s = -1) (hsB : (B : Mat ι).transpose=s • (B : Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (η : G →* Equiv.Perm I) (t : I → G)
    (ht : ∀ x, (t x)^3=1 ∧ t x≠1)
    (hconj : ∀ g x, g*t x*g⁻¹=t (η g x) ∨ g*t x*g⁻¹=(t (η g x))⁻¹) :
    let c (g : G) (x : I) := if g*t x*g⁻¹=t (η g x) then (1:ℂ) else -1
    ∃ P : Matrix I I ℂ, P*P=P ∧
      P.trace=(Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)-s)/2 ∧
      (∀ g x y, P (η g x) (η g y)=(c g x*c g y)*P x y) := by
  obtain ⟨P,hPP,htr,hP,_⟩ :=
    actual_root_difference_signed_projection_with_trace ρ B hρ hd hB hs hsB hM η t ht hconj
  exact ⟨P,hPP,htr,hP⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
