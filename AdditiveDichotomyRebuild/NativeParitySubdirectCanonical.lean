import AdditiveDichotomyRebuild.NativeParitySubdirectQuotient
import AdditiveDichotomyRebuild.NativePauliNormalizerTraceAction
import AdditiveDichotomyRebuild.NativeParityPrimeCoreRecognition
import AdditiveDichotomyRebuild.NativeParitySymplecticPairing

/-! Canonical linear action and Pauli quotient of an original sector
representation on the binary labels of its represented operator basis. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeExtraspecialPauliFrameBilinear
open NativeParitySymplecticRefinements QuadraticMap Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

private def linearizeLabel : MulAut (Label d) →* HyperbolicLinear d where
  toFun := labelLinear
  map_one' := LinearEquiv.ext (fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext (fun _ => rfl)

variable (s : System (Label d) ι) (u : Γ →* MatUnit ι)
variable (hn : ∀ g, project (u g) ∈
  Subgroup.normalizer ((labelProjective s).range : Set (ProjectiveMatrixGroup ι)))

/-- Linear action of the original operators obtained by conjugating their
represented projective Pauli basis. -/
def canonicalLabelAction : Γ →* HyperbolicLinear d :=
  let P := (labelProjective s).range
  let N := Subgroup.normalizer (P : Set (ProjectiveMatrixGroup ι))
  let e := MonoidHom.ofInjective (f := labelProjective s) (projective_representatives_injective s)
  let a := (project.comp u).codRestrict N hn
  linearizeLabel.comp ((MulAut.congr e.symm).toMonoidHom.comp (P.normalizerMonoidHom.comp a))

abbrev canonicalLabelQuotient := (canonicalLabelAction s u hn).range

def canonicalLabelProjection : Γ →* canonicalLabelQuotient s u hn :=
  (canonicalLabelAction s u hn).rangeRestrict

theorem canonicalLabelProjection_surjective :
    Surjective (canonicalLabelProjection s u hn) :=
  (canonicalLabelAction s u hn).rangeRestrict_surjective

theorem canonicalLabelProjection_realizes (g : Γ) :
    RealizesAction s (u g) (labelAut (canonicalLabelProjection s u hn g : HyperbolicLinear d)) := by
  have he : labelAut (canonicalLabelProjection s u hn g : HyperbolicLinear d) =
      labelActionOfNormalizer s (u g) (hn g) := by
    apply MulEquiv.ext
    intro p
    rfl
  rw [he]
  exact labelActionOfNormalizer_realizes s (u g) (hn g)

include hn in
theorem canonicalLabelAction_symplectic
    (hcoord : ∀ x y : HyperbolicSpace d,
      (s.pairing (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) : ℂ) =
        sign (polar (hyperbolicForm d) x y)) :
    canonicalLabelQuotient s u hn ≤ hyperbolicSymplectic d := by
  rintro _ ⟨g,rfl⟩ x y
  apply sign_injective
  rw [← hcoord, ← hcoord]
  exact congrArg Units.val
    (NativeParityPrimeCore.pairing_preserved_of_realizesAction s (u g) _
      (canonicalLabelProjection_realizes s u hn g) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

variable (h : ∀ p, labelProjective s p ∈ sectorImage u)

include hn in
theorem canonicalLabelAction_eq_one_iff (g : Γ) :
    canonicalLabelAction s u hn g = 1 ↔ sectorProjection u g ∈ pauliImage s u h := by
  rw [← label_projection_eq_one_iff s u h _ (canonicalLabelProjection_realizes s u hn)]
  exact ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩

include hn in
theorem canonicalPauliNormal : (pauliImage s u h).Normal :=
  pauliImage_normal s u h _ (canonicalLabelProjection_realizes s u hn)

include hn in
/-- Comparison between the actual sector's Pauli quotient and the
concrete group acting on its binary labels. -/
theorem canonicalPauliQuotient :
    letI := canonicalPauliNormal s u hn h
    ∃ e : (sectorImage u ⧸ pauliImage s u h) ≃* canonicalLabelQuotient s u hn,
      ∀ g, e (QuotientGroup.mk (sectorProjection u g)) = canonicalLabelProjection s u hn g := by
  let _ := canonicalPauliNormal s u hn h
  exact exists_pauli_quotient_equiv s u h _ (canonicalLabelProjection_realizes s u hn)
    (canonicalLabelProjection_surjective s u hn)

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
