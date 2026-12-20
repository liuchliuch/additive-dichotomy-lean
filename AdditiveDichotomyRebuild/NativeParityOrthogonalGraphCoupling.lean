import AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

/-! The graph of the actual paired sector images gives the compatibility
conditions needed for the affine obstruction. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

open NativeBinaryGLCocycle NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation
open scoped commutatorElement

noncomputable section

abbrev hyperbolicOrthogonal (d : ℕ) : Subgroup (HyperbolicLinear d) :=
  (TauCeti.QuadraticMap.orthogonalGroup (splitForm d)).comap (toCoordinates d).toMonoidHom

theorem omega_normal_of_le_orthogonal {d : ℕ} (hd : 3 ≤ d)
    {Q : Subgroup (HyperbolicLinear d)} (hle : hyperbolicOmega d ≤ Q)
    (hO : Q ≤ hyperbolicOrthogonal d) :
    ((hyperbolicOmega d).subgroupOf Q).Normal := by
  have hnorm : TauCeti.QuadraticMap.orthogonalGroup (splitForm d) ≤
      Subgroup.normalizer (splitOmega d : Set (CoordinateLinear d)) := by
    rw [splitOmega_eq_commutator hd]
    exact Subgroup.normalizer_commutator_ge_left _ _
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mpr
  exact hO.trans ((Subgroup.comap_mono hnorm).trans (Subgroup.le_normalizer_comap _))

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

abbrev sectorImage (u : Γ →* MatUnit ι) := (project.comp u).range

abbrev sectorProjection (u : Γ →* MatUnit ι) := (project.comp u).rangeRestrict

abbrev sectorPauli (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (h : ∀ p, labelProjective s p ∈ sectorImage u) : Label d →* sectorImage u :=
  (labelProjective s).codRestrict _ h

section Paired

variable (s t : System (Label d) ι) (u v : Γ →* MatUnit ι)
variable (hsu : ∀ p, labelProjective s p ∈ sectorImage u)
variable (hsv : ∀ p, labelProjective t p ∈ sectorImage v)
variable (e : sectorImage u ≃* sectorImage v)
variable (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
variable (hp : ∀ p, e (sectorPauli s u hsu p) = sectorPauli t v hsv p)

include he hp in
theorem graph_preserves_label_action (g : Γ) (a : MulAut (Label d))
    (hu : RealizesAction s (u g) a) : RealizesAction t (v g) a := by
  intro p
  have h₁ : sectorProjection u g * sectorPauli s u hsu p * (sectorProjection u g)⁻¹ =
      sectorPauli s u hsu (a p) := by
    apply Subtype.ext
    change project (u g) * project (s.representative p) * (project (u g))⁻¹ =
      project (s.representative (a p))
    simpa only [map_mul, map_inv] using hu p
  have h₂ := congrArg e h₁
  simp only [map_mul, map_inv, he, hp] at h₂
  have hv := congrArg Subtype.val h₂
  change project (v g) * project (t.representative p) * (project (v g))⁻¹ =
    project (t.representative (a p)) at hv
  simpa only [map_mul, map_inv] using hv

include he hp in
theorem graph_kernel_lifts_same_label (g : Γ)
    (hu : RealizesAction s (u g) 1) :
    ∃ p : Label d, project (u g) = labelProjective s p ∧
      project (v g) = labelProjective t p := by
  obtain ⟨p,h⟩ := projective_centralizer_representative s (u g) (fun r => by
    have h := hu r
    change project (u g * s.representative r * (u g)⁻¹) = project (s.representative r) at h
    rw [map_mul, map_mul, map_inv] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm)
  have hx : sectorProjection u g = sectorPauli s u hsu p := Subtype.ext h
  have hy : sectorProjection v g = sectorPauli t v hsv p := by rw [← he, hx, hp]
  exact ⟨p, h, congrArg Subtype.val hy⟩

end Paired

/-- An actual graph isomorphism between the aligned sector images
makes their off-diagonal representation reducible. -/
theorem graph_coupling_not_irreducible (s : System (Label d) ι) (u v : Γ →* MatUnit ι)
    (hsu : ∀ p, labelProjective s p ∈ sectorImage u)
    (hsv : ∀ p, labelProjective s p ∈ sectorImage v)
    (e : sectorImage u ≃* sectorImage v)
    (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
    (hp : ∀ p, e (sectorPauli s u hsu p) = sectorPauli s v hsv p)
    (hd : 4 ≤ d) {Q : Subgroup (HyperbolicLinear d)} (hle : hyperbolicOmega d ≤ Q)
    (hO : Q ≤ hyperbolicOrthogonal d) (q : Γ →* Q) (hq : Function.Surjective q)
    (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d))) :
    ¬ IsIrreducible (offDiagonal u v) := by
  have := omega_normal_of_le_orthogonal (by omega) hle hO
  apply orthogonal_graph_not_irreducible s u v q hu
    (fun g => graph_preserves_label_action s s u v hsu hsv e he hp g _ (hu g)) hd hle hq
  intro g hg
  have h := hu g
  rw [hg] at h
  obtain ⟨p,hp₁,hp₂⟩ := graph_kernel_lifts_same_label s s u v hsu hsv e he hp g h
  exact hp₁.trans hp₂.symm

end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
