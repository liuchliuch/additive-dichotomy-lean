import AdditiveDichotomyRebuild.NativeParitySubdirectGraph

/-! Descent of the original label action through the actual projective
sector image and its Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]
variable (s : System (Label d) ι) (u : Γ →* MatUnit ι)
variable (h : ∀ p, labelProjective s p ∈ sectorImage u)
variable {Q : Subgroup (HyperbolicLinear d)} (q : Γ →* Q)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d)))

include h hu in
private theorem label_fiber {g g' : Γ} (hg : sectorProjection u g = sectorProjection u g') :
    q g = q g' := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  let p := Multiplicative.ofAdd x
  have h₁ := sectorPauli_conjugation s u h q hu g p
  have h₂ := sectorPauli_conjugation s u h q hu g' p
  rw [hg] at h₁
  exact congrArg Multiplicative.toAdd ((sectorPauli_injective s u h) (h₁.symm.trans h₂))

include hu in
theorem label_projection_eq_one_iff (g : Γ) :
    q g = 1 ↔ sectorProjection u g ∈ pauliImage s u h := by
  constructor
  · intro hg
    have hcon (p : Label d) :
        sectorProjection u g * sectorPauli s u h p = sectorPauli s u h p * sectorProjection u g := by
      have he := sectorPauli_conjugation s u h q hu g p
      rw [hg] at he
      exact mul_inv_eq_iff_eq_mul.mp he
    have hm : sectorProjection u g ∈ Subgroup.centralizer (pauliImage s u h : Set (sectorImage u)) := by
      rintro _ ⟨p,rfl⟩
      exact (hcon p).symm
    rwa [pauliImage_selfCentralizing s u h] at hm
  · rintro ⟨r,hr⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    let p := Multiplicative.ofAdd x
    have he := sectorPauli_conjugation s u h q hu g p
    have hc : sectorPauli s u h r * sectorPauli s u h p =
        sectorPauli s u h p * sectorPauli s u h r := by
      rw [← map_mul, ← map_mul, mul_comm r p]
    rw [← hr,hc,mul_inv_cancel_right] at he
    exact congrArg Multiplicative.toAdd ((sectorPauli_injective s u h) he.symm)

include hu in
/-- The label action on the actual ordinary sector operators descends to
the literal quotient of their projective image by the represented Paulis. -/
theorem exists_pauli_quotient_equiv [Subgroup.Normal (pauliImage s u h)]
    (hq : Surjective q) :
    ∃ e : (sectorImage u ⧸ pauliImage s u h) ≃* Q,
      ∀ g, e (QuotientGroup.mk (sectorProjection u g)) = q g := by
  have hsur : Surjective (sectorProjection u) := (project.comp u).rangeRestrict_surjective
  obtain ⟨r,hr⟩ := hsur.hasRightInverse
  let f : sectorImage u →* Q :=
    { toFun x := q (r x)
      map_one' := by
        have he : sectorProjection u (r 1) = sectorProjection u 1 := by rw [hr,map_one]
        exact (label_fiber s u h q hu he).trans (map_one q)
      map_mul' x y := by
        have he : sectorProjection u (r (x*y)) = sectorProjection u (r x * r y) := by
          rw [hr,map_mul,hr,hr]
        exact (label_fiber s u h q hu he).trans (map_mul q _ _) }
  have hf (g : Γ) : f (sectorProjection u g) = q g :=
    label_fiber s u h q hu (hr (sectorProjection u g))
  have hker : f.ker = pauliImage s u h := by
    ext x
    obtain ⟨g,rfl⟩ := hsur x
    rw [MonoidHom.mem_ker,hf]
    exact label_projection_eq_one_iff s u h q hu g
  have hfSur : Surjective f := by
    intro x
    obtain ⟨g,rfl⟩ := hq x
    exact ⟨sectorProjection u g,hf g⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective f hfSur
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans e,?_⟩
  intro g
  exact hf g

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
