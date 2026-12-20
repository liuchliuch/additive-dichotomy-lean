import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphCoupling
import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphAlignment
import AdditiveDichotomyRebuild.NativeMultiplicitySliceRealization

/-! The actual two systems become aligned by a derived unitary. The
orthogonal graph obstruction then applies to the original sector action. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

open GateSemantics NativeBinaryGLCocycle NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeExtraspecialPauliFrame
open NativePauliNormalizerTrace Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Group Γ]

private def alignConjugate (W : MatUnit ι) (v : Γ →* MatUnit ι) : Γ →* MatUnit ι :=
  (MulAut.conj W⁻¹).toMonoidHom.comp v

@[simp] private theorem alignConjugate_apply (W : MatUnit ι) (v : Γ →* MatUnit ι) (g : Γ) :
    alignConjugate W v g = W⁻¹ * v g * W := by
  change W⁻¹ * v g * (W⁻¹)⁻¹ = _
  rw [inv_inv]

private def rightMulEquiv (W : MatUnit ι) : Mat ι ≃ₗ[ℂ] Mat ι where
  toFun A := A * (W : Mat ι)
  invFun A := A * (↑W⁻¹ : Mat ι)
  left_inv A := by simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  right_inv A := by simp only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  map_add' A B := Matrix.add_mul A B _
  map_smul' c A := by simp

private def alignOffDiagonalEquiv (W : MatUnit ι) (u v : Γ →* MatUnit ι) :
    (offDiagonal u v).Equiv (offDiagonal u (alignConjugate W v)) :=
  Representation.Equiv.mk (rightMulEquiv W) fun g => by
    apply LinearMap.ext
    intro A
    change ((u g : Mat ι) * A * (↑(v g)⁻¹ : Mat ι)) * (W : Mat ι) =
      (u g : Mat ι) * (A * (W : Mat ι)) * (↑(alignConjugate W v g)⁻¹ : Mat ι)
    rw [alignConjugate_apply, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp only [Units.val_mul,mul_assoc]
    have hW : (W : Mat ι) * (↑W⁻¹ : Mat ι) = 1 :=
      congrArg (fun X : MatUnit ι => (X : Mat ι)) (mul_inv_cancel W)
    rw [← mul_assoc (W : Mat ι), hW, one_mul]

variable {d : ℕ}

/-- A pairing-preserving graph supplies aligned sector realizations and
identifies the two Pauli lifts on the kernel of the label action. -/
theorem exists_aligned_paired_sector_lift
    (s t : System (Label d) (Bits d)) (u v : Γ →* MatUnit (Bits d))
    (hpair : s.pairing = t.pairing)
    (hsu : ∀ p, labelProjective s p ∈ sectorImage u)
    (hsv : ∀ p, labelProjective t p ∈ sectorImage v)
    (e : sectorImage u ≃* sectorImage v)
    (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
    (hp : ∀ p, e (sectorPauli s u hsu p) = sectorPauli t v hsv p)
    {Q : Subgroup (HyperbolicLinear d)} (q : Γ →* Q)
    (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d))) :
    ∃ v' : Γ →* MatUnit (Bits d),
      Nonempty ((offDiagonal u v).Equiv (offDiagonal u v')) ∧
      (∀ g, RealizesAction s (v' g) (labelAut (q g : HyperbolicLinear d))) ∧
      (∀ g, q g = 1 → project (u g) = project (v' g)) := by
  have h2 (p : Label d) : p*p=1 :=
    congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)
  obtain ⟨W,hW⟩ := exists_projective_alignment s t h2 hpair
  let w := Unitary.toUnits W
  let v' := alignConjugate w v
  have ht g := graph_preserves_label_action s t u v hsu hsv e he hp g _ (hu g)
  have hv (g : Γ) : RealizesAction s (v' g) (labelAut (q g : HyperbolicLinear d)) := by
    intro p
    let a := labelAut (q g : HyperbolicLinear d)
    calc
      _ = (project w)⁻¹ * project (v g * t.representative p * (v g)⁻¹) * project w := by
        simp only [v', alignConjugate_apply, map_mul, map_inv, _root_.mul_inv_rev, inv_inv,
          hW p, projectiveConjugation_apply, w]
        group
      _ = _ := by
        rw [ht g p, hW (a p), projectiveConjugation_apply]
        change (project w)⁻¹ * (project w * project (s.representative (a p)) *
          (project w)⁻¹) * project w = project (s.representative (a p))
        group
  have hker (g : Γ) (hg : q g = 1) : project (u g) = project (v' g) := by
    have h := hu g
    rw [hg] at h
    obtain ⟨p,hp₁,hp₂⟩ := graph_kernel_lifts_same_label s t u v hsu hsv e he hp g h
    simp only [labelProjective_apply] at hp₁ hp₂
    rw [hp₁]
    simp only [v',alignConjugate_apply,map_mul,map_inv,hp₂,hW p,projectiveConjugation_apply,w]
    group
  exact ⟨v',⟨alignOffDiagonalEquiv w u v⟩,hv,hker⟩

/-- A graph that matches the actual characteristic Pauli systems and their
commutator pairing forces reducibility in the split orthogonal case. -/
theorem orthogonal_paired_systems_graph_not_irreducible
    (s t : System (Label d) (Bits d)) (u v : Γ →* MatUnit (Bits d))
    (hpair : s.pairing = t.pairing)
    (hsu : ∀ p, labelProjective s p ∈ sectorImage u)
    (hsv : ∀ p, labelProjective t p ∈ sectorImage v)
    (e : sectorImage u ≃* sectorImage v)
    (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
    (hp : ∀ p, e (sectorPauli s u hsu p) = sectorPauli t v hsv p)
    (hd : 4 ≤ d) {Q : Subgroup (HyperbolicLinear d)}
    (hle : hyperbolicOmega d ≤ Q) (hO : Q ≤ hyperbolicOrthogonal d)
    (q : Γ →* Q) (hq : Function.Surjective q)
    (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d))) :
    ¬ IsIrreducible (offDiagonal u v) := by
  obtain ⟨v',⟨E⟩,hv,hker⟩ := exists_aligned_paired_sector_lift s t u v hpair hsu hsv e he hp q hu
  have := omega_normal_of_le_orthogonal (by omega) hle hO
  have hn := orthogonal_graph_not_irreducible s u v' q hu hv hd hle hq hker
  intro h
  let : IsIrreducible (offDiagonal u v) := h
  exact hn (NativeMultiplicitySliceRealization.irreducible_of_equiv E)

end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
