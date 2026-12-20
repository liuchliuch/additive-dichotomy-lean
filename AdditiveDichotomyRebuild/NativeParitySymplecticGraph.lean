import AdditiveDichotomyRebuild.NativeParitySymplecticAffine
import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphSector

/-! A proper affine orbit spans a proper invariant subspace of the
actual off-diagonal Pauli operator basis. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

open GateSemantics NativeBinaryGLCocycle NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open NativeParitySymplecticRefinements Representation QuadraticMap Function Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]

theorem not_irreducible_of_invariant_labels (s : System (Label d) ι)
    (u v : Γ →* MatUnit ι) (T : Set (HyperbolicSpace d))
    (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) (f : Γ → HyperbolicSpace d → HyperbolicSpace d)
    (hf : ∀ g x, x ∈ T → f g x ∈ T)
    (hact : ∀ g x, project (u g * s.representative (Multiplicative.ofAdd x) * (v g)⁻¹) =
      labelProjective s (Multiplicative.ofAdd (f g x))) :
    ¬ IsIrreducible (offDiagonal u v) := by
  let B (x : HyperbolicSpace d) : Mat ι := s.representative (Multiplicative.ofAdd x)
  let P := Submodule.span ℂ (B '' T)
  have hB (x : HyperbolicSpace d) (hx : x ∈ T) : B x ∈ P :=
    Submodule.subset_span ⟨x,hx,rfl⟩
  have hP (g : Γ) (A : Mat ι) (hA : A ∈ P) : offDiagonal u v g A ∈ P := by
    induction hA using Submodule.span_induction with
    | mem C hC =>
      obtain ⟨x,hx,rfl⟩ := hC
      obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp (hact g x)
      have he : offDiagonal u v g (B x) = (z : ℂ) • B (f g x) := by
        simpa only [B,offDiagonal_apply,Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul]
          using congrArg (fun Y : MatUnit ι => (Y : Mat ι)) hz
      rw [he]
      exact P.smul_mem _ (hB _ (hf g x hx))
    | zero => rw [map_zero]; exact P.zero_mem
    | add C D _ _ hC hD => rw [map_add]; exact P.add_mem hC hD
    | smul a C _ hC => rw [map_smul]; exact P.smul_mem _ hC
  let L : Subrepresentation (offDiagonal u v) := ⟨P,hP⟩
  intro h
  let : IsIrreducible (offDiagonal u v) := h
  rcases eq_bot_or_eq_top L with hb | ht
  · obtain ⟨x,hx⟩ := hT
    have hx' : B x ∈ L := hB x hx
    rw [hb] at hx'
    exact Units.ne_zero (s.representative (Multiplicative.ofAdd x)) hx'
  · obtain ⟨y,hy⟩ := hTc
    let c := (operatorBasis s).coord (Multiplicative.ofAdd y)
    have hcoord (x : HyperbolicSpace d) (hx : x ∈ T) : c (B x) = 0 := by
      have hxy : Multiplicative.ofAdd x ≠ Multiplicative.ofAdd y := by
        intro he
        have he' : x = y := congrArg Multiplicative.toAdd he
        exact hy (he' ▸ hx)
      dsimp only [c,B]
      rw [← operatorBasis_apply]
      simp only [Basis.coord_apply, Basis.repr_self_apply, ite_eq_right hxy]
    have hker : P ≤ LinearMap.ker c := Submodule.span_le.mpr (by
      rintro A ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr (hcoord x hx))
    have hmem : B y ∈ L := by rw [ht]; trivial
    have hh := LinearMap.mem_ker.mp (hker (show B y ∈ P from hmem))
    dsimp only [c,B] at hh
    rw [← operatorBasis_apply] at hh
    simp only [Basis.coord_apply, Basis.repr_self_apply, ite_true, one_ne_zero] at hh

theorem symplectic_graph_not_irreducible (s : System (Label d) ι) (u v : Γ →* MatUnit ι)
    (hd : 4 ≤ d) {Q : Subgroup (HyperbolicLinear d)}
    (hO : hyperbolicOrthogonal d ≤ Q)
    (hQ : ∀ (g : Q) x y, polar (hyperbolicForm d) (g.val x) (g.val y) =
      polar (hyperbolicForm d) x y)
    (q : Γ →* Q) (hq : Surjective q)
    (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d)))
    (hv : ∀ g, RealizesAction s (v g) (labelAut (q g : HyperbolicLinear d)))
    (hk : ∀ g, q g = 1 → project (u g) = project (v g)) :
    ¬ IsIrreducible (offDiagonal u v) := by
  obtain ⟨b,hb,hact⟩ := exists_affine_action_on_lines s u v q hu hv hq hk
  obtain ⟨p,hp⟩ := exists_nontransitive_affine_orbit hd hO hQ b hb
  let T : Set (HyperbolicSpace d) := Set.range fun g : Q => g.val p + b g
  obtain ⟨x,hx⟩ := not_forall.mp hp
  have hTc : Tᶜ.Nonempty := ⟨x,hx⟩
  apply not_irreducible_of_invariant_labels s u v T ⟨_,1,rfl⟩ hTc
    (fun g x => (q g).val x + b (q g)) _ hact
  rintro g _ ⟨a,rfl⟩
  refine ⟨q g * a,?_⟩
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, map_add, hb]
  abel

theorem symplectic_paired_systems_graph_not_irreducible
    (s t : System (Label d) (Bits d)) (u v : Γ →* MatUnit (Bits d))
    (hpair : s.pairing = t.pairing)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (ht : ∀ p, labelProjective t p ∈ sectorImage v)
    (e : sectorImage u ≃* sectorImage v)
    (he : ∀ g, e (sectorProjection u g) = sectorProjection v g)
    (hp : ∀ p, e (sectorPauli s u hs p) = sectorPauli t v ht p)
    (hd : 4 ≤ d) {Q : Subgroup (HyperbolicLinear d)}
    (hO : hyperbolicOrthogonal d ≤ Q)
    (hQ : ∀ (g : Q) x y, polar (hyperbolicForm d) (g.val x) (g.val y) =
      polar (hyperbolicForm d) x y)
    (q : Γ →* Q) (hq : Surjective q)
    (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d))) :
    ¬ IsIrreducible (offDiagonal u v) := by
  obtain ⟨v',⟨E⟩,hv,hker⟩ := exists_aligned_paired_sector_lift s t u v hpair hs ht e he hp q hu
  intro h
  let : IsIrreducible (offDiagonal u v) := h
  exact symplectic_graph_not_irreducible s u v' hd hO hQ q hq hu hv hker
    (NativeMultiplicitySliceRealization.irreducible_of_equiv E)

end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
