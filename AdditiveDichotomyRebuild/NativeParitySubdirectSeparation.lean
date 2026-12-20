import AdditiveDichotomyRebuild.NativeParitySubdirectGraph
import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphSector
import AdditiveDichotomyRebuild.NativeParityOrthogonalGraphMixed

/-! The orthogonal and mixed separations for the actual joint projective
image, with the structural sector quotient hypotheses of the paper. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativePauliNormalizerTrace
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Representation QuadraticMap Function

noncomputable section

/-- The actual underlying nonabelian simple normal core and solvable outer
quotient of a sector label action. -/
def HasSimpleCore (G : Type*) [Group G] : Prop :=
  ∃ (S : Subgroup G) (_ : S.Normal),
    IsSimpleGroup S ∧ (¬ IsMulCommutative S) ∧ Group.IsSolvable (G ⧸ S)

variable {k : ℕ} {Γ : Type*} [Group Γ]

abbrev jointProjectiveImage {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ) :=
  jointImage (project.comp u) (project.comp v)

section PairedData

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

variable (s : System (Label (k+1)) ι) (t : System (Label (k+1)) κ)
    (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
variable (hs : ∀ p, labelProjective s p ∈ sectorImage u)
variable (ht : ∀ p, labelProjective t p ∈ sectorImage v)
variable [Subgroup.Normal (pauliImage s u hs)] [Subgroup.Normal (pauliImage t v ht)]
variable {Q R : Subgroup (HyperbolicLinear (k+1))} (q : Γ →* Q) (r : Γ →* R)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear (k+1))))
variable (hv : ∀ g, RealizesAction t (v g) (labelAut (r g : HyperbolicLinear (k+1))))

include hu hv in
/-- The sole remaining graph branch identifies the actual Pauli label
modules and gives conjugate quotient representations. -/
theorem independent_or_equivariant_graph
    (hq : Surjective q) (hr : Surjective r)
    (hiq : IsIrreducible (labelRepresentation Q)) (hir : IsIrreducible (labelRepresentation R))
    (hc₁ : HasSimpleCore (sectorImage u ⧸ (pauliImage s u hs))) (hc₂ : HasSimpleCore (sectorImage v ⧸ (pauliImage t v ht))) :
    (Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v) ∨
      ∃ (e : sectorImage u ≃* sectorImage v) (a : Label (k+1) ≃* Label (k+1)) (f : Q ≃* R),
        (∀ g, e (sectorProjection u g) = sectorProjection v g) ∧
        (∀ p, e (sectorPauli s u hs p) = sectorPauli t v ht (a p)) ∧
        (∀ (g : Q) x, labelLinear a (g.val x) = (f g).val (labelLinear a x)) := by
  obtain ⟨S,hSn,hSs,hSc,hSo⟩ := hc₁
  obtain ⟨T,hTn,hTs,hTc,hTo⟩ := hc₂
  let : S.Normal := hSn
  let : T.Normal := hTn
  let : IsSimpleGroup S := hSs
  let : IsSimpleGroup T := hTs
  let : Group.IsSolvable ((sectorImage u ⧸ (pauliImage s u hs)) ⧸ S) := hSo
  let : Group.IsSolvable ((sectorImage v ⧸ (pauliImage t v ht)) ⧸ T) := hTo
  have h₁ := normalContains_pauliImage_of_irreducible s u hs q hu hq hiq
  have h₂ := normalContains_pauliImage_of_irreducible t v ht r hv hr hir
  have hn₁ := pauliImage_ne_bot s u hs (Nat.succ_pos k)
  have hn₂ := pauliImage_ne_bot t v ht (Nat.succ_pos k)
  rcases independent_or_graph_of_simple_cores (jointProjectiveImage u v)
    (jointImage_fst_surjective _ _) (jointImage_snd_surjective _ _)
    (pauliImage s u hs) (pauliImage t v ht) hn₁ hn₂ h₁ h₂ S T hSc hTc with h | ⟨e,he⟩
  · exact Or.inl h
  · have hE : ∀ g, e (sectorProjection u g) = sectorProjection v g :=
      jointImage_graph_equiv_apply he
    obtain ⟨a,ha⟩ := exists_graph_label_equiv s u hs t v ht (Nat.succ_pos k) h₁ h₂ e
    have hconj := graph_equivariant_on_labels s t u v hs ht q r hu hv e hE a ha
    obtain ⟨f,_,hf⟩ := exists_quotient_equiv_of_label_conjugacy q r (labelLinear a) hq hr hconj
    exact Or.inr ⟨e,a,f,hE,ha,hf⟩

end PairedData

section SectorData

variable (s t : System (Label (k+1)) (Bits (k+1))) (u v : Γ →* MatUnit (Bits (k+1)))
variable (hs : ∀ p, labelProjective s p ∈ sectorImage u)
variable (ht : ∀ p, labelProjective t p ∈ sectorImage v)
variable [Subgroup.Normal (pauliImage s u hs)] [Subgroup.Normal (pauliImage t v ht)]
variable {Q R : Subgroup (HyperbolicLinear (k+1))} (q : Γ →* Q) (r : Γ →* R)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear (k+1))))
variable (hv : ∀ g, RealizesAction t (v g) (labelAut (r g : HyperbolicLinear (k+1))))


include hu hv in
/-- Opposite-sign standard quadratic models disallow a graph branch by
the actual nonzero orbit profile. -/
theorem mixed_independent_paulis
    (hk : 2 ≤ k) (hq : Surjective q) (hr : Surjective r)
    (hiq : IsIrreducible (labelRepresentation Q)) (hir : IsIrreducible (labelRepresentation R))
    (hc₁ : HasSimpleCore (sectorImage u ⧸ (pauliImage s u hs))) (hc₂ : HasSimpleCore (sectorImage v ⧸ (pauliImage t v ht)))
    {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))} (hA : IsStdSpace true A (k+1)) (hB : IsStdSpace false B (k+1))
    (hΩQ : elementaryGroup A ≤ Q) (hΩR : elementaryGroup B ≤ R)
    (hOQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hOR : R ≤ TauCeti.QuadraticMap.orthogonalGroup B) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  rcases independent_or_equivariant_graph s t u v hs ht q r hu hv hq hr hiq hir hc₁ hc₂ with
    h | ⟨_,a,f,_,_,hf⟩
  · exact h
  · exact (NativeParityOrthogonalGraphMixed.no_mixed_equivariant_equiv hk hA hB
      hΩQ hΩR hOQ hOR f (labelLinear a) hf).elim

private theorem pairing_reindex_of_quad {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))}
    (hA : ∀ p r : Label (k+1), binaryValue s p r = polar A p.toAdd r.toAdd)
    (hB : ∀ p r : Label (k+1), binaryValue t p r = polar B p.toAdd r.toAdd)
    (a : Label (k+1) ≃* Label (k+1)) (ha : ∀ x, B (labelLinear a x) = A x) :
    s.pairing = (reindexPauliSystem t a).pairing := by
  let : Fact (∀ p : Label (k+1), p*p=1) := ⟨fun p =>
    congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  apply MonoidHom.ext
  intro p
  apply MonoidHom.ext
  intro r
  apply Units.ext
  change (s.pairing p r : ℂ) = (t.pairing (a p) (a r) : ℂ)
  rw [← sign_binaryValue s p r, ← sign_binaryValue t (a p) (a r), hA, hB]
  exact congrArg sign
    (NativeParityOrthogonalGraphMixed.map_polar_of_map_quadratic
      (labelLinear a) ha p.toAdd r.toAdd).symm

include hu hv in
/-- The equal-sign graph identifies the polarized commutator pairing.
After relabelling the second actual Pauli system, the affine obstruction
contradicts irreducibility of the original off-diagonal action. -/
theorem orthogonal_independent_paulis
    (hk : 3 ≤ k) (hq : Surjective q) (hr : Surjective r)
    (hiq : IsIrreducible (labelRepresentation Q)) (hir : IsIrreducible (labelRepresentation R))
    (hc₁ : HasSimpleCore (sectorImage u ⧸ (pauliImage s u hs))) (hc₂ : HasSimpleCore (sectorImage v ⧸ (pauliImage t v ht)))
    {A B : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))} (hA : IsStdSpace true A (k+1)) (hB : IsStdSpace true B (k+1))
    (hΩQ : elementaryGroup A ≤ Q) (hΩR : elementaryGroup B ≤ R)
    (hOQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hOR : R ≤ TauCeti.QuadraticMap.orthogonalGroup B)
    (hpolar₁ : ∀ p r : Label (k+1), binaryValue s p r = polar A p.toAdd r.toAdd)
    (hpolar₂ : ∀ p r : Label (k+1), binaryValue t p r = polar B p.toAdd r.toAdd)
    (hΩ : hyperbolicOmega (k+1) ≤ Q) (hO : Q ≤ hyperbolicOrthogonal (k+1))
    (hirr : IsIrreducible (offDiagonal u v)) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  rcases independent_or_equivariant_graph s t u v hs ht q r hu hv hq hr hiq hir hc₁ hc₂ with
    h | ⟨e,a,f,he,ha,hf⟩
  · exact h
  · have hquad := NativeParityOrthogonalGraphMixed.map_quadratic_of_equivariant_equiv
      (by omega : 2 ≤ k) hA hB hΩQ hΩR hOQ hOR f (labelLinear a) hf
    let t' := reindexPauliSystem t a
    have ht' : ∀ p, labelProjective t' p ∈ sectorImage v := fun p => ht (a p)
    have hp : ∀ p, e (sectorPauli s u hs p) = sectorPauli t' v ht' p := fun p => ha p
    exact (orthogonal_paired_systems_graph_not_irreducible s t' u v
      (pairing_reindex_of_quad s t hpolar₁ hpolar₂ a hquad) hs ht' e he hp
        (by omega) hΩ hO q hq hu hirr).elim

end SectorData
end
end AdditiveDichotomyRebuild.NativeParitySubdirect
