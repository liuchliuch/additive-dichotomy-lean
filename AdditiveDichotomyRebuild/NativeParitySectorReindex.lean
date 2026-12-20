import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativeParitySubdirectSeparation
import AdditiveDichotomyRebuild.NativeParitySymplecticCoordinates
import AdditiveDichotomyRebuild.NativeParitySectorWireAction

/-! Reindex actual Pauli systems, sector groups, and their represented
Pauli subgroups without modifying the action or the commutator pairing. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativePauliNormalizerTrace
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySymplecticRefinements QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def matrixIndexEquiv (a : ι ≃ κ) : MatUnit ι ≃* MatUnit κ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℂ ℂ a).toRingEquiv.toMulEquiv

@[simp] theorem matrixIndexEquiv_val (a : ι ≃ κ) (U : MatUnit ι) :
    (matrixIndexEquiv a U).val = Matrix.reindex a a U.val := rfl

@[simp] theorem matrixIndexEquiv_scalar (a : ι ≃ κ) (c : ℂˣ) :
    matrixIndexEquiv a (scalarHom c) = scalarHom c := by
  apply Units.ext
  change Matrix.reindexAlgEquiv ℂ ℂ a ((c : ℂ) • (1 : Mat ι)) = (c : ℂ) • (1 : Mat κ)
  rw [map_smul,map_one]

def projectiveIndexEquiv (a : ι ≃ κ) : ProjectiveMatrixGroup ι ≃* ProjectiveMatrixGroup κ :=
  QuotientGroup.congr _ _ (matrixIndexEquiv a) (by
    ext x
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      change matrixIndexEquiv a (scalarHom c) ∈ scalarSubgroup (ι := κ)
      rw [matrixIndexEquiv_scalar]
      exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨scalarHom c,⟨c,rfl⟩,matrixIndexEquiv_scalar a c⟩)

@[simp] theorem projectiveIndexEquiv_project (a : ι ≃ κ) (U : MatUnit ι) :
    projectiveIndexEquiv a (project U) = project (matrixIndexEquiv a U) := rfl

private theorem reindex_matrix_unitary (a : ι ≃ κ) {U : Mat ι}
    (h : FiniteFormExtension.IsUnitaryMatrix U) :
    FiniteFormExtension.IsUnitaryMatrix (Matrix.reindex a a U) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ a
  have ha : f U.conjTranspose = (f U).conjTranspose := by
    change Matrix.reindex a a U.conjTranspose = (Matrix.reindex a a U).conjTranspose
    rw [Matrix.conjTranspose_reindex]
  refine ⟨?_,?_⟩
  · have he := congrArg f h.1
    rw [map_mul,map_one,ha] at he
    exact he
  · have he := congrArg f h.2
    rw [map_mul,map_one,ha] at he
    exact he

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]

def reindexSectorSystem (s : System P ι) (a : ι ≃ κ) : System P κ where
  representative p := matrixIndexEquiv a (s.representative p)
  unitary p := reindex_matrix_unitary a (s.unitary p)
  pairing := s.pairing
  pairing_injective := s.pairing_injective
  conjugation g p := by
    have he := congrArg (matrixIndexEquiv a) (s.conjugation g p)
    simpa only [map_mul,map_inv,matrixIndexEquiv_scalar] using he
  cardinality := s.cardinality.trans (congrArg (fun x : ℕ => x^2) (Fintype.card_congr a))

variable [Nonempty ι] [Nonempty κ]

@[simp] theorem reindexSectorSystem_labelProjective (s : System P ι) (a : ι ≃ κ) (p : P) :
    labelProjective (reindexSectorSystem s a) p = projectiveIndexEquiv a (labelProjective s p) := rfl

variable {Γ : Type*} [Group Γ]

def reindexSectorAction (u : Γ →* MatUnit ι) (a : ι ≃ κ) : Γ →* MatUnit κ :=
  (matrixIndexEquiv a).toMonoidHom.comp u

def sectorImageIndexEquiv (u : Γ →* MatUnit ι) (a : ι ≃ κ) :
    sectorImage u ≃* sectorImage (reindexSectorAction u a) :=
  ((projectiveIndexEquiv a).subgroupMap (sectorImage u)).trans (MulEquiv.subgroupCongr (by
    ext x
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨project (u g),⟨g,rfl⟩,rfl⟩))

omit [Nonempty ι] [Nonempty κ] in
@[simp] theorem sectorImageIndexEquiv_projection (u : Γ →* MatUnit ι) (a : ι ≃ κ) (g : Γ) :
    sectorImageIndexEquiv u a (sectorProjection u g) =
      sectorProjection (reindexSectorAction u a) g := rfl

theorem reindexSectorPauli_mem (s : System P ι) (u : Γ →* MatUnit ι) (a : ι ≃ κ)
    (h : ∀ p, labelProjective s p ∈ sectorImage u) (p : P) :
    labelProjective (reindexSectorSystem s a) p ∈ sectorImage (reindexSectorAction u a) :=
  (sectorImageIndexEquiv u a ⟨labelProjective s p,h p⟩).property

omit [Nonempty ι] [Nonempty κ] in
theorem reindexSectorSystem_realizes (s : System P ι) (a : ι ≃ κ)
    (U : MatUnit ι) (σ : P ≃* P)
    (h : RealizesAction s U σ) :
    RealizesAction (reindexSectorSystem s a) (matrixIndexEquiv a U) σ := by
  intro p
  have he := congrArg (projectiveIndexEquiv a) (h p)
  simpa only [projectiveIndexEquiv_project,map_mul,map_inv,reindexSectorSystem] using he

section Independent

variable {α₀ α₁ : Type*} [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁]
  [Nonempty α₀] [Nonempty α₁]
variable {d : ℕ}
variable (s : System (Label d) ι) (t : System (Label d) κ)
variable (u : Γ →* MatUnit ι) (v : Γ →* MatUnit κ)
variable (hs : ∀ p, labelProjective s p ∈ sectorImage u)
variable (ht : ∀ p, labelProjective t p ∈ sectorImage v)

@[simp] theorem sectorImageIndexEquiv_sectorPauli (a : ι ≃ α₀) (p : Label d) :
    sectorImageIndexEquiv u a (sectorPauli s u hs p) =
      sectorPauli (reindexSectorSystem s a) (reindexSectorAction u a)
        (reindexSectorPauli_mem s u a hs) p := rfl

/-- Independence in computational coordinates is independence of the
original two sector images, even when their matrix indices differ. -/
theorem independent_of_reindexed_sectorPaulis (a : ι ≃ α₀) (b : κ ≃ α₁)
    (hInd : Subgroup.prod
      (pauliImage (reindexSectorSystem s a) (reindexSectorAction u a) (reindexSectorPauli_mem s u a hs))
      (pauliImage (reindexSectorSystem t b) (reindexSectorAction v b) (reindexSectorPauli_mem t v b ht)) ≤
      jointProjectiveImage (reindexSectorAction u a) (reindexSectorAction v b)) :
    Subgroup.prod (pauliImage s u hs) (pauliImage t v ht) ≤ jointProjectiveImage u v := by
  rintro ⟨x,y⟩ hxy
  obtain ⟨p,rfl⟩ := hxy.1
  obtain ⟨q,rfl⟩ := hxy.2
  have hm := hInd (show
    (sectorImageIndexEquiv u a (sectorPauli s u hs p),
      sectorImageIndexEquiv v b (sectorPauli t v ht q)) ∈ _ from by
    exact ⟨⟨p,(sectorImageIndexEquiv_sectorPauli s u hs a p).symm⟩,
      ⟨q,(sectorImageIndexEquiv_sectorPauli t v ht b q).symm⟩⟩)
  obtain ⟨g,hg⟩ := hm
  have h0 : sectorProjection (reindexSectorAction u a) g =
      sectorImageIndexEquiv u a (sectorPauli s u hs p) := congrArg Prod.fst hg
  have h1 : sectorProjection (reindexSectorAction v b) g =
      sectorImageIndexEquiv v b (sectorPauli t v ht q) := congrArg Prod.snd hg
  rw [← sectorImageIndexEquiv_projection u a] at h0
  rw [← sectorImageIndexEquiv_projection v b] at h1
  exact ⟨g,Prod.ext ((sectorImageIndexEquiv u a).injective h0)
    ((sectorImageIndexEquiv v b).injective h1)⟩

end Independent

/-- Standard label coordinates apply on the literal parity sector, by
the exact equivalence between its basis and the shorter register. -/
theorem exists_standard_coordinates_parity {d : ℕ} {e : Bit}
    [Fact (∀ p : P, p*p=1)] (s : System P (parityLabels (d+1) e)) :
    ∃ a : Label d ≃* P, ∀ x y : HyperbolicSpace d,
      (s.pairing (a (Multiplicative.ofAdd x)) (a (Multiplicative.ofAdd y)) : ℂ) =
        sign (polar (hyperbolicForm d) x y) := by
  let t := reindexSectorSystem s (parityLabelsEquivBits d e)
  obtain ⟨a,ha⟩ := exists_standard_pauli_coordinates t
  refine ⟨a,fun x y => ?_⟩
  rw [← ha]
  exact (sign_binaryValue t _ _).symm

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
