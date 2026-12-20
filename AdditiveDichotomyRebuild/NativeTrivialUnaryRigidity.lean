import AdditiveDichotomyRebuild.NativeFullWidthPauliCore
import AdditiveDichotomyRebuild.NativeTrivialUnaryWidthMoments
import AdditiveDichotomyRebuild.NativePhysicalV4FullWidthUnitaryCore

/-! The trivial unary case uses the two full physical widths, without
passing through multiplicity coordinates or a parity restriction. -/
namespace AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity

open GateSemantics ProjectiveTower UnarySymmetryGroups UnaryCharacterExactification
open TensorSquareReduction HomogeneousRayReflection Filter
open NativeTrivialUnaryWidthMoments NativeFullWidthProjectivePauli NativeFullWidthPauliCore
open NativePauliTwoBlockModuleBounds NativeParitySubdirect NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeBellCharacterBridge NativeMultiplicityMoments
open MultiplicityBellForms (tensorSpace)
open NativePhysicalV4Sector NativeDihedralSocleExtraction CFSG.Blueprint
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The form case retains the original physical symmetric tensor and multiplier. -/
def PhysicalOrthogonalDesign (G : GateLibrary) (n : ℕ) [Fintype (widthGroup G n)] : Prop :=
  let σ := widthUnitaryRepresentation G n
  FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
    NormalizedFiniteFormImage σ ∧
    ∃ (B : (QubitMatrix n)ˣ) (ξ : widthGroup G n →* ℂˣ),
      (B : QubitMatrix n).transpose = B ∧ (B : QubitMatrix n) ∈ tensorSpace σ ξ

/-- The two actual sources used for trivial unary symmetry. -/
def PhysicalDesign (G : GateLibrary) (n : ℕ) [Fintype (widthGroup G n)] : Prop :=
  FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2 ∨
    PhysicalOrthogonalDesign G n

/-- The group-theoretic conclusions needed at the smaller physical width. -/
def PhysicalDesignCore (G : GateLibrary) (n : ℕ) : Prop :=
  ∃ (S : System (Label n) (Bits n))
    (hS : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G n))
    (hn : ∀ g : widthGroup G n,
      project (physicalUnits G n g) ∈ Subgroup.normalizer ((labelProjective S).range : Set _)),
    ∃ N : Subgroup (PhysicalLabelQuotient G S hn),
      N.Normal ∧ IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*n)

/-- The exact remaining almost-simple exclusion in the unitary moment
alternative at the original width. -/
def NoPhysicalUnitaryAlmostSimple (G : GateLibrary) (n : ℕ) : Prop :=
  ¬ Nonempty (AlmostSimpleMomentImage (widthUnitaryRepresentation G n).range.subtype)

/-- The actual ordinary Pauli system combined with moment two supplies
the full small-width design core. -/
theorem physicalDesignCore_of_moment_two_of_literal
    (G : GateLibrary) {n : ℕ} [Fintype (widthGroup G n)]
    (hd : 994 < n) (hpow : ∃ a : ℕ, n = 2^a)
    (hSporadic : sporadicProjectiveOrderBound < n) (hTits : titsProjectiveOrderBound < n)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (hm : FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2)
    (hsys : HasLiteralPauliSystem n (physicalUnits G n)) : PhysicalDesignCore G n := by
  obtain ⟨S,hS,hn,hPair⟩ := hsys
  have he : fullWidthUnitRepresentation G n = physicalUnits G n := by
    apply MonoidHom.ext
    intro g
    exact (physicalUnits_apply G n g).symm
  have hS' : ∀ p, labelProjective S p ∈ sectorImage (fullWidthUnitRepresentation G n) := by
    rw [he]
    exact hS
  have hn' : ∀ g : widthGroup G n, project (fullWidthUnitRepresentation G n g) ∈
      Subgroup.normalizer ((labelProjective S).range : Set _) := by
    rw [he]
    exact hn
  have hM : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue
      (fullWidthUnitRepresentation G n)) = 2 := by
    rw [he]
    exact hm
  have hCore := (fullWidth_unitary_simple_core_of_catalogue hd hpow hSporadic hTits
    catalogue G S hS' hn' hPair hM).2
  have hCore' : ∃ (hnU : ∀ g : widthGroup G n,
      project (fullWidthUnitRepresentation G n g) ∈
        Subgroup.normalizer ((labelProjective S).range : Set _)),
      ∃ N : Subgroup (canonicalLabelQuotient S (fullWidthUnitRepresentation G n) hnU),
        N.Normal ∧ IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧ CoreDegreeBounds N (2*n) :=
    ⟨hn',hCore⟩
  rw [he] at hCore'
  obtain ⟨hnU,hCoreU⟩ := hCore'
  exact ⟨S,hS,hnU,hCoreU⟩

/-- If the actual unitary almost-simple alternative is absent, the full
original width has its literal Pauli group. -/
theorem physical_literal_of_moment_two_of_no_almostSimple
    (G : GateLibrary) {n : ℕ} [Fintype (widthGroup G n)] (hn : 0 < n)
    (hm : FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2)
    (hno : NoPhysicalUnitaryAlmostSimple G n) : HasLiteralPauliSystem n (physicalUnits G n) := by
  have hdim : 2 ≤ Fintype.card (Bits n) := by
    rw [show Fintype.card (Bits n) = 2^n by simp [Bits,Bit]]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  exact (dyadic_moment_two_literal_paulis_or_almostSimple (widthUnitaryRepresentation G n)
    (Equiv.refl (Bits n)) hdim hm).resolve_right hno

/-- The moment-two design-core dispatcher uses the same actual almost
simple alternative as the ambient Pauli extraction. -/
theorem physicalDesignCore_of_moment_two_of_no_almostSimple
    (G : GateLibrary) {n : ℕ} [Fintype (widthGroup G n)]
    (hd : 994 < n) (hpow : ∃ a : ℕ, n = 2^a)
    (hSporadic : sporadicProjectiveOrderBound < n) (hTits : titsProjectiveOrderBound < n)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (hm : FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2)
    (hno : NoPhysicalUnitaryAlmostSimple G n) : PhysicalDesignCore G n :=
  physicalDesignCore_of_moment_two_of_literal G hd hpow hSporadic hTits catalogue hm
    (physical_literal_of_moment_two_of_no_almostSimple G (by omega) hm hno)

private theorem physicalDesign_label_irreducible (G : GateLibrary) {n : ℕ} (hn0 : 2 ≤ n)
    [Fintype (widthGroup G n)] (hD : PhysicalDesign G n)
    (S : System (Label n) (Bits n))
    (hS : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G n))
    (hn : ∀ g : widthGroup G n,
      project (physicalUnits G n g) ∈ Subgroup.normalizer ((labelProjective S).range : Set _)) :
    (labelRepresentation (PhysicalLabelQuotient G S hn)).IsIrreducible := by
  let σ := widthUnitaryRepresentation G n
  rcases hD with h₂ | ⟨h₃,hF,_,_,_,_⟩
  · exact canonicalLabel_irr_of_moment_two (by omega : 0 < n) S (physicalUnits G n) hn
      (fun g => ⟨Matrix.mem_unitaryGroup_iff'.mp (σ g).property,
        Matrix.mem_unitaryGroup_iff.mp (σ g).property⟩) h₂
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    exact canonicalLabel_irr_of_form_moment_three (by omega) S σ hn hS hF h₃

/-- With the actual local design classifications at dyadic widths, the
trivial residual unary branch produces a common Clifford frame for all
native gates. The width and family instances are constructed here. -/
theorem library_clifford_of_trivial_unary_of_physical_designs
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hfin : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hK : Nat.card (K G) = 1)
    (hno : homogeneousRaySet G = ∅)
    (cutoff : ℕ)
    (block : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n →
      (∃ a : ℕ, n = 2^a) → PhysicalDesign G n → PhysicalDesignCore G n)
    (ambient : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n →
      (∃ a : ℕ, n = 2^a) → PhysicalDesign G n → HasLiteralPauliSystem n (physicalUnits G n)) :
    SatisfiesCliffordCondition G := by
  have heventual : ∀ᶠ n : ℕ in atTop, Even n → ∀ [Fintype (widthGroup G n)], PhysicalDesign G n := by
    rcases eventually_trivial_unary_width_moments G hf hp hm hexact hK hno with h | h
    · exact h.mono (fun _ hh _ _ => Or.inl hh)
    · exact h.mono (fun _ hh he _ => Or.inr (hh he))
  obtain ⟨N,hN⟩ := eventually_atTop.1 heventual
  let a := max cutoff (max N (max G.maxArity 2))
  let k := 2^(a+1)
  have hk : a < k := a.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ a))
  have hke : Even k := by
    rw [show k = 2^a*2 from pow_succ 2 a]
    exact even_iff_two_dvd.mpr ⟨2^a,mul_comm _ _⟩
  have hde : Even (k+k) := ⟨k,rfl⟩
  have hcut : cutoff ≤ k := (le_max_left _ _).trans hk.le
  have hkn : N ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk.le
  have hge : 2 ≤ k := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hk.le
  have hwidth (g : Fin G.size) : G.arity g ≤ k+k := by
    have hg : G.arity g ≤ G.maxArity := Finset.le_sup (f := G.arity) (Finset.mem_univ g)
    exact hg.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hk.le.trans (Nat.le_add_right k k)))))
  letI : Finite (widthGroup G k) := hfin k
  letI : Finite (widthGroup G (k+k)) := hfin (k+k)
  letI : Fintype (widthGroup G k) := Fintype.ofFinite _
  letI : Fintype (widthGroup G (k+k)) := Fintype.ofFinite _
  letI : Finite (projectiveWidthGroup G k) := hf k
  have h₁ : PhysicalDesign G k := hN k hkn hke
  have h₂ : PhysicalDesign G (k+k) := hN (k+k) (by omega) hde
  obtain ⟨S,hS,hnS,L,hL,hSimple,hCenter,hBounds⟩ := block k hcut ⟨a+1,rfl⟩ h₁
  obtain ⟨T,hT,hnT,_⟩ := ambient (k+k) (by omega) ⟨a+2,by
    change 2^(a+1) + 2^(a+1) = 2^(a+2)
    rw [pow_succ (2:ℕ) (a+1),Nat.mul_two]⟩ h₂
  letI := hL
  letI := hSimple
  letI : Finite (PhysicalLabelQuotient G S hnS) := Finite.of_surjective _
    (canonicalLabelProjection_surjective S (physicalUnits G k) hnS)
  exact library_clifford_of_full_width_pauli_core G (by omega) hwidth S T hS hT hnS hnT
    (physicalDesign_label_irreducible G hge h₁ S hS hnS) L hCenter hBounds


/-- The trivial-unary reduction now supplies both moment-two calls from
one actual almost-simple exclusion. The form cases have their own
orthogonal design input on the same physical widths. -/
theorem library_clifford_of_trivial_unary_of_actual_design_classification
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hfin : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (hK : Nat.card (K G) = 1)
    (hno : homogeneousRaySet G = ∅) (cutoff : ℕ)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (unitary : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n →
      (∃ a : ℕ, n = 2^a) →
      FiniteMoment.fourthMoment (fun g => (widthUnitaryRepresentation G n g).val) = 2 →
        NoPhysicalUnitaryAlmostSimple G n)
    (formBlock : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n →
      (∃ a : ℕ, n = 2^a) → PhysicalOrthogonalDesign G n → PhysicalDesignCore G n)
    (formAmbient : ∀ (n : ℕ) [Fintype (widthGroup G n)], cutoff ≤ n →
      (∃ a : ℕ, n = 2^a) → PhysicalOrthogonalDesign G n →
        HasLiteralPauliSystem n (physicalUnits G n)) :
    SatisfiesCliffordCondition G := by
  let N := max cutoff (max 995 (max (sporadicProjectiveOrderBound+1) (titsProjectiveOrderBound+1)))
  have hBounds {n : ℕ} (hn : N ≤ n) : cutoff ≤ n ∧ 994 < n ∧
      sporadicProjectiveOrderBound < n ∧ titsProjectiveOrderBound < n := by
    dsimp [N] at hn
    omega
  apply library_clifford_of_trivial_unary_of_physical_designs G hf hfin hp hm hexact hK hno N
  · intro n _ hn hpow h
    obtain ⟨hcut,hd,hSporadic,hTits⟩ := hBounds hn
    rcases h with h | h
    · exact physicalDesignCore_of_moment_two_of_no_almostSimple G hd hpow hSporadic hTits
        catalogue h (unitary n hcut hpow h)
    · exact formBlock n hcut hpow h
  · intro n _ hn hpow h
    obtain ⟨hcut,hd,_,_⟩ := hBounds hn
    rcases h with h | h
    · exact physical_literal_of_moment_two_of_no_almostSimple G (by omega) h
        (unitary n hcut hpow h)
    · exact formAmbient n hcut hpow h

end
end AdditiveDichotomyRebuild.NativeTrivialUnaryRigidity
