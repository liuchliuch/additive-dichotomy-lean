import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeWitnesses
import AdditiveDichotomyRebuild.NativeFiniteTowerActualA4Reduction

/-! Actual projective multiplicity socles of the prepared (A₄) source.
Both nontrivial charges and the identity charge are handled at the same
logical rank in the same physical frame. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower TensorSquareReduction UnarySymmetryGroups
open HomogeneousRayReflection FiniteTowerPreparation NativeBulkMultiplicityRigidity
open NativeFrameTowerTransport NativeFrameSymmetryReflection
open NativeFiniteUnaryAlgebraicTetrahedralFrame
open NativeCyclicChargeNormalizer NativeFiniteLocalMomentDegreesWithPairing
open NativeWeilFusionCapacity NativeDihedralSocleExtraction NativeBellCharacterBridge
open SparseDensityLimits SparseWidthSeparation Filter

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- Select the actual odd block and ambient widths on one progression,
using exceptional sets indexed by the respective logical ranks. -/
theorem exists_tetrahedral_good_widths (E : Set ℕ) (hE : HasNaturalDensityZero E) (R : ℕ) :
    ∃ k : ℕ, R ≤ k ∧ k % 6 = 3 ∧ ¬ 3 ∣ k-1 ∧ ¬ 3 ∣ 3*k-1 ∧
      k-1 ∉ E ∧ 3*k-1 ∉ E := by
  have h₁ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (6:ℕ)) 2
  have h₂ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (18:ℕ)) 8
  obtain ⟨s,hsR,hs⟩ := exists_ge_not_mem_of_hasNaturalDensityZero
    (hasNaturalDensityZero_union h₁ h₂) R
  refine ⟨6*s+3,by omega,by omega,?_,?_,?_,?_⟩
  · rintro ⟨q,hq⟩
    omega
  · rintro ⟨q,hq⟩
    omega
  · intro h
    exact hs (Or.inl (show 6*s+2 ∈ E by convert h using 1 <;> omega))
  · intro h
    exact hs (Or.inr (show 18*s+8 ∈ E by convert h using 1 <;> omega))

/-- The centerful block branch uses all five physical widths on the
paper's progression. The exceptional set is indexed by logical ranks. -/
theorem exists_tetrahedral_good_centerful_widths
    (E : Set ℕ) (hE : HasNaturalDensityZero E) (R : ℕ) :
    ∃ k : ℕ, R ≤ k ∧ k % 6 = 1 ∧ 3 ∣ k-1 ∧ ¬ 3 ∣ 3*k-1 ∧
      k-1 ∉ E ∧ 3*k-1 ∉ E ∧ 9*k-1 ∉ E ∧ 3*k-3 ∉ E ∧ 9*k-7 ∉ E := by
  have h₁ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (6:ℕ)) 0
  have h₂ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (18:ℕ)) 2
  have h₃ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (54:ℕ)) 8
  have h₄ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (18:ℕ)) 0
  have h₅ := hasNaturalDensityZero_affine_preimage hE (by decide : 0 < (54:ℕ)) 2
  obtain ⟨s,hsR,hs⟩ := exists_ge_not_mem_of_hasNaturalDensityZero
    (hasNaturalDensityZero_union h₁ (hasNaturalDensityZero_union h₂
      (hasNaturalDensityZero_union h₃ (hasNaturalDensityZero_union h₄ h₅)))) R
  refine ⟨6*s+1,by omega,by omega,⟨2*s,by omega⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨q,hq⟩
    omega
  · intro h
    exact hs (Or.inl (show 6*s+0 ∈ E by convert h using 1 <;> omega))
  · intro h
    exact hs (Or.inr (Or.inl (show 18*s+2 ∈ E by convert h using 1 <;> omega)))
  · intro h
    exact hs (Or.inr (Or.inr (Or.inl (show 54*s+8 ∈ E by convert h using 1 <;> omega))))
  · intro h
    exact hs (Or.inr (Or.inr (Or.inr (Or.inl (show 18*s+0 ∈ E by convert h using 1 <;> omega)))))
  · intro h
    exact hs (Or.inr (Or.inr (Or.inr (Or.inr (show 54*s+2 ∈ E by convert h using 1 <;> omega)))))

/-- Each actual projective charge receives its literal binary-unitary
socle and solvable quotient, at rank one less than the physical width. -/
theorem eventually_oddCharge_classified (G : GateLibrary) {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    {F : Type} [Field F] [Finite F] (hF : Nat.card F = 4)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : ∀ g, Fixed (G.matrix g))
    (hA : H G ≤ binaryTetrahedralGroup.map projectivize) :
    HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
      ∀ᶠ m in atTop, Even m → m ∉ cyclicDegreeExceptions ∅ →
        ∀ (hn : Odd (m+1)) [Fintype (widthGroup G (m+1))] (ζ : ℂ), ζ^3=1 →
          let σ := oddLogicalActualChargeUnitary G hn hG ζ
          Nonempty (ClassifiedSector F
            (NativeWeilFusionCapacity.projectivize (MultiplicityBellForms.representation σ)) m) ∧
          (ζ = 1 → Nonempty (NativeBellForm G)) := by
  obtain ⟨hDensity,hW⟩ := eventually_oddCharge_weil_witnesses G remaining hF hf hp hm hexact hno hG hA
  refine ⟨hDensity,?_⟩
  filter_upwards [hW] with m hm
  intro hEven hGood hn _ ζ hζ
  obtain ⟨W⟩ := hm hEven hGood hn ζ hζ
  exact ⟨⟨W.projectiveCore⟩,W.bell⟩

/-- The actual prepared library supplies an algebraic common frame and
all three genuine local sector classifications there. -/
theorem prepared_eventually_oddCharge_classified {cutoff : ℕ}
    (remaining : LocalAlmostSimpleRemainingAbove cutoff)
    {F : Type} [Field F] [Finite F] (hF : Nat.card F = 4)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* alternatingGroup (Fin 4)) :
    ∃ (V : UnaryFrame) (hV : AlgebraicFrame V),
      let J := frameLibrary (preparedLibrary G) V hV
      ∃ hG : ∀ g, Fixed (J.matrix g),
        H J ≤ binaryTetrahedralGroup.map projectivize ∧
        (∀ n, Finite (widthGroup J n)) ∧
        HasNaturalDensityZero (cyclicDegreeExceptions ∅) ∧
        ∀ᶠ m in atTop, Even m → m ∉ cyclicDegreeExceptions ∅ →
          ∀ (hn : Odd (m+1)) [Fintype (widthGroup J (m+1))] (ζ : ℂ), ζ^3=1 →
            let σ := oddLogicalActualChargeUnitary J hn hG ζ
            Nonempty (ClassifiedSector F
              (NativeWeilFusionCapacity.projectivize (MultiplicityBellForms.representation σ)) m) ∧
            (ζ=1 → Nonempty (NativeBellForm J)) := by
  let I := preparedLibrary G
  let hfI := preparedFinite G hf
  let hmI := preparedNonmonomial G hm
  let heI := preparedLibrary_hasExactUnaryCharacters G
  have hpI : ¬ SatisfiesProductCondition I := fun h => hp
    ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((NativePhaseReflection.satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hnoI : homogeneousRaySet I = ∅ := (homogeneousRaySet_preparedLibrary G).trans hno
  obtain ⟨V,hV,hFixed,hProj⟩ := exists_algebraic_tetrahedral_frame_image_of_residual I hfI hmI heI e
  let J := frameLibrary I V hV
  have hfJ : AllWidthsProjectivelyFinite J := frameLibrary_allWidthsProjectivelyFinite hV hfI
  have hFJ (n : ℕ) : Finite (widthGroup J n) := by
    change Finite (widthGroup (frameLibrary I V hV) n)
    rw [frameLibrary_widthGroup]
    letI : Finite (widthGroup I n) := prepared_widthGroup_finite G hf n
    let f := frameConjugation V n
    let q : widthGroup I n → (widthGroup I n).map f := fun g => ⟨f g,⟨g,g.property,rfl⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,g,hg,hy⟩
    exact ⟨⟨g,hg⟩,Subtype.ext hy⟩
  have hpJ : ¬ SatisfiesProductCondition J := fun h => hpI (product_of_frameLibrary I V hV h)
  have hmJ : ¬ SatisfiesMonomialCondition J := fun h => hmI (monomial_of_frameLibrary I V hV h)
  have heJ := hasExactUnaryCharacters_frameLibrary I V hV heI
  have hnoJ := homogeneousRaySet_frameLibrary_eq_empty I V hV hnoI
  exact ⟨V,hV,hFixed,hProj,hFJ,
    eventually_oddCharge_classified J remaining hF hfJ hpJ hmJ heJ hnoJ hFixed hProj⟩

end
end AdditiveDichotomyRebuild.NativeTetrahedral
