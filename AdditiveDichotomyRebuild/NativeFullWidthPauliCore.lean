import AdditiveDichotomyRebuild.NativeFullWidthProjectivePauli
import AdditiveDichotomyRebuild.NativePhysicalV4BlockLabelAction
import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductPlacement

/-! The action of an original projective width group on the full-width
Pauli labels and its application to the two physical blocks. -/
namespace AdditiveDichotomyRebuild.NativeFullWidthPauliCore

open GateSemantics ProjectiveTower Representation
open NativeFullWidthProjectivePauli NativeBinaryGLCocycle
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParityOrthogonalGraph NativeParitySubdirect
open NativeParityIndependentBlockProduct NativePauliNormalizerTrace
open NativePauliTwoBlockPhysicalPlacement NativePauliTwoBlockModuleBounds
open NativePauliTwoBlockCoreInclusion
open NativePhysicalV4Sector

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (G : GateLibrary) {n : ℕ} (S : System (Label n) (Bits n))
variable (hS : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G n))
variable (hn : ∀ g : widthGroup G n,
  project (physicalUnits G n g) ∈ Subgroup.normalizer ((labelProjective S).range : Set _))

private theorem physicalWidthImageEquiv_widthRay (g : widthGroup G n) :
    physicalWidthImageEquiv G n (widthRay G n g) = sectorProjection (physicalUnits G n) g := by
  apply Subtype.ext
  rw [physicalWidthImageEquiv_val]
  change physicalProjectiveEquiv n (projectivize n g.val) = project (physicalUnits G n g)
  rw [physicalProjectiveEquiv_projectivize,physicalUnits_apply]

private theorem physicalPauli_image_iff (x : projectiveWidthGroup G n) :
    x ∈ physicalPauli G S ↔ physicalWidthImageEquiv G n x ∈ pauliImage S (physicalUnits G n) hS := by
  rw [← projectivePauli_subgroupOf_eq_pauliImage S (physicalUnits G n) hS]
  exact Iff.rfl

/-- The Pauli coordinates, carried from the ordinary matrix image to the
original projective width group. -/
def physicalPauliLabels : Label n ≃* physicalPauli G S :=
  let φ := physicalWidthImageEquiv G n
  let e := MonoidHom.ofInjective (sectorPauli_injective S (physicalUnits G n) hS)
  e.trans (MulEquiv.ofBijective (f := (φ.symm.toMonoidHom.comp
      (pauliImage S (physicalUnits G n) hS).subtype).codRestrict (physicalPauli G S)
        (fun p => (physicalPauli_image_iff G S hS _).mpr (by
          change φ (φ.symm p.val) ∈ pauliImage S (physicalUnits G n) hS
          rw [φ.apply_symm_apply]
          exact p.property))) ⟨
    fun a b hab => Subtype.ext (φ.symm.injective (congrArg Subtype.val hab)),
    fun x => ⟨⟨φ x.val,(physicalPauli_image_iff G S hS x.val).mp x.property⟩,
      Subtype.ext (φ.symm_apply_apply x.val)⟩⟩)

@[simp] theorem physicalPauliLabels_image (p : Label n) :
    physicalWidthImageEquiv G n (physicalPauliLabels G S hS p).val =
      sectorPauli S (physicalUnits G n) hS p :=
  (physicalWidthImageEquiv G n).apply_symm_apply _

abbrev PhysicalLabelQuotient := canonicalLabelQuotient S (physicalUnits G n) hn

include hS in
private theorem physicalLabelProjection_exists :
    ∃ q : projectiveWidthGroup G n →* PhysicalLabelQuotient G S hn,
      Function.Surjective q ∧ q.ker = physicalPauli G S ∧
      ∀ g, q (widthRay G n g) = canonicalLabelProjection S (physicalUnits G n) hn g := by
  obtain ⟨e,hs,hK,he⟩ := exists_actual_label_projection S (physicalUnits G n) hS hn
  let q := e.comp (physicalWidthImageEquiv G n).toMonoidHom
  refine ⟨q,hs.comp (physicalWidthImageEquiv G n).surjective,?_,?_⟩
  · ext x
    rw [MonoidHom.mem_ker]
    change (physicalWidthImageEquiv G n x) ∈ e.ker ↔ _
    rw [hK]
    exact Iff.rfl
  · intro g
    change e (physicalWidthImageEquiv G n (widthRay G n g)) = _
    rw [physicalWidthImageEquiv_widthRay]
    exact he g

include hS in
/-- Actual quotient map with the scalar kernel already removed. -/
def physicalLabelProjection : projectiveWidthGroup G n →* PhysicalLabelQuotient G S hn :=
  Classical.choose (physicalLabelProjection_exists G S hS hn)

theorem physicalLabelProjection_surjective : Function.Surjective (physicalLabelProjection G S hS hn) :=
  (Classical.choose_spec (physicalLabelProjection_exists G S hS hn)).1

@[simp] theorem physicalLabelProjection_ker : (physicalLabelProjection G S hS hn).ker = physicalPauli G S :=
  (Classical.choose_spec (physicalLabelProjection_exists G S hS hn)).2.1

@[simp] theorem physicalLabelProjection_widthRay (g : widthGroup G n) :
    physicalLabelProjection G S hS hn (widthRay G n g) =
      canonicalLabelProjection S (physicalUnits G n) hn g :=
  (Classical.choose_spec (physicalLabelProjection_exists G S hS hn)).2.2 g

theorem physicalLabelProjection_conj (g : projectiveWidthGroup G n) (x : HyperbolicSpace n) :
    (physicalPauliLabels G S hS (Multiplicative.ofAdd
      ((physicalLabelProjection G S hS hn g).val x))).val =
        g * (physicalPauliLabels G S hS (Multiplicative.ofAdd x)).val * g⁻¹ := by
  obtain ⟨a,rfl⟩ := widthRay_surjective G n g
  apply (physicalWidthImageEquiv G n).injective
  rw [map_mul,map_mul,map_inv,physicalPauliLabels_image,physicalPauliLabels_image,
    physicalWidthImageEquiv_widthRay,physicalLabelProjection_widthRay]
  exact (sectorPauli_conjugation S (physicalUnits G n) hS _
    (canonicalLabelProjection_realizes S (physicalUnits G n) hn) a (Multiplicative.ofAdd x)).symm

include hS in
theorem physicalPauli_isPGroup : IsPGroup 2 (physicalPauli G S) := by
  apply isPGroup_iff_pow_pow_eq_one.mpr
  intro x
  obtain ⟨p,rfl⟩ := (physicalPauliLabels G S hS).surjective x
  refine ⟨1,?_⟩
  change (physicalPauliLabels G S hS p)^2 = 1
  rw [← map_pow]
  have hp : p^2 = 1 := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)
  rw [hp,map_one]

include hS in
theorem physicalPauli_ne_bot (hn0 : 0 < n) : physicalPauli G S ≠ ⊥ := by
  intro h
  have he := pauliImage_ne_bot S (physicalUnits G n) hS hn0
  apply he
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨x,rfl⟩ := (physicalWidthImageEquiv G n).surjective z
  have hx := (physicalPauli_image_iff G S hS x).mpr hz
  rw [h,Subgroup.mem_bot] at hx
  rw [hx,map_one]
  exact Subgroup.one_mem _

private theorem labelRepresentation_injective (Q : Subgroup (HyperbolicLinear n)) :
    Function.Injective (labelRepresentation Q) := by
  intro x y h
  apply Subtype.ext
  exact LinearEquiv.ext (fun p => LinearMap.congr_fun h p)

/-- The required module bounds on the block's actual simple normal
subgroup force all literal block Paulis into the ambient Pauli group. -/
theorem library_clifford_of_full_width_pauli_core
    {k : ℕ} (hk : 0 < k) (hwidth : ∀ a, G.arity a ≤ k+k)
    [Finite (projectiveWidthGroup G k)]
    (S : System (Label k) (Bits k)) (T : System (Label (k+k)) (Bits (k+k)))
    (hS : ∀ p, labelProjective S p ∈ sectorImage (physicalUnits G k))
    (hT : ∀ p, labelProjective T p ∈ sectorImage (physicalUnits G (k+k)))
    (hnS : ∀ g : widthGroup G k,
      project (physicalUnits G k g) ∈ Subgroup.normalizer ((labelProjective S).range : Set _))
    (hnT : ∀ g : widthGroup G (k+k),
      project (physicalUnits G (k+k) g) ∈ Subgroup.normalizer ((labelProjective T).range : Set _))
    (hI : (labelRepresentation (PhysicalLabelQuotient G S hnS)).IsIrreducible)
    (N : Subgroup (PhysicalLabelQuotient G S hnS)) [N.Normal] [Finite N] [IsSimpleGroup N]
    (hN : Subgroup.center N = ⊥) (hD : CoreDegreeBounds N (2*k)) :
    SatisfiesCliffordCondition G := by
  let B := projectiveWidthGroup G k
  let A := physicalPauli G T
  let P := physicalPauli G S
  let f := physicalLabelProjection G S hS hnS
  let F := physicalLabelProjection G T hT hnT
  have hF : F.ker = A := physicalLabelProjection_ker G T hT hnT
  have hf : f.ker = P := physicalLabelProjection_ker G S hS hnS
  letI : A.Normal := hF ▸ F.normal_ker
  let E := (QuotientGroup.quotientMulEquivOfEq hF.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective F (physicalLabelProjection_surjective G T hT hnT))
  let η := (labelRepresentation (PhysicalLabelQuotient G T hnT)).comp E.toMonoidHom
  have hη : Function.Injective η := (labelRepresentation_injective _).comp E.injective
  let L := N.comap f
  let q := f.subgroupComap N
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨b,hb⟩ := physicalLabelProjection_surjective G S hS hnS x.val
    refine ⟨⟨b,?_⟩,Subtype.ext hb⟩
    change f b ∈ N
    rw [show f b = x.val from hb]
    exact x.property
  have hkq : q.ker = P.subgroupOf L := by
    ext x
    change q x = 1 ↔ x.val ∈ P
    rw [← hf,MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hPL : P ≤ L := by
    intro x hx
    change f x ∈ N
    rw [← hf,MonoidHom.mem_ker] at hx
    rw [hx]
    exact Subgroup.one_mem _
  let eKer : q.ker ≃* P :=
    (MulEquiv.subgroupCongr hkq).trans (Subgroup.subgroupOfEquivOfLe hPL)
  have hp : IsPGroup 2 q.ker := (physicalPauli_isPGroup G S hS).of_equiv eKer.symm
  have hq0 : q.ker ≠ ⊥ := by
    intro h
    apply physicalPauli_ne_bot G S hS hk
    apply le_bot_iff.mp
    intro p hp
    let x := eKer.symm (⟨p,hp⟩ : P)
    have hx : x = 1 := by
      apply Subtype.ext
      exact Subgroup.mem_bot.mp (h ▸ x.property)
    have he := congrArg (fun a : P => a.val) (eKer.apply_symm_apply (⟨p,hp⟩ : P))
    change (eKer x).val = p at he
    rw [hx,map_one] at he
    exact Subgroup.mem_bot.mpr he.symm
  let ρ := (labelRepresentation (PhysicalLabelQuotient G S hnS)).comp f
  letI := hI
  letI : IsIrreducible ρ :=
    irreducible_comp_surjective _ f (physicalLabelProjection_surjective G S hS hnS)
  have hρ : ρ.ker = P := by
    ext x
    rw [← hf,MonoidHom.mem_ker,MonoidHom.mem_ker]
    change labelRepresentation _ (f x) = 1 ↔ f x = 1
    rw [← map_one (labelRepresentation (PhysicalLabelQuotient G S hnS)),
      (labelRepresentation_injective _).eq_iff]
  have hdim : Module.finrank (ZMod 2) (HyperbolicSpace (k+k)) ≤ 2*(2*k) := by
    rw [hyperbolicSpace_finrank]
    omega
  have hi := (blockPauli_le_of_core_degrees P L A (physicalPauli_isPGroup G T hT)
    q hq hp hq0 hN hkq (physicalPauliLabels G S hS) ρ hρ
    (physicalLabelProjection_conj G S hS hnS)
    (twoBlockEmbedding G k) (twoBlockEmbedding_injective G k) (blockSwapElement G k)
    (twoBlockEmbedding_swap G k) η hη (by omega : 0 < 2*k) hD hdim).1
  have hleft : (twoBlockEmbedding G k).comp (MonoidHom.inl B B) = leftProjectiveWidthHom G k :=
    MonoidHom.ext (twoBlockEmbedding_left G k)
  rw [hleft] at hi
  refine library_clifford_of_left_physical_pauli_inclusion G hk hwidth S T hS (fun g => ?_) hi
  have h := hnT g
  rwa [physicalUnits_apply, ← projectivePauli_eq_labelRange] at h

end
end AdditiveDichotomyRebuild.NativeFullWidthPauliCore
