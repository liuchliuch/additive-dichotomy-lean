import AdditiveDichotomyRebuild.NativeTetrahedralPlacedNaturalSupports
import AdditiveDichotomyRebuild.NativeTetrahedralPermutationProjection
import Mathlib.Logic.Equiv.Fintype

/-! Physical swaps normalize the actually placed block residual.
The projected natural swaps identify its intrinsic displacement support. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower NativeTetrahedral NativeFlowPlacementFamily
open NativeDihedralSocleExtraction NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeWeilFusionCentralSupports NativeCyclicChargeNormalizer Representation
open NativeCanonicalWeilOrbits CFSG.ClassicalGroups.UnitaryFlag
open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem via_embedding_swap {k n : ℕ} (p : Placement k n) (a b : Fin k) :
    (Equiv.swap a b).viaFintypeEmbedding p = Equiv.swap (p a) (p b) := by
  classical
  apply Equiv.ext
  intro i
  by_cases h : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := h
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    by_cases hj : j = a
    · subst j
      simp
    by_cases hb : j = b
    · subst j
      simp
    rw [Equiv.swap_apply_of_ne_of_ne hj hb,
      Equiv.swap_apply_of_ne_of_ne (fun he => hj (p.injective he)) (fun he => hb (p.injective he))]
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h,
      Equiv.swap_apply_of_ne_of_ne (fun he => h ⟨a,he.symm⟩) (fun he => h ⟨b,he.symm⟩)]

private theorem placed_width_swap (G : GateLibrary) {k n : ℕ} (p : Placement k n) (a b : Fin k) :
    oddBlock_widthPlacement G p (physicalWidthPermutation G k (Equiv.swap a b)) =
      physicalWidthPermutation G n (Equiv.swap (p a) (p b)) := by
  apply Subtype.ext
  apply Units.ext
  change place p (physicalPermutation (Equiv.swap a b)) = physicalPermutation (Equiv.swap (p a) (p b))
  rw [NativeTetrahedral.place_physicalPermutation,via_embedding_swap]

private theorem residual_projected_conj {Γ : Type} [Group Γ]
    (π : Γ →* WidthResidual Γ) (hπ : ∀ a : WidthResidual Γ, π a.val = a)
    (u : Γ) (a b : WidthResidual Γ)
    (h : b.val = u * a.val * u⁻¹) :
    b = π u * a * (π u)⁻¹ := by
  have he := congrArg π h
  simpa only [hπ,map_mul,map_inv] using he

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- The actual projection of a physical internal swap normalizes the
literal placed source residual rather than an abstract block model. -/
theorem actual_block_swap_normalizes_natural_residual
    (G : GateLibrary) {k n r : ℕ} [Group.IsPerfect (StandardSU F r)]
    (f : StandardSU F r →* WidthResidual (widthGroup G k)) (hf : Function.Surjective f)
    (p : Placement k n)
    (ν : WidthResidual (widthGroup G n) →* SUid (unitaryInvolution F 2 1) n)
    (π : widthGroup G n →* WidthResidual (widthGroup G n)) (hπ : ∀ a, π a.val = a)
    (hAnchor : ∀ (a b : Fin n) x,
      naturalWidthRepresentation ν (π (physicalWidthPermutation G n (Equiv.swap a b))) x =
        wireSwapLinear a b x) (a b : Fin k) (g : StandardSU F r) :
    let β := oddBlock_residualPlacement G p ((WidthResidual (widthGroup G k)).subtype.comp f)
    let η := (naturalWidthRepresentation ν).comp β
    ∃ g', ∀ x, wireSwapLinear (p a) (p b) (η g x) =
      η g' (wireSwapLinear (p a) (p b) x) := by
  intro β η
  let u := physicalWidthPermutation G k (Equiv.swap a b)
  let U := physicalWidthPermutation G n (Equiv.swap (p a) (p b))
  let D := WidthResidual (widthGroup G k)
  letI : D.Normal := by
    change (WidthResidual (widthGroup G k)).Normal
    rw [widthResidual_eq_perfectResidual]
    letI : (perfectResidual (widthGroup G k)).Characteristic := perfectResidual_characteristic
    infer_instance
  let y := MulAut.conjNormal (H := D) u (f g)
  obtain ⟨g',hg'⟩ := hf y
  refine ⟨g',fun x => ?_⟩
  let P := oddBlock_widthPlacement G p
  have hP : P u = U := placed_width_swap G p a b
  have he : (β g').val = U * (β g).val * U⁻¹ := by
    change P (f g').val = U * P (f g).val * U⁻¹
    rw [hg']
    change P (u*(f g).val*u⁻¹) = _
    rw [map_mul,map_mul,map_inv,hP]
  have hEq : β g' * π U = π U * β g := by
    rw [residual_projected_conj π hπ U (β g) (β g') he]
    group
  rw [← hAnchor (p a) (p b) x,← hAnchor (p a) (p b) (η g x)]
  have h := congrArg (fun z => naturalWidthRepresentation ν z x) hEq
  simpa only [map_mul,Module.End.mul_apply,η,MonoidHom.comp_apply,U] using h.symm

/-- The literal internal three-cycle is in the actually placed perfect
block and gives a nonidentity natural action. -/
theorem actual_block_has_natural_cycle
    (G : GateLibrary) {k n r : ℕ} (hk : 5 ≤ k) [Group.IsPerfect (StandardSU F r)]
    (f : StandardSU F r →* WidthResidual (widthGroup G k)) (hf : Function.Surjective f)
    (p : Placement k n)
    (ν : WidthResidual (widthGroup G n) →* SUid (unitaryInvolution F 2 1) n)
    (π : widthGroup G n →* WidthResidual (widthGroup G n)) (hπ : ∀ a, π a.val = a)
    (hAnchor : ∀ (a b : Fin n) x,
      naturalWidthRepresentation ν (π (physicalWidthPermutation G n (Equiv.swap a b))) x =
        wireSwapLinear a b x) :
    let β := oddBlock_residualPlacement G p ((WidthResidual (widthGroup G k)).subtype.comp f)
    let η := (naturalWidthRepresentation ν).comp β
    ∃ i j l : Fin k, ∃ g,
      η g ≠ 1 ∧ ∀ x, η g x = wireSwapLinear (p i) (p j) (wireSwapLinear (p j) (p l) x) := by
  classical
  intro β η
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let l : Fin k := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have he := congrArg Fin.val h; simp [i,j] at he
  have hjl : j ≠ l := by intro h; have he := congrArg Fin.val h; simp [j,l] at he
  have hil : i ≠ l := by intro h; have he := congrArg Fin.val h; simp [i,l] at he
  let e : Equiv.Perm (Fin k) := Equiv.swap i j * Equiv.swap j l
  let P := physicalWidthPermutation G k
  let E := alternatingGroup (Fin k)
  have he : e ∈ E := by
    change Equiv.Perm.sign e = 1
    simp [e,Equiv.Perm.sign_swap hij,Equiv.Perm.sign_swap hjl]
  letI : Group.IsPerfect E := Group.isPerfect_def.mpr
    (commutator_alternatingGroup_eq_top (α := Fin k) (by simpa using hk))
  let ι := P.comp E.subtype
  have hE : P e ∈ WidthResidual (widthGroup G k) := by
    rw [widthResidual_eq_perfectResidual]
    exact Subgroup.mem_iInf.mpr (fun t => perfect_image_mem_derivedSeries ι t ⟨e,he⟩)
  obtain ⟨g,hg⟩ := hf ⟨P e,hE⟩
  let u := physicalWidthPermutation G n (Equiv.swap (p i) (p j))
  let v := physicalWidthPermutation G n (Equiv.swap (p j) (p l))
  have hβ : (β g).val = u*v := by
    change oddBlock_widthPlacement G p (f g).val = _
    rw [hg]
    change oddBlock_widthPlacement G p (P (Equiv.swap i j * Equiv.swap j l)) = _
    rw [map_mul,map_mul,placed_width_swap,placed_width_swap]
  have hπβ : β g = π u * π v := by
    have hp := congrArg π hβ
    rwa [hπ,map_mul] at hp
  have ha (x : Fin n → F) : η g x = wireSwapLinear (p i) (p j) (wireSwapLinear (p j) (p l) x) := by
    change naturalWidthRepresentation ν (β g) x = _
    rw [hπβ,map_mul,Module.End.mul_apply,hAnchor,hAnchor]
  refine ⟨i,j,l,g,?_ ,ha⟩
  intro h
  let x : Fin n → F := Pi.single (p i) 1
  have hv := congrArg (fun A : Module.End F (Fin n → F) => A x (p i)) h
  rw [ha] at hv
  simp only [wireSwapLinear_apply,Equiv.swap_apply_left,Module.End.one_apply] at hv
  simp [x,(p.injective.ne hil).symm] at hv

/-- Every actual placed natural block preserves the untouched wires
and fixes the vectors constant on its supporting subset. -/
theorem actual_anchored_block_natural_support
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 20 ≤ k) (hOdd : Odd k)
    (h₃ : 3 ∣ k-1) (w : Fˣ) (hw : w ≠ 1) [Group.IsPerfect (StandardSU F (k-1))]
    (f : StandardSU F (k-1) ≃* WidthResidual (widthGroup G k))
    (ν : WidthResidual (widthGroup G (3*k)) →* SUid (unitaryInvolution F 2 1) (3*k))
    (hν : Function.Injective ν)
    (π : widthGroup G (3*k) →* WidthResidual (widthGroup G (3*k))) (hπ : ∀ a, π a.val = a)
    (hAnchor : ∀ (a b : Fin (3*k)) x,
      naturalWidthRepresentation ν (π (physicalWidthPermutation G (3*k) (Equiv.swap a b))) x =
        wireSwapLinear a b x)
    (S : Finset (Fin (3*k))) (hS : S.card = k) :
    let p := (finCongr hS.symm).toEmbedding.trans (supportPlacement S)
    let β := oddBlock_residualPlacement G p
      ((WidthResidual (widthGroup G k)).subtype.comp f.toMonoidHom)
    let η := (naturalWidthRepresentation ν).comp β
    (∀ g x i, i ∉ S → η g x i = x i) ∧
      (∀ g x, (∀ i ∈ S, ∀ j ∈ S, x i = x j) → η g x = x) := by
  classical
  intro p β η
  let z := cubicScalarSU hF h₃ w
  have hP : Set.range p = (S : Set (Fin (3*k))) := by
    rw [← supportPlacement_range]
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨finCongr hS.symm j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨finCongr hS j,by simp [p]⟩
  obtain ⟨hDim,hFixed⟩ := placed_cubic_support_dimension hF G hk h₃ w hw
    ((WidthResidual (widthGroup G k)).subtype.comp f.toMonoidHom)
    (Subtype.val_injective.comp f.injective) ν hν S hS
  have hNormal (a : Fin (3*k)) (ha : a ∈ S) (b : Fin (3*k)) (hb : b ∈ S) (g : StandardSU F (k-1)) :
      ∃ g', ∀ x, wireSwapLinear a b (η g x) = η g' (wireSwapLinear a b x) := by
    have ha' : a ∈ Set.range p := hP.symm ▸ ha
    have hb' : b ∈ Set.range p := hP.symm ▸ hb
    obtain ⟨a',rfl⟩ := ha'
    obtain ⟨b',rfl⟩ := hb'
    exact actual_block_swap_normalizes_natural_residual G f.toMonoidHom f.surjective
      p ν π hπ hAnchor a' b' g
  obtain ⟨a,b,c,g,hg,hCycle⟩ := actual_block_has_natural_cycle G (by omega)
    f.toMonoidHom f.surjective p ν π hπ hAnchor
  have hmem (i : Fin k) : p i ∈ S := by
    have hi : p i ∈ Set.range p := ⟨i,rfl⟩
    rw [hP] at hi
    exact hi
  have hCycle' : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ g,
      η g ≠ 1 ∧ ∀ x, η g x = wireSwapLinear a b (wireSwapLinear b c x) :=
    ⟨p a,hmem a,p b,hmem b,p c,hmem c,g,hg,hCycle⟩
  have hD := blockDisplacementSpace_eq_supportedSumZero η z (cubicScalarSU_central hF h₃ w)
    (cubicScalarSU_cube hF h₃ w) hFixed S
    (by simpa only [η,MonoidHom.comp_apply,β,p,z,hS] using hDim) hNormal hCycle'
  have hMov := (displacement_span_eq_cubic_moving η z (cubicScalarSU_central hF h₃ w)
    (cubicScalarSU_cube hF h₃ w) hFixed).symm.trans hD
  refine ⟨?_,?_⟩
  · intro g x i hi
    have hx : η g x - x ∈ blockDisplacementSpace η :=
      Submodule.subset_span ⟨g,x,rfl⟩
    have hx' := (mem_supportedSumZero.mp (hD ▸ hx)).2 i hi
    exact sub_eq_zero.mp hx'
  · intro g x hx
    apply hFixed g x
    apply (fixed_cubic_on_tetrahedral_block_iff (η z) (by rw [← map_pow,cubicScalarSU_cube,map_one])
      (unitaryInvolution F 2 1) (suid_natural_preserves_wire_hermitian hF (ν (β z)))
      S (hS.symm ▸ hOdd) hMov x).mpr
    exact hx

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
