import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryCatalogueReduction

/-! The no-form trivial-symmetry branch on the full original width.
Physical wire transpositions and three cycles are evaluated on all bit
strings. The catalogue argument then provides the actual simple core. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements
open NativePauliTransitiveCore NativeFlowPlacementFamily
open NativePauliTwoBlockModuleBounds NativePauliTwoBlockCoreInclusion
open NativeTetrahedral (pairSwapMatrix trace_pairSwapMatrix place_physicalPermutation)
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)
open CFSG.Blueprint CFSG.Open QuadraticMap Module Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The original gate-and-wire group on the full computational basis. -/
def fullWidthUnitRepresentation (G : GateLibrary) (d : ℕ) :
    widthGroup G d →* MatUnit (Bits d) := (widthGroup G d).subtype

/-- The physical permutation embeds in the actual gate-and-wire group. -/
def fullPhysicalPermutation (G : GateLibrary) (d : ℕ) :
    Equiv.Perm (Fin d) →* widthGroup G d :=
  (physicalPermutationHom d).codRestrict (widthGroup G d) (physicalPermutation_mem_widthGroup G)

private def swapPlacement {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Placement 2 n :=
  ⟨![i,j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem swapPlacement_matrix {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    place (swapPlacement i j hij) pairSwapMatrix = physicalPermutation (Equiv.swap i j) := by
  let p := swapPlacement i j hij
  change place p pairSwapMatrix = _
  rw [pairSwapMatrix,place_physicalPermutation]
  congr 1
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ Set.range p
  · obtain ⟨w,rfl⟩ := hz
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    fin_cases w
    · exact (congrArg p (Equiv.swap_apply_left (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_left i j).symm
    · exact (congrArg p (Equiv.swap_apply_right (0 : Fin 2) 1)).trans
        (Equiv.swap_apply_right i j).symm
  · have hi : z ≠ i := fun h => hz ⟨0,h.symm⟩
    have hj : z ≠ j := fun h => hz ⟨1,h.symm⟩
    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hz,
      Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem full_wire_swap_trace {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (hd : 2 ≤ d) :
    Matrix.trace (physicalPermutation (Equiv.swap i j)) = (2:ℂ)^(d-1) := by
  rw [← swapPlacement_matrix i j hij,trace_place,trace_pairSwapMatrix,
    show d-1 = d-2+1 by omega,pow_succ]

private theorem exists_nonscalar_full_three_cycle {d : ℕ} (hd : 3 ≤ d) :
    ∃ τ : Equiv.Perm (Fin d), τ.IsThreeCycle ∧
      project (physicalPermutationHom d τ) ≠ 1 := by
  classical
  let a : Fin d := ⟨0,by omega⟩
  let c : Fin d := ⟨1,by omega⟩
  let f : Fin d := ⟨2,by omega⟩
  have hac : a ≠ c := fun h => by cases congrArg Fin.val h
  have haf : a ≠ f := fun h => by cases congrArg Fin.val h
  have hcf : c ≠ f := fun h => by cases congrArg Fin.val h
  let τ := Equiv.swap a c * Equiv.swap a f
  refine ⟨τ,Equiv.Perm.isThreeCycle_swap_mul_swap_same hac haf hcf,?_⟩
  let x : Bits d := fun i => if i = a then 1 else 0
  let y := wireAction τ x
  have hτa : τ a = f := by
    simp [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne haf.symm hcf.symm]
  have hyx : y ≠ x := by
    intro h
    have hv := congrFun h f
    change wireAction τ x f = x f at hv
    rw [← hτa,wireAction_apply,Equiv.symm_apply_apply,hτa] at hv
    simp [x,haf.symm] at hv
  intro h
  have h' : project (physicalPermutationHom d τ) = project (1 : MatUnit (Bits d)) := by simpa
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp h'
  rw [mul_one] at hz
  have he := congrArg (fun M : MatUnit (Bits d) => M.val y x) hz
  change physicalPermutation τ y x = ((z : ℂ) • (1 : Mat (Bits d))) y x at he
  simp [physicalPermutation,permutationMatrix,y,hyx] at he

/-- The actual physical alternating group acts faithfully on the full
block's canonical labels. The proof uses a literal nonscalar three-cycle. -/
theorem fullWire_label_permutation_injective {d : ℕ} (hd : 5 ≤ d)
    (G : GateLibrary) (s : System (Label d) (Bits d))
    (h : ∀ p, labelProjective s p ∈ sectorImage (fullWidthUnitRepresentation G d))
    (hn : ∀ g, project (fullWidthUnitRepresentation G d g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    Function.Injective ((canonicalLabelProjection s (fullWidthUnitRepresentation G d) hn).comp
      (fullPhysicalPermutation G d)) := by
  let u := fullWidthUnitRepresentation G d
  let q := canonicalLabelProjection s u hn
  let w := fullPhysicalPermutation G d
  let W := q.comp w
  change Function.Injective W
  apply (MonoidHom.ker_eq_bot_iff W).mp
  by_contra hBot
  have hNon : Nontrivial W.ker := (Subgroup.nontrivial_iff_ne_bot W.ker).mpr hBot
  have hc : 5 ≤ Nat.card (Fin d) := by simpa
  have hAlt := Equiv.Perm.alternatingGroup_le_of_normal hc hNon
  obtain ⟨τ,hτ,hnot⟩ := exists_nonscalar_full_three_cycle (by omega : 3 ≤ d)
  have hτq : q (w τ) = 1 := hAlt hτ.mem_alternatingGroup
  have hp := (label_projection_eq_one_iff s u h q
    (canonicalLabelProjection_realizes s u hn) (w τ)).mp hτq
  obtain ⟨p,hp⟩ := hp
  have he := congrArg Subtype.val hp
  change labelProjective s p = project (physicalPermutationHom d τ) at he
  have h₂ : project (physicalPermutationHom d τ)^2 = 1 := by
    rw [← he,pow_two,← map_mul]
    have hp₂ : p*p=1 := congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)
    rw [hp₂,map_one]
  let μ : Equiv.Perm (Fin d) →* ProjectiveMatrixGroup (Bits d) :=
    project.comp (physicalPermutationHom d)
  have h₃ : μ τ ^ 3 = 1 := by rw [← map_pow,← hτ.orderOf,pow_orderOf_eq_one,map_one]
  change μ τ ^ 2 = 1 at h₂
  rw [show (3:ℕ) = 2+1 by decide,pow_succ,h₂,one_mul] at h₃
  exact hnot h₃

/-- The literal full-width wire transposition has binary displacement
rank two whenever the canonical Pauli quotient is defined. -/
theorem fullWire_has_rank_two_label_involution {d : ℕ} (hd : 2 ≤ d)
    (G : GateLibrary) (s : System (Label d) (Bits d))
    (hn : ∀ g, project (fullWidthUnitRepresentation G d g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _)) :
    let Q := canonicalLabelQuotient s (fullWidthUnitRepresentation G d) hn
    ∃ q : Q, q^2=1 ∧ finrank (ZMod 2) (q.val.toLinearMap-LinearMap.id).range=2 := by
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  let u := fullWidthUnitRepresentation G d
  have hU (g : widthGroup G d) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat (Bits d)) :=
    widthGroup_isUnitary g.property
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := fun h => by cases congrArg Fin.val h
  let w := fullPhysicalPermutation G d (Equiv.swap i j)
  let q := canonicalLabelProjection s u hn w
  have hw : w^2 = 1 := by
    change fullPhysicalPermutation G d (Equiv.swap i j)^2 = 1
    rw [← map_pow,pow_two,Equiv.swap_mul_self,map_one]
  have hq : q^2 = 1 := by
    change (canonicalLabelProjection s u hn w)^2 = 1
    rw [← map_pow,hw,map_one]
  have ht : ‖Matrix.trace (u w : Mat (Bits d))‖^2 = (2:ℝ)^(2*d-2) := by
    change ‖Matrix.trace (physicalPermutation (Equiv.swap i j))‖^2 = _
    rw [full_wire_swap_trace i j hij (by omega),norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,← pow_mul]
    congr 1
    omega
  have hr : finrank (ZMod 2) (q.val.toLinearMap - LinearMap.id).range = 2 :=
    canonicalLabelAction_displacement_rank_of_trace s u hn w (hU w) (by omega) ht
  exact ⟨q,hq,hr⟩

/-- The actual binary quotient is irreducible and has a centerless
simple normal subgroup with the required degree bounds. -/
abbrev HasFullWidthUnitarySimpleCore (d : ℕ) (Q : Subgroup (HyperbolicLinear d)) : Prop :=
  IsIrreducible (labelRepresentation Q) ∧
    ∃ N : Subgroup Q, N.Normal ∧ IsSimpleGroup N ∧ Subgroup.center N = ⊥ ∧
      CoreDegreeBounds N (2*d)

/-- Unitary fourth moment two on the literal full width supplies an
irreducible quotient and a centerless simple normal core with the two
required binary degree bounds. -/
theorem fullWidth_unitary_simple_core_of_catalogue
    {d : ℕ} (hd : 994 < d) (hpow : ∃ a : ℕ, d = 2^a)
    (hSporadic : sporadicProjectiveOrderBound < d) (hTits : titsProjectiveOrderBound < d)
    (catalogue : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (G : GateLibrary) [Fintype (widthGroup G d)]
    (s : System (Label d) (Bits d)) :
    let u := fullWidthUnitRepresentation G d
    ∀ (hs : ∀ p, labelProjective s p ∈ sectorImage u)
      (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 2 →
      let Q := canonicalLabelQuotient s u hn
      HasFullWidthUnitarySimpleCore d Q := by
  dsimp only
  intro hs hn hPair hM
  let u := fullWidthUnitRepresentation G d
  let Q := canonicalLabelQuotient s u hn
  let : Fact (∀ p : Label d, p*p = 1) :=
    ⟨fun p => congrArg Multiplicative.ofAdd
      (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩
  have hU (g : widthGroup G d) : FiniteFormExtension.IsUnitaryMatrix (u g : Mat (Bits d)) :=
    widthGroup_isUnitary g.property
  have hQ : Q ≤ hyperbolicSymplectic d :=
    canonicalLabelAction_symplectic s u hn (fun x y => by
      have hp := hPair (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      change binaryValue s (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
        polar (hyperbolicForm d) x y at hp
      rw [← hp,sign_binaryValue])
  have hT := canonical_nonzero_transitive_of_moment_two s u hn hU hM
  obtain ⟨q,hq,hr⟩ := fullWire_has_rank_two_label_involution (by omega) G s hn
  have hRad := label_solvableRadical_eq_bot_of_rank_two Q hQ (by omega) hT q hq hr
  let A := (canonicalLabelProjection s u hn).comp (fullPhysicalPermutation G d)
  have hA : Function.Injective A := fullWire_label_permutation_injective (by omega) G s hs hn
  let e : Fin (d-1+1) ≃ Fin d := finCongr (Nat.sub_add_cancel (by omega : 1 ≤ d))
  let incl : alternatingGroup (Fin (d-1+1)) →* Equiv.Perm (Fin d) :=
    e.permCongrHom.toMonoidHom.comp (alternatingGroup _).subtype
  exact ⟨canonicalLabel_irr_of_moment_two (by omega) s u hn hU hM,
    dyadic_transitive_normal_core_of_catalogue hd hpow (e := d-1) (by omega)
      hSporadic hTits catalogue Q hQ hT hRad (A.comp incl)
      (hA.comp (e.permCongrHom.injective.comp (alternatingGroup _).subtype_injective))⟩


end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
