import AdditiveDichotomyRebuild.NativeParitySectorReindex
import AdditiveDichotomyRebuild.NativeMomentTwoCoreClifford

/-! The literal central quotient of a noncentral normal two-core supplies
the Pauli group on any parity-sector coordinate type of power-of-two size. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open GateSemantics NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear
open NativeClassTwoOperatorSystemPairing NativeClassTwoOperatorSystemRepresentatives
open NativeClassTwoOperatorSystem NativeClassTwoPauliFrame NativeClassTwoOperatorSystemDimension
open NativeNormalClassTwoCliffordFrame NativeNormalAbelianScalars
open NativeCharacteristicPCore NativeFiniteFittingSymplectic
open NativeTensorAlgebraNormalizerRestriction QuadraticMap
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {Γ ι : Type*} [Group Γ] [Fintype Γ]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance crossCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance crossCoreBinaryLabel {d : ℕ} : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

private theorem project_representativeElement
    {P : Type*} [Group P] [Fintype P] [DecidableEq P]
    (ρ : P →* Matrix.unitaryGroup ι ℂ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation ρ)] (g : P) :
    project (matrixUnitHom ρ g) =
      project (representative ρ (QuotientGroup.mk g : CentralQuotient P)) := by
  let q : CentralQuotient P := QuotientGroup.mk g
  let a := representativeElement q
  have hz : g / a ∈ Subgroup.center P := by
    exact (QuotientGroup.eq_iff_div_mem).mp (representativeElement_spec q).symm
  let z : Subgroup.center P := ⟨g / a,hz⟩
  have hg : g = z.val * a := by simp [z]
  change project (matrixUnitHom ρ g) = project (matrixUnitHom ρ a)
  apply (project_eq_iff _ _).mpr
  refine ⟨centerScalar ρ z,?_⟩
  calc
    matrixUnitHom ρ g = matrixUnitHom ρ z.val * matrixUnitHom ρ a := by
      rw [← map_mul,← hg]
    _ = _ := by rw [matrixUnitHom_center_scalar ρ (centerScalar ρ) (centerScalar_spec ρ) z]

private def relabelCoreSystem {P Q : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
    [CommGroup Q] [Fintype Q] [DecidableEq Q] (s : System P ι) (a : Q ≃* P) :
    System Q ι where
  representative q := s.representative (a q)
  unitary q := s.unitary (a q)
  pairing :=
    { toFun := fun q => (s.pairing (a q)).comp a.toMonoidHom
      map_one' := by ext q; simp
      map_mul' p q := by ext r; simp }
  pairing_injective := by
    intro p q hpq
    apply a.injective
    apply s.pairing_injective
    apply MonoidHom.ext
    intro r
    obtain ⟨x,rfl⟩ := a.surjective r
    exact congrArg (fun f : Q →* ℂˣ => f x) hpq
  conjugation g p := s.conjugation (a g) (a p)
  cardinality := (Fintype.card_congr a.toEquiv).trans s.cardinality

/-- A faithful irreducible normal class-two restriction with central
squares has a complete Pauli system. Its projective range is exactly the
original image of the normal subgroup in the literal matrix coordinates. -/
theorem exists_literal_pauli_system_of_normal_class_two {d : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ) (a : ι ≃ Bits d)
    (P : Subgroup Γ)
    [Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (hc : ∀ g h : P, ⁅g,h⁆ ∈ Subgroup.center P) (h2 : ∀ g : P, g*g ∈ Subgroup.center P) :
    ∃ s : System (Label d) ι,
      (labelProjective s).range = P.map (project.comp (matrixUnitHom ρ)) ∧
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let _ := quotientCommGroup hc
  let _ : Fact (∀ p : CentralQuotient P, p*p = 1) := ⟨quotient_exponent_two h2⟩
  let t := operatorSystem (ρ.comp P.subtype) (hf.comp Subtype.val_injective) hc
  obtain ⟨e,he⟩ := exists_standard_pauli_coordinates (reindexSectorSystem t a)
  let s := relabelCoreSystem t e
  refine ⟨s,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(representativeElement (e p)).val,(representativeElement (e p)).property,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      let u : P := ⟨g,hg⟩
      let q : CentralQuotient P := QuotientGroup.mk u
      obtain ⟨p,hp⟩ := e.surjective q
      refine ⟨p,?_⟩
      change project (representative (ρ.comp P.subtype) (e p)) = project (matrixUnitHom ρ g)
      rw [hp]
      exact (project_representativeElement (ρ.comp P.subtype) u).symm
  · intro p q
    rw [← he p.toAdd q.toAdd]
    rfl

/-- The ordinary moment-two hypotheses construct the normal two-core
system directly, with no external Pauli-system or commutator premise. -/
theorem moment_two_noncentral_core_literal_paulis {d : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ) (a : ι ≃ Bits d)
    (hd : 2 ≤ Fintype.card ι)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) :
    ∃ s : System (Label d) ι,
      (labelProjective s).range = (pCore 2 Γ).map (project.comp (matrixUnitHom ρ)) ∧
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) := by
  let P := pCore 2 Γ
  have hn' : ¬ IsMulCommutative P := by
    intro ha
    let : IsMulCommutative P := ha
    exact hn (moment_two_normal_abelian_central ρ hf hd hm P (fun x y => mul_comm' x y))
  let : Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype)) :=
    moment_two_nonabelian_normal_p_restriction_irreducible ρ hf hd hm P (pCore_isPGroup 2 Γ) hn'
  exact exists_literal_pauli_system_of_normal_class_two ρ hf a P
    (moment_two_pCore_class_two ρ hf hd hm)
    (fun g => by simpa only [pow_two] using moment_two_pCore_power_central ρ hf hd hm g)

/-- Moment three with an actual invariant tensor form yields the same
literal core system in either form type. -/
theorem moment_three_noncentral_core_literal_paulis {d : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ) (a : ι ≃ Bits d)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (hn : ¬ pCore 2 Γ ≤ Subgroup.center Γ) :
    ∃ s : System (Label d) ι,
      (labelProjective s).range = (pCore 2 Γ).map (project.comp (matrixUnitHom ρ)) ∧
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) := by
  let P := pCore 2 Γ
  have hn' : ¬ IsMulCommutative P := by
    intro ha
    let : IsMulCommutative P := ha
    exact hn (moment_three_normal_abelian_central ρ hf hd B hBn hB hm P (fun x y => mul_comm' x y))
  let : Representation.IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype)) :=
    moment_three_nonabelian_normal_p_restriction_irreducible ρ hf hd B hBn hB hm P
      (pCore_isPGroup 2 Γ) hn'
  exact exists_literal_pauli_system_of_normal_class_two ρ hf a P
    (moment_three_pCore_class_two ρ hf hd B hBn hB hm)
    (fun g => by simpa only [pow_two] using moment_three_pCore_power_central ρ hf hd B hBn hB hm g)

omit [Fintype Γ] in
/-- Normality transfers to the original sector action through the literal
equality of projective ranges, even if the original ordinary action has
a kernel or differs by a character. -/
theorem original_sector_contains_and_normalizes_core_paulis {d : ℕ}
    {Δ : Type*} [Group Δ] (ρ : Γ →* Matrix.unitaryGroup ι ℂ) (u : Δ →* MatUnit ι)
    (hu : sectorImage u = sectorImage (matrixUnitHom ρ))
    (P : Subgroup Γ) [P.Normal] (s : System (Label d) ι)
    (hs : (labelProjective s).range = P.map (project.comp (matrixUnitHom ρ))) :
    (∀ p, labelProjective s p ∈ sectorImage u) ∧
      (∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)) := by
  constructor
  · intro p
    rw [hu]
    have hp : labelProjective s p ∈ (labelProjective s).range := ⟨p,rfl⟩
    rw [hs] at hp
    obtain ⟨g,_,hg⟩ := hp
    exact ⟨g,hg⟩
  · intro g
    have hm : project (u g) ∈ sectorImage (matrixUnitHom ρ) := hu ▸ (show
      project (u g) ∈ sectorImage u from ⟨g,rfl⟩)
    obtain ⟨x,hx⟩ := hm
    rw [hs,← hx]
    exact image_normalized P (project.comp (matrixUnitHom ρ)) x

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
