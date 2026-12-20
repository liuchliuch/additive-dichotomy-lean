import AdditiveDichotomyRebuild.NativeDihedralWidthResidual
import AdditiveDichotomyRebuild.NativeDihedralSocleRanks
import AdditiveDichotomyRebuild.NativeDihedralLocalUnitaryLift
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary

/-! Construction of the local special unitary core from the three
classified actual projective multiplicity images at a dihedral width. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeWeilFusionCapacity NativeCFSGUnitaryModularDegrees Representation
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P M K : Type} [Group P] [Group M] [Finite P] [Field K] [Finite K] [CharP K 2]

/-- The group part of the sector classification, attached to the range
of its literal projective multiplicity map. -/
structure ClassifiedSector (K : Type) [Field K] (f : P →* M) (r : ℕ) where
  core : Subgroup f.range
  normal : core.Normal
  solvable : letI := normal; Group.IsSolvable (f.range ⧸ core)
  unitaryEquiv : core ≃* StatedProj (StatedSU r 2 K)

omit [CharP K 2] in
theorem projectiveSU_simple (hK : Nat.card K = 4) {r : ℕ} (hr : 4 ≤ r) :
    IsSimpleGroup (StatedProj (StatedSU r 2 K)) :=
  CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU K 2 1
    (by simpa using hK) r (by omega) (fun h => by have := congrArg Prod.fst h; omega)

theorem projectiveSU_perfect (hK : Nat.card K = 4) {r : ℕ} (hr : 5 ≤ r) :
    Group.IsPerfect (StatedProj (StatedSU r 2 K)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := equivStatedSU (p := 2) (f := 1) (by simpa using hK) r
  let : Group.IsPerfect (StandardSU K r) := standardSU_perfect hK hr
  let : Group.IsPerfect (StatedSU r 2 K) :=
    Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  exact Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

variable {f : P →* M} {r : ℕ}

def ClassifiedSector.residualMap (C : ClassifiedSector K f r) :
    WidthResidual P →* StatedProj (StatedSU r 2 K) :=
  letI := C.normal
  letI := C.solvable
  C.unitaryEquiv.toMonoidHom.comp (residualProjection f.rangeRestrict C.core)

theorem ClassifiedSector.residualMap_surjective (C : ClassifiedSector K f r)
    (hK : Nat.card K = 4) (hr : 5 ≤ r) :
    Function.Surjective C.residualMap := by
  let : C.core.Normal := C.normal
  let : Group.IsSolvable (f.range ⧸ C.core) := C.solvable
  let : Group.IsPerfect (StatedProj (StatedSU r 2 K)) := projectiveSU_perfect hK hr
  let : Group.IsPerfect C.core := Group.IsPerfect.ofSurjective
    (f := C.unitaryEquiv.symm.toMonoidHom) C.unitaryEquiv.symm.surjective
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  exact C.unitaryEquiv.surjective.comp
    (residualProjection_surjective _ f.rangeRestrict_surjective C.core)

omit [Finite K] [CharP K 2] in
theorem ClassifiedSector.residualMap_eq_one_iff (C : ClassifiedSector K f r)
    (a : WidthResidual P) :
    C.residualMap a = 1 ↔ f a.val = 1 := by
  let : C.core.Normal := C.normal
  let : Group.IsSolvable (f.range ⧸ C.core) := C.solvable
  change C.unitaryEquiv (residualProjection f.rangeRestrict C.core a) = 1 ↔ _
  rw [map_eq_one_iff _ C.unitaryEquiv.injective]
  constructor
  · intro h
    exact congrArg (fun x : C.core => x.val.val) h
  · intro h
    exact Subtype.ext (Subtype.ext h)

/-- The first two sectors have the smaller rank. -/
def sectorRank (r : ℕ) (i : Fin 3) := if i = 2 then r else r - 1

section Width

open NativeFusionVisibility

variable {L H : Type} [Group L] [Finite L] [AddCommGroup H] [Module ℂ H]
variable {V : Fin 3 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The actual residual third core lifts into the original finite width
group. The other two projective sectors are trivial on the lift. -/
theorem exists_dihedral_core_from_classified_width (hK : Nat.card K = 4)
    (hr : 8 ≤ r) (hr6 : r % 6 = 4) (ρ : Representation ℂ L H)
    (η : Representation ℂ P H) (hη : Function.Injective η)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (τ : ∀ i, Representation ℂ L (V i))
    (hτ : ListsConstituents ρ τ)
    (C : ∀ i, ClassifiedSector K (sectorProjection η hcomm (τ i)) (sectorRank r i)) :
    ∃ f : StandardSU K r →* P, Function.Injective f ∧
      (∀ a, sectorProjection η hcomm (τ 0) (f a) = 1) ∧
      (∀ a, sectorProjection η hcomm (τ 1) (f a) = 1) ∧
      ∃ a, η (f a) ≠ 1 := by
  let Q (d : ℕ) := StatedProj (StatedSU d 2 K)
  let C0 : ClassifiedSector K (sectorProjection η hcomm (τ 0)) (r - 1) := C 0
  let C1 : ClassifiedSector K (sectorProjection η hcomm (τ 1)) (r - 1) := C 1
  let C2 : ClassifiedSector K (sectorProjection η hcomm (τ 2)) r := C 2
  let D := WidthResidual P
  let p0 : D →* Q (r - 1) := C0.residualMap
  let p1 : D →* Q (r - 1) := C1.residualMap
  let p2 : D →* Q r := C2.residualMap
  let : IsSimpleGroup (Q (r - 1)) := projectiveSU_simple hK (by omega)
  let : IsSimpleGroup (Q r) := projectiveSU_simple hK (by omega)
  let : Group.IsPerfect (Q r) := projectiveSU_perfect hK (by omega)
  have hc : Nat.Coprime r 3 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  have hne : ¬ Nonempty (Q (r - 1) ≃* Q r) := by
    have e : r - 1 + 1 = r := by omega
    exact e ▸ no_psu_succ_equiv_of_centerless hK (n := r - 1) (by omega) (e.symm ▸ hc)
  let E := p0.ker ⊓ p1.ker
  let π : E →* Q r := p2.comp E.subtype
  have hπ : Function.Surjective π := third_projection_surjective_on_common_kernel p0 p1 p2
    (C0.residualMap_surjective hK (by omega))
    (C1.residualMap_surjective hK (by omega))
    (C2.residualMap_surjective hK (by omega)) hne hne
  have hcent : π.ker ≤ Subgroup.center E := by
    intro a ha
    have hz : a.val.val ∈ Subgroup.center P := by
      apply mem_center_of_sectorProjections_eq_one ρ η hη hcomm τ hτ
      intro i
      fin_cases i
      · exact (C0.residualMap_eq_one_iff a.val).mp a.property.1
      · exact (C1.residualMap_eq_one_iff a.val).mp a.property.2
      · exact (C2.residualMap_eq_one_iff a.val).mp ha
    apply Subgroup.mem_center_iff.mpr
    intro b
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp hz b.val.val))
  obtain ⟨j, hj, hsurj⟩ := exists_dihedral_local_unitary_lift hK hr hr6 π hπ hcent
  let f := D.subtype.comp (E.subtype.comp j)
  refine ⟨f, D.subtype_injective.comp (E.subtype_injective.comp hj), ?_, ?_, ?_⟩
  · exact fun a => (C0.residualMap_eq_one_iff (j a).val).mp (j a).property.1
  · exact fun a => (C1.residualMap_eq_one_iff (j a).val).mp (j a).property.2
  · obtain ⟨x, hx⟩ := exists_ne (1 : Q r)
    obtain ⟨a, ha⟩ := hsurj x
    refine ⟨a, fun h => hx ?_⟩
    have hfa : f a = 1 := hη (h.trans η.map_one.symm)
    have hp : C2.residualMap (j a).val = 1 :=
      (C2.residualMap_eq_one_iff _).mpr (by change (sectorProjection η hcomm (τ 2)) (f a) = _; rw [hfa, map_one])
    exact ha.symm.trans hp

end Width

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
