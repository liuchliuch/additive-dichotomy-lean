import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import AdditiveDichotomyRebuild.NativeBinaryUnitaryLift

namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open NativeCFSGUnitaryModularDegrees NativeWeilFusionCapacity
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary

noncomputable section

/-- At a dihedral block width the perfect cover gives an actual copy of
the standard special unitary group in a finite central preimage. -/
theorem exists_dihedral_local_unitary_lift
    {K E : Type} [Field K] [Finite K] [CharP K 2] [Group E] [Finite E]
    (hK : Nat.card K = 4) {r : ℕ} (hr : 8 ≤ r) (hr6 : r % 6 = 4)
    (π : E →* StatedProj (StatedSU r 2 K))
    (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E) :
    ∃ f : StandardSU K r →* E,
      Function.Injective f ∧ Function.Surjective (π.comp f) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK' : Nat.card K = (2 ^ 1) ^ 2 := by simpa using hK
  have heven : Even r := ⟨r / 2, by omega⟩
  have hc : Nat.Coprime r 3 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  let q := centerlessProjectiveToSU hK (by omega : 1 ≤ r) hc
  let e := equivStatedSU hK' r
  obtain ⟨s, hs, _⟩ := NativeBinaryUnitaryLift.statedSU_existsUnique_lift_of_central_two
    hK' heven hr hπ hcen
    q.symm.toMonoidHom
  let f := s.comp e.toMonoidHom
  have hf : π.comp f = (e.trans q.symm).toMonoidHom := by
    rw [show π.comp f = (π.comp s).comp e.toMonoidHom from rfl, hs]
    rfl
  refine ⟨f, ?_, hf.symm ▸ (e.trans q.symm).surjective⟩
  intro x y hxy
  apply (e.trans q.symm).injective
  change (e.trans q.symm).toMonoidHom x = (e.trans q.symm).toMonoidHom y
  rw [← hf]
  exact congrArg π hxy

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
