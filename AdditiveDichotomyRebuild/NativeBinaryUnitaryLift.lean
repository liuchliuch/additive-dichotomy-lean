import CFSG.LieType.Steinberg.CentralExt.SUEvenFieldTwo
import CFSG.LieType.Steinberg.CentralExt.PerfectLift

namespace AdditiveDichotomyRebuild.NativeBinaryUnitaryLift

open CFSG.Open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt

/-- Pull back a finite central extension to the binary special unitary group,
then use its section and the uniqueness of lifts from a perfect group. -/
theorem statedSU_existsUnique_lift_of_central_two
    {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = (2 ^ 1) ^ 2)
    {n : ℕ} (he : Even n) (hn : 8 ≤ n)
    {E G : Type} [Group E] [Finite E] [Group G] {π : E →* G}
    (hπ : Function.Surjective π) (hcen : π.ker ≤ Subgroup.center E)
    (α : StatedSU n (2 ^ 1) F →* G) :
    ∃! β : StatedSU n (2 ^ 1) F →* E, π.comp β = α := by
  obtain ⟨s, hs⟩ := SUEvenTwo.statedSU_exists_section_of_central_two hF he hn
    (π := pullbackFst α π) (pullbackFst_surjective hπ) (ker_pullbackFst_le_center hcen)
  let β := (MonoidHom.snd (StatedSU n (2 ^ 1) F) E).comp ((pullback α π).subtype.comp s)
  have hβ : π.comp β = α := by
    ext x
    have hfst : ((s x : pullback α π) : StatedSU n (2 ^ 1) F × E).1 = x := hs x
    have hmem := mem_pullback.1 (s x).2
    rw [hfst] at hmem
    exact hmem.symm
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Group.IsPerfect (StatedSU n (2 ^ 1) F) :=
    SUClosed.isPerfect_statedSU hF (by omega)
  exact ⟨β, hβ, fun γ hγ => eq_of_comp_eq_of_isPerfect hcen (hγ.trans hβ.symm)⟩

end AdditiveDichotomyRebuild.NativeBinaryUnitaryLift
