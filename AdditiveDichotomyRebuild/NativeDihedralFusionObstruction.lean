import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary

/-! The rank contradiction in the dihedral case. All actions below are
the actual two-block multiplicity operators and the actual natural
module of the ambient projective core. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeFusionVisibility NativeCFSGUnitaryModularDegrees
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Finite K] [CharP K 2] {r R : ℕ}
variable {L : Type*} [Group L] [Finite L] {H U : Type}
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable {ρ : Representation ℂ L H} {τ : Representation ℂ L U} [τ.IsIrreducible]
variable {Z : Subgroup L} {χ : Z →* ℂˣ} {P : Type*} [Group P]

/-- Fusion capacity for two blocks with one actual special unitary
factor per block and centerless ambient core. -/
theorem centerless_two_block_capacity (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (hR : 1 ≤ R) (hc : Nat.gcd R 3 = 1)
    (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η : Representation ℂ (StandardSU K r) H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (hnt : ∃ a, η a ≠ 1)
    (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (N : Subgroup P) [N.Normal] [Group.IsSolvable (P ⧸ N)]
    (eN : N ≃* StatedProj (StatedSU R 2 K))
    (j : P →* MultiplicityProjective (τ.IntertwiningMap (ρ.tprod ρ)))
    (β : StandardSU K r × StandardSU K r →* P)
    (hβ : j.comp β = projectivize (multiplicityAction (twoBlockAction
      (commutingAction η hcomm)) τ)) :
    2 * r ≤ R := by
  let : Group.IsPerfect (StandardSU K r) := standardSU_perfect hK hr
  obtain ⟨σ, a, hl, ht⟩ := two_block_natural_action hρ hcomplete η hcomm hnt g hg
    hK hR hc N eN j β hβ
  have hd := unitary_product_finrank_ge hK hr σ ⟨a, hl⟩ ⟨a, ht⟩
  simpa using hd

/-- At dihedral widths the two visible rank-r cores would have to
act through a natural module of dimension 2r-1. -/
theorem dihedral_two_block_rank_obstruction (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (hres : r % 6 = 4) (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η : Representation ℂ (StandardSU K r) H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (hnt : ∃ a, η a ≠ 1)
    (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (N : Subgroup P) [N.Normal] [Group.IsSolvable (P ⧸ N)]
    (eN : N ≃* StatedProj (StatedSU (2 * r - 1) 2 K))
    (j : P →* MultiplicityProjective (τ.IntertwiningMap (ρ.tprod ρ)))
    (β : StandardSU K r × StandardSU K r →* P)
    (hβ : j.comp β = projectivize (multiplicityAction (twoBlockAction
      (commutingAction η hcomm)) τ)) :
    False := by
  have hc : Nat.Coprime (2 * r - 1) 3 := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
  have h := centerless_two_block_capacity hK hr (by omega) hc hρ hcomplete η hcomm hnt
    g hg N eN j β hβ
  omega

/-- Use the actual projective subgroup belonging to the ambient
multiplicity. Its containing the two-block image suffices. -/
theorem dihedral_two_block_rank_obstruction_of_contains (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (hres : r % 6 = 4) (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η : Representation ℂ (StandardSU K r) H)
    (hcomm : ∀ a l, Commute (η a) (ρ l)) (hnt : ∃ a, η a ≠ 1)
    (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (T : Subgroup (MultiplicityProjective (τ.IntertwiningMap (ρ.tprod ρ))))
    (N : Subgroup T) [N.Normal] [Group.IsSolvable (T ⧸ N)]
    (eN : N ≃* StatedProj (StatedSU (2 * r - 1) 2 K))
    (himage : ∀ x, projectivize (multiplicityAction (twoBlockAction
      (commutingAction η hcomm)) τ) x ∈ T) :
    False := by
  let f := projectivize (multiplicityAction (twoBlockAction (commutingAction η hcomm)) τ)
  let β := f.codRestrict T himage
  exact dihedral_two_block_rank_obstruction hK hr hres hρ hcomplete η hcomm hnt g hg
    N eN T.subtype β (MonoidHom.ext fun _ => rfl)

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
