import AdditiveDichotomyRebuild.NativeResidualTensorFactorsIsotypic
import AdditiveDichotomyRebuild.NativeNormalPRestrictionDimension

/-! A second commuting nonabelian factor forces a genuinely nontrivial
multiplicity factor in the actual central-product tensor evaluation. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsDimension
open Representation NativeNormalPRestrictionDimension
open scoped MonoidAlgebra IsMulCommutative
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Schur's lemma and faithfulness make the actual centralizer of any
irreducibly acting subgroup abelian. -/
theorem centralizer_isMulCommutative
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    (P : Subgroup G) [IsIrreducible (ρ.comp P.subtype)] :
    IsMulCommutative (Subgroup.centralizer (P : Set G)) := by
  let F (c : Subgroup.centralizer (P : Set G)) :
      IntertwiningMap (ρ.comp P.subtype) (ρ.comp P.subtype) :=
    { toLinearMap := ρ c.val
      isIntertwining' p := by
        change ρ c.val * ρ p.val = ρ p.val * ρ c.val
        rw [← map_mul,← map_mul]
        exact congrArg ρ (Subgroup.mem_centralizer_iff.mp c.property p.val p.property).symm }
  have hs (c : Subgroup.centralizer (P : Set G)) :
      ∃ z : ℂ, algebraMap ℂ (IntertwiningMap (ρ.comp P.subtype) (ρ.comp P.subtype)) z = F c :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective (F c)
  refine ⟨⟨?_⟩⟩
  intro a b
  apply Subtype.ext
  apply hf
  change ρ (a.val * b.val) = ρ (b.val * a.val)
  rw [map_mul,map_mul]
  obtain ⟨c,hc⟩ := hs a
  obtain ⟨d,hd⟩ := hs b
  have he : F a * F b = F b * F a := by
    rw [← hc,← hd,← map_mul,← map_mul,mul_comm c d]
  exact congrArg IntertwiningMap.toLinearMap he

/-- In particular, a commuting nonabelian subgroup rules out
irreducibility of the first restriction. -/
theorem not_irreducible_of_nonabelian_centralizer
    (ρ : Representation ℂ G V) (hf : Function.Injective ρ)
    (P Q : Subgroup G) (hc : Q ≤ Subgroup.centralizer (P : Set G))
    (hn : ¬ IsMulCommutative Q) : ¬ IsIrreducible (ρ.comp P.subtype) := by
  intro hi
  have := hi
  have := centralizer_isMulCommutative ρ hf P
  apply hn
  refine ⟨⟨?_⟩⟩
  intro a b
  apply Subtype.ext
  change a.val * b.val = b.val * a.val
  exact congrArg (fun c : Subgroup.centralizer (P : Set G) => c.val)
    (mul_comm (⟨a.val,hc a.property⟩ : Subgroup.centralizer (P : Set G))
      (⟨b.val,hc b.property⟩ : Subgroup.centralizer (P : Set G)))

/-- Actual tensor multiplicity has dimension at least two whenever a
second nonabelian subgroup commutes with the chosen factor. -/
theorem multiplicity_ge_two_of_nonabelian_centralizer
    (ρ : Representation ℂ G V) [Nontrivial V] (hf : Function.Injective ρ)
    (P Q : Subgroup G) (hc : Q ≤ Subgroup.centralizer (P : Set G))
    (hn : ¬ IsMulCommutative Q)
    (τ : Representation ℂ P W) [IsIrreducible τ]
    (E : Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ (ρ.comp P.subtype))))
      (ρ.comp P.subtype)) :
    2 ≤ Module.finrank ℂ (IntertwiningMap τ (ρ.comp P.subtype)) := by
  have hp := multiplicity_pos_of_tensor_equiv τ (ρ.comp P.subtype) E
  by_contra h
  have he : Module.finrank ℂ (IntertwiningMap τ (ρ.comp P.subtype)) = 1 := by omega
  exact not_irreducible_of_nonabelian_centralizer ρ hf P Q hc hn
    (irreducible_of_tensor_equiv_multiplicity_one τ (ρ.comp P.subtype) E he)

end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsDimension
