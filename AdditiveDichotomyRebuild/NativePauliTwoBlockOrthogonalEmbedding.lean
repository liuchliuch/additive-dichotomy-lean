import AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
import CFSG.ClassicalInvolution.Phan.PhanDn.NormFormType
import CFSG.ClassicalGroups.Orthogonal.IsometryConj
import CFSG.ClassicalGroups.Orthogonal.Simple

/-! Restriction of scalars of the actual Hermitian norm embeds the
standard SU core in the split orthogonal derived group at even width. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalEmbedding

open CFSG.Open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.ClassicalInvolution.PhanDn CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin
open NativeCFSGUnitaryModularDegrees
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Binary := ZMod 2
abbrev StandardOmegaPlus (n : ℕ) := StatedOmega (StatedQuadPlus n Binary)

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- In the standard matrix model the unitary subgroup preserves the
split norm form, and its perfect image lies in the actual commutator. -/
theorem exists_standard_su_embedding (hF : Nat.card F = 4) {n : ℕ}
    (hn : 5 ≤ n) (heven : Even n) :
    ∃ f : StandardSU F n →* StandardOmegaPlus n, Function.Injective f := by
  classical
  let : Algebra Binary F := ZMod.algebra F 2
  let σ := unitaryInvolution F 2 1
  have hF' : Nat.card F = (2^1)^2 := hF
  have h₂ : Nat.card Binary = 2^1 := by simp [Binary]
  let QD := quadExt_of_card_of_char_two (F := Binary) 1 h₂ hF'
  obtain ⟨E⟩ := nonempty_isometryEquiv_quadPlus QD heven
  obtain ⟨W,hW⟩ := exists_wittMatrix (p := 2) (f := 1) hF' n
  let e₀ : StandardSU F n ≃* SUid σ n := conjEquiv W hW
  have hnq : (n, (2:ℕ)^1) ≠ (3,2) := by
    intro h
    have he := congrArg Prod.fst h
    change n = 3 at he
    omega
  let : Group.IsPerfect (SUid σ n) := by
    change Group.IsPerfect (SUid (unitaryInvolution F 2 1) n)
    rw [SUid_eq_statedSU hF' n]
    exact CFSG.ClassicalGroups.Unitary.isPerfect_statedSU hF' (by omega) hnq
  let f := suEndN (F := Binary) σ n
  let O := TauCeti.QuadraticMap.orthogonalGroup (Qn QD n)
  have hO : (⊤ : Subgroup (SUid σ n)).map f ≤ O := by
    rintro _ ⟨g,_,rfl⟩
    exact suEndN_mem_orthogonalGroup QD n g
  have hD : (commutator (SUid σ n)).map f ≤ ⁅O,O⁆ := by
    change ⁅(⊤ : Subgroup (SUid σ n)),(⊤ : Subgroup (SUid σ n))⁆.map f ≤ ⁅O,O⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hO hO
  let f' : SUid σ n →* ↥⁅O,O⁆ :=
    f.codRestrict ⁅O,O⁆ (fun g => hD ⟨g,Group.IsPerfect.mem_commutator,rfl⟩)
  have hf : Function.Injective f' := by
    intro a b h
    exact suEndN_injective (F := Binary) σ n (congrArg Subtype.val h)
  let P := TauCeti.QuadraticMap.orthogonalGroup (quadPlus n Binary)
  let M := (toLinEquiv (Fin n ⊕ Fin n) Binary).symm
  have hM : ⁅P,P⁆.map M.toMonoidHom = StandardOmegaPlus n := by
    change ⁅TauCeti.QuadraticMap.orthogonalGroup (quadPlus n Binary),
      TauCeti.QuadraticMap.orthogonalGroup (quadPlus n Binary)⁆.map M.toMonoidHom =
        StandardOmegaPlus n
    rw [commutator_orthogonalGroup_quadPlus (by omega : 3 ≤ n)]
    exact (statedOmega_quadPlus_eq_map (K := Binary) (by omega : 3 ≤ n)).symm
  let e₁ : ↥⁅O,O⁆ ≃* ↥⁅P,P⁆ := commutatorOrthogonalGroupCongr E
  let e₂ : ↥⁅P,P⁆ ≃* StandardOmegaPlus n :=
    (M.subgroupMap _).trans (MulEquiv.subgroupCongr hM)
  exact ⟨(e₂.toMonoidHom.comp e₁.toMonoidHom).comp (f'.comp e₀.toMonoidHom),
    e₂.injective.comp (e₁.injective.comp (hf.comp e₀.injective))⟩

theorem standardOmegaPlus_simple {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup (StandardOmegaPlus n) := by
  have hb : (StatedScalars (Fin n ⊕ Fin n) Binary).subgroupOf (StandardOmegaPlus n) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro g hg
    obtain ⟨z,hz⟩ : ∃ z : Binaryˣ, Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) z =
        g.val := hg
    have ht : z = 1 := by
      apply Units.ext
      have hne := z.ne_zero
      have hc : ∀ x : Binary, x = 0 ∨ x = 1 := by decide
      exact (hc z.val).resolve_left hne
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    rw [← hz, ht, map_one]
    rfl
  let : IsSimpleGroup (StatedProj (StandardOmegaPlus n)) :=
    isSimpleGroup_statedProj_statedOmega_quadPlus (K := Binary) hn
  exact ((QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot).symm.isSimpleGroup

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockOrthogonalEmbedding
