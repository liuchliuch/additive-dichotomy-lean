import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrime
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer
import CFSG.Walter.PSL2Facts.Even

/-! The prime-width abstract candidate list implies full recognition of
the original action. The candidate list itself is an input here. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def alternateIsometryEquiv {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) :
    bilinIsometryGroup B ≃* TauCeti.BilinForm.isometryGroup B := by
  let f := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V
  have hm : (bilinIsometryGroup B).map f.toMonoidHom = TauCeti.BilinForm.isometryGroup B := by
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact TauCeti.BilinForm.mem_isometryGroup_iff.mpr (mem_bilinIsometryGroup.mp hu)
    · intro hg
      exact ⟨f.symm g,mem_bilinIsometryGroup.mpr (TauCeti.BilinForm.mem_isometryGroup_iff.mp hg),
        f.apply_symm_apply g⟩
  exact (f.subgroupMap (bilinIsometryGroup B)).trans (MulEquiv.subgroupCongr hm)

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p = 1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e)) (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)

include hperm

/-- At prime width, the abstract candidate list suffices for exact full
symplectic recognition on the original Pauli labels. -/
theorem actualPauli_eq_full_of_prime_candidates [Fintype L] (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (hcases : (∃ S : Subgroup (linearPauliAction s L hN).range, Nonempty (S ≃* StatedSp d (ZMod 2))) ∨
      (∃ S : Subgroup (linearPauliAction s L hN).range, S.Normal ∧ S.index ∣ d ∧ Nonempty (S ≃* PSL(2,GaloisField 2 d))) ∨ 3 ∣ d) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  rcases hcases with ⟨S,⟨hS⟩⟩ | ⟨S,hNS,hidx,⟨hS⟩⟩ | h3
  · obtain ⟨href⟩ := nonempty_isometryGroup_mulEquiv_statedSp
      (form_alternating s) (form_nondegenerate s) (physical_label_dimension s)
    let hE := (alternateIsometryEquiv (form s)).trans (href.trans hS.symm)
    have : Finite (Module.End (ZMod 2) (Additive P)) := Module.finite_of_finite (ZMod 2)
    have : Finite (bilinIsometryGroup (form s)) := Subtype.finite
    apply Subgroup.eq_of_le_of_card_ge (linearPauliAction_range_le s L hN)
    rw [Nat.card_congr hE.toEquiv]
    exact Nat.card_le_card_of_injective S.subtype Subtype.val_injective
  · let : S.Normal := hNS
    have hd0 : d ≠ 0 := by omega
    let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
    have hF : Fintype.card (GaloisField 2 d) = 2^d := by
      rw [← Nat.card_eq_fintype_card,GaloisField.card 2 d hd0]
    exact (actualPauli_no_normal_SL2_core s L hN hperm hp hd hm S hidx (by omega) hF
      (hS.trans CFSG.Walter.psl2MulEquivSL2OfCharTwo)).elim
  · rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
