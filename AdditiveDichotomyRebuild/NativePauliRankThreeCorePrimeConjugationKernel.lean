import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualPerfectMinimal
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.OffenderField

/-! A rank-two physical wire involution bounds the actual conjugation
kernel of an irreducible normal label subgroup by the four-field scalars. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeParitySubdirect NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore (extension_degree_dvd_two_of_rank_two)
open CFSG.QuasithinUnique.Setup.Offender

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The conjugation kernel on an irreducible normal binary subgroup
has order dividing three. Its nonidentity elements fix no nonzero labels. -/
theorem conjugation_kernel_card_dvd_three_of_rank_two
    {d : ℕ} (hd : 2 < d) (Q : Subgroup (HyperbolicLinear d))
    (g : Q) (hgs : g^2 = 1) (hgRank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2)
    (N : Subgroup Q) [N.Normal] (hI : Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype)) :
    let C := (MulAut.conjNormal : Q →* MulAut N).ker
    Nat.card C ∣ 3 ∧ ∀ z : C, (∃ v : HyperbolicSpace d, v ≠ 0 ∧ z.val.val v = v) → z = 1 := by
  intro C
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = _
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let H := N.map Q.subtype
  have hHQ : H ≤ Q := Subgroup.map_subtype_le _
  have hHN : (H.subgroupOf Q).Normal := by
    change ((N.map Q.subtype).comap Q.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective Q.subtype_injective]
    infer_instance
  have hNorm := (Subgroup.normal_subgroupOf_iff_le_normalizer hHQ).mp hHN
  let ρ := (labelRepresentation Q).comp N.subtype
  let : IsIrreducible ρ := hI
  have hIrr : IsIrrAct H := by
    intro W hW
    let S : Subrepresentation ρ := ⟨W,fun n _ hv =>
      hW n.val.val ⟨n.val,n.property,rfl⟩ _ hv⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  obtain ⟨F,_,_,_,_,_,hComm,hFDim,_,hSemi⟩ := finite_irreducible_endomorphism_field_core H hIrr
  let : FiniteDimensional F V := hFDim
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  obtain ⟨σ,hσ⟩ := hSemi g.val (hNorm g.property)
  have hInv : Function.Involutive g.val := by
    intro v
    have h := congrArg (fun x : Q => x.val v) hgs
    rw [pow_two] at h
    exact h
  have hD := (extension_degree_dvd_two_of_rank_two g.val hInv σ.toRingEquiv hσ hd hV hgRank).2
  have hscalar (z : C) : ∃ a : F, ∀ v : V, z.val.val v = a • v := by
    apply (hComm z.val.val.toLinearMap).mp
    rintro _ ⟨n,hn,rfl⟩ v
    have he := congrArg (fun m : MulAut N => ((m ⟨n,hn⟩ : N) : Q))
      (show MulAut.conjNormal z.val = 1 from z.property)
    rw [MulAut.conjNormal_apply] at he
    change z.val * n * z.val⁻¹ = n at he
    exact congrArg (fun x : Q => x.val v) (mul_inv_eq_iff_eq_mul.mp he)
  let a (z : C) : F := (hscalar z).choose
  have ha (z : C) (v : V) : z.val.val v = a z • v := (hscalar z).choose_spec v
  obtain ⟨v₀,hv₀⟩ := exists_ne (0 : V)
  let ϕ : C →* F :=
    { toFun := a
      map_one' := (smul_left_injective F hv₀) (by
        change a 1 • v₀ = (1:F) • v₀
        rw [← ha,one_smul]
        rfl)
      map_mul' x y := (smul_left_injective F hv₀) (by
        change a (x*y) • v₀ = (a x*a y) • v₀
        calc
          _ = (x*y).val.val v₀ := (ha _ _).symm
          _ = x.val.val (y.val.val v₀) := rfl
          _ = a x • (y.val.val v₀) := ha _ _
          _ = _ := by rw [ha y,mul_smul]) }
  have hϕ : Function.Injective ϕ := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change a x = a y at h
    rw [ha,ha,h]
  have hunit : Function.Injective ϕ.toHomUnits :=
    fun _ _ h => hϕ (congrArg Units.val h)
  have hCd := Subgroup.card_dvd_of_injective ϕ.toHomUnits hunit
  constructor
  · apply hCd.trans
    rw [Nat.card_units,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    rcases (Nat.dvd_prime Nat.prime_two).mp hD with he | he <;> rw [he] <;> decide
  · rintro z ⟨v,hv,hz⟩
    apply hϕ
    rw [map_one]
    apply smul_left_injective F hv
    change a z • v = (1:F) • v
    rw [← ha,one_smul]
    exact hz

/-- The same kernel bound follows from the original physical width
without a separately supplied rank-two linear witness. -/
theorem canonical_conjugation_kernel_card_dvd_three
    {d : ℕ} (hd : 2 < d) {e : Bit} (G : GateLibrary)
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn)) [N.Normal]
    (hI : Representation.IsIrreducible
      ((labelRepresentation (canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn)).comp N.subtype)) :
    let C := (MulAut.conjNormal (H := N)).ker
    Nat.card C ∣ 3 ∧ ∀ z : C, (∃ v : HyperbolicSpace d, v ≠ 0 ∧ z.val.val v = v) → z = 1 := by
  obtain ⟨g,hgs,hgRank⟩ := canonical_physical_swap_rank_two (by omega : 2 ≤ d) G hP s hn
  exact conjugation_kernel_card_dvd_three_of_rank_two hd _ g hgs hgRank N hI

/-- Every prime greater than three that occurs in the actual label group
survives in its action on an irreducible normal core. -/
theorem prime_dvd_conjugation_order_of_kernel_card_dvd_three
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hker : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hrG : r ∣ Nat.card G) :
    r ∣ Nat.card (MulAut N) := by
  let f : G →* MulAut N := MulAut.conjNormal
  rw [← Subgroup.card_ker_mul_card_range f] at hrG
  have hnot : ¬ r ∣ Nat.card f.ker := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hr3 (h.trans hker)
  exact ((hr.dvd_mul.mp hrG).resolve_left hnot).trans
    (Subgroup.card_dvd_of_injective f.range.subtype f.range.subtype_injective)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
