import AdditiveDichotomyRebuild.NativePauliTransitiveCorePrimeTransfer
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSL2
import AdditiveDichotomyRebuild.NativePauliMomentOrbits

/-! Exclusion of an abstract extension-field core at prime half-dimension. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module NativePauliSemilinearInvolution
open CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
local notation "GL₂" => LinearMap.GeneralLinearGroup (ZMod 2) V
local notation "End₂" => Module.End (ZMod 2) V

def subgroupBinaryRepresentation (U : Subgroup GL₂) : Representation (ZMod 2) U V :=
  (Units.coeHom End₂).comp U.subtype

private theorem normal_labels_transitive_of_prime_index {d : ℕ} (hp : d.Prime) (hd : 3 < d)
    (hV : finrank (ZMod 2) V = 2*d) (U : Subgroup GL₂)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g : U, (g.val : End₂) x = y)
    (N : Subgroup U) [N.Normal] (hidx : N.index ∣ d) :
    ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g : N, ((g.val.val : GL₂) : End₂) x = y := by
  let X := {x : V // x ≠ 0}
  let : MulAction U X :=
    { smul := fun g x => ⟨(g.val : End₂) x.val,fun h => x.property (g.val.toLinearEquiv.injective
        (h.trans (map_zero (g.val : End₂)).symm))⟩
      one_smul _ := Subtype.ext rfl
      mul_smul _ _ _ := Subtype.ext rfl }
  have : MulAction.IsPretransitive U X := ⟨fun x y => by
    obtain ⟨g,hg⟩ := htrans x.val y.val x.property y.property
    exact ⟨g,Subtype.ext hg⟩⟩
  have hcop : Nat.Coprime N.index (Nat.card X) := by
    change Nat.Coprime N.index (Nat.card {x : V // x ≠ 0})
    rw [card_nonzero_binary_space hV]
    exact (prime_coprime_binary_nonzero_card hp hd).coprime_dvd_left hidx
  have hN := normal_pretransitive_of_coprime_index N hcop
  intro x y hx hy
  obtain ⟨g,hg⟩ := hN.exists_smul_eq (⟨x,hx⟩ : X) ⟨y,hy⟩
  exact ⟨g,congrArg Subtype.val hg⟩

omit [FiniteDimensional (ZMod 2) V] in
private theorem irreducible_of_nonzero_transitive {G : Type*} [Group G]
    (ρ : Representation (ZMod 2) G V) [Nontrivial V]
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g, ρ g x = y) : ρ.IsIrreducible := by
  let : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥,⊤,fun h => bot_ne_top
    (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) h :
      (⊥ : Submodule (ZMod 2) V) = ⊤)⟩⟩
  refine ⟨?_⟩
  intro S
  by_cases hbot : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨x,hx,hx0⟩ := S.toSubmodule.ne_bot_iff.mp hbot
    apply eq_top_iff.mpr
    intro y _
    by_cases h : y = 0
    · rw [h]
      exact S.toSubmodule.zero_mem
    obtain ⟨g,hg⟩ := htrans x y hx0 h
    exact hg ▸ S.apply_mem_toSubmodule g hx

/-- A transitive binary group with a rank-two involution cannot have a
normal abstract `SL₂(2^s)` of index dividing the prime half-dimension. -/
theorem no_normal_SL2_core_of_prime_rank_two {d s : ℕ} (hp : d.Prime) (hd : 3 < d)
    (hV : finrank (ZMod 2) V = 2*d) (U : Subgroup GL₂)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → ∃ g : U, (g.val : End₂) x = y)
    (a : U) (ha₂ : a ^ 2 = 1) (har : finrank (ZMod 2) ((a.val : End₂) - LinearMap.id).range = 2)
    (N : Subgroup U) [N.Normal] (hidx : N.index ∣ d)
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (hs : 1 ≤ s)
    (hF : Fintype.card F = 2^s) (e : N ≃* SL(2,F)) : False := by
  have hN := normal_labels_transitive_of_prime_index hp hd hV U htrans N hidx
  have hodd : Odd N.index := by
    rcases (Nat.dvd_prime hp).mp hidx with h | h
    · rw [h]; decide
    · rw [h]; exact hp.odd_of_ne_two (by omega)
  have haN : a ∈ N := involution_mem_of_odd_quotient N hodd a ha₂
  let v : N := ⟨a,haN⟩
  have ha1 : a ≠ 1 := by
    intro h
    rw [h] at har
    change finrank (ZMod 2) ((1 : End₂) - LinearMap.id).range = 2 at har
    rw [Module.End.one_eq_id,sub_self,LinearMap.range_zero,finrank_bot] at har
    omega
  let ρ : Representation (ZMod 2) SL(2,F) V :=
    (subgroupBinaryRepresentation U).comp (N.subtype.comp e.symm.toMonoidHom)
  have hρ (x : SL(2,F)) : ρ x = (((e.symm x : N).val : U).val : End₂) := rfl
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) V)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have hI : ρ.IsIrreducible := irreducible_of_nonzero_transitive ρ (fun x y hx hy => by
    obtain ⟨g,hg⟩ := hN x y hx hy
    exact ⟨e g,by rw [hρ,e.symm_apply_apply]; exact hg⟩)
  have he : ρ (e v) = (a.val : End₂) := by rw [hρ,e.symm_apply_apply]
  have hnt : ∃ g, ρ g ≠ 1 := ⟨e v,fun h => ha1 (Subtype.ext (Units.ext (he.symm.trans h)))⟩
  have hev : e v ≠ 1 := fun h => ha1 (congrArg Subtype.val (e.injective (h.trans e.map_one.symm)))
  have hv₂ : v*v = 1 := by
    apply Subtype.ext
    change a*a = 1
    simpa only [pow_two] using ha₂
  have he₂ : e v * e v = 1 := by rw [← map_mul,hv₂,map_one]
  have h := sl2_involution_binary_displacement_half hs hF ρ hI hnt (e v) hev he₂
  rw [he,har,hV] at h
  omega

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p = 1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e)) (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))

omit [FiniteDimensional (ZMod 2) (Additive P)] in
/-- Actual Pauli orbit transitivity of the fourth moment two on its
binary quotient image. -/
theorem actualPauli_nonzero_transitive_of_moment_two [Fintype L]
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    ∀ x y : Additive P, x ≠ 0 → y ≠ 0 → ∃ g : (linearPauliAction s L hN).range,
      (g.val : Module.End (ZMod 2) (Additive P)) x = y := by
  intro x y hx hy
  let ρ : L →* MatUnit (parityLabels (d+1) e) := Unitary.toUnits.comp L.subtype
  have hU (g : L) : FiniteFormExtension.IsUnitaryMatrix (ρ g : Mat (parityLabels (d+1) e)) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp g.val.property,Matrix.mem_unitaryGroup_iff.mp g.val.property⟩
  have hs (g : L) : RealizesAction s (ρ g) (pauliAction s L hN g) := by
    rw [pauliAction_apply]
    exact labelActionOfNormalizer_realizes s _ (hN g)
  obtain ⟨g,hg⟩ := NativePauliMomentOrbits.nonidentity_labels_transitive_of_moment_two
    s ρ (pauliAction s L hN) hs hU hm x.toMul y.toMul
    (fun h => hx (congrArg Additive.ofMul h)) (fun h => hy (congrArg Additive.ofMul h))
  exact ⟨⟨linearPauliAction s L hN g,⟨g,rfl⟩⟩,congrArg Additive.ofMul hg⟩

variable (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation e τ ∈ L)
include hperm

/-- Exclude the abstract extension-field core in the paper's prime-width
unitary branch, using the genuine wire-swap trace. -/
theorem actualPauli_no_normal_SL2_core [Fintype L] (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range) [N.Normal] (hidx : N.index ∣ d)
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {j : ℕ} (hj : 1 ≤ j)
    (hF : Fintype.card F = 2^j) (e' : N ≃* SL(2,F)) : False := by
  let g := swapElement L hperm (by omega)
  let a := (linearPauliAction s L hN).rangeRestrict g
  have ha : a^2=1 := by
    change ((linearPauliAction s L hN).rangeRestrict g)^2=1
    rw [← map_pow,swapElement_sq,map_one]
  exact no_normal_SL2_core_of_prime_rank_two hp hd (physical_label_dimension s) _
    (actualPauli_nonzero_transitive_of_moment_two s L hN hm) a ha
    (rank_pauliAction_swap s L hN hperm (by omega)) N hidx hj hF e'

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
