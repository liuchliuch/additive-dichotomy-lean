import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherCoordinates
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUFourThreeOrder

/-! Odd-characteristic higher unitary socles at actual fourth moments two and three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem actual_odd_unitary_component_data [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp2 : p ≠ 2) (hexc : (m+2,p^f) ≠ (4,3))
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hW : ∀ (Z : Type) [Group Z] [Fintype Z] (β : Z →* G),
      (traceFree (representedRootAverage ρ β)).val ∈ W.toSubmodule) :
    let q := p^f
    (q-1)*q^m ≤ Fintype.card ι ∧
      ∃ N : ℕ, finrank ℂ W.toSubmodule ≤ N ∧
        (N : ℤ)*((q : ℤ)^2-1) =
          ((q : ℤ)^(m+2)-(-1)^(m+2))*((q : ℤ)^(m+1)-(-1)^(m+1)) := by
  classical
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF,⟨e⟩⟩ :=
    hK.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFin
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨hp⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,hF,← pow_mul])
  let h : UnitaryFieldData p f F := ⟨hp,hf,by rw [hF,← pow_mul,mul_comm f 2]⟩
  let r := (m+2)/2
  let ε := (m+2)%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hε : ε ≤ 1 := by dsimp [ε]; omega
  obtain ⟨u,L,hL⟩ := exists_projective_unitary_center_line hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover hF A e hf hp2 (by omega) hexc
  let Z := center0 (unitaryInvolution F p f) (unitaryInvolution_involutive hF) (m := m)
  have hbase : Set.range (fun z : Z => (e.trans u) (socleLiftProjection A (b z.val))) =
      lineRootElements h L := by
    change Set.range (fun z : Z => u ((e.toMonoidHom.comp ((socleLiftProjection A).comp b)) z.val)) = _
    rw [hb]
    exact hL
  obtain ⟨hdeg,hc⟩ := actual_unitary_component_bound hF h ρ hρ A e (e.trans u) L b hbs hb
    hbase hf hp2 hm hr hε (by omega) hd W (by
      letI : Fintype Z := Fintype.ofFinite _
      exact hW Z _)
  refine ⟨hdeg,Nat.card (hypIsotropicLines h r ε),hc,?_⟩
  simpa only [← hdim,show m+2-1=m+1 by omega] using
    card_hypLines (r := r) (ε := ε) h hr

/-- A higher-rank odd-characteristic unitary socle cannot occur in the
actual ordinary fourth-moment-two image in odd or defining-coprime degree. -/
theorem no_odd_psu_higher_socle_of_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp2 : p ≠ 2) (hexc : (m+2,p^f) ≠ (4,3))
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hd₂ : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible W.toRepresentation := traceZero_irreducible ρ hd hmom
  obtain ⟨hlow,N,hupper,hN⟩ := actual_odd_unitary_component_data ρ hρ A hm hp2 hexc hK hd₂ W
    (fun _ _ _ β => (traceFree (representedRootAverage ρ β)).property)
  change finrank ℂ (TraceZero ι) ≤ N at hupper
  rw [finrank_traceZero] at hupper
  have hp := hK.admissible.1
  have hq : 3 ≤ p^f := (show 3 ≤ p by have := hp.two_le; omega).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hK.admissible.2.1)
  exact odd_unitary_moment_two_dimension_contradiction hq hm hlow hN (by omega)

/-- At field order at least five the actual normalized form-preserving
fourth-moment-three image excludes the higher unitary socle as well. -/
theorem no_odd_psu_higher_socle_of_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι)
    (B : Mat ι) (hB0 : B ≠ 0) (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp2 : p ≠ 2) (hq : 5 ≤ p^f)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hd₂ : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hmom
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s = -1) ∧ (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with hs | hs
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hs⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hs⟩
  have hsC : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC2 : (s : ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd u hsC hsB hB hmom
  have hW : ∀ (Z : Type) [Group Z] [Fintype Z] (β : Z →* G),
      (traceFree (representedRootAverage ρ β)).val ∈ W.toSubmodule := by
    intro Z _ _ β
    apply (mem_formFixedTraceless u _).mpr
    refine ⟨(traceFree _).property,?_⟩
    let M := representedRootAverage ρ β
    change formAdjoint u (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
      M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,
      show formAdjoint u M = M from representedRootAverage_formAdjoint ρ β u hB]
  have hexc : (m+2,p^f) ≠ (4,3) := fun he => by have := congrArg Prod.snd he; omega
  obtain ⟨hlow,N,hupper,hN⟩ := actual_odd_unitary_component_data ρ hρ A hm hp2 hexc hK hd₂ W hW
  have hD : (finrank ℂ W.toSubmodule : ℚ) =
      (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)+(s : ℚ))/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless u hsC2 hsB
  have hminQ : (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)-1) ≤ 2*((N : ℚ)+1) := by
    have hleQ : (finrank ℂ W.toSubmodule : ℚ) ≤ N := by exact_mod_cast hupper
    rcases hs with rfl | rfl <;> norm_num at hD <;>
      nlinarith [show (0 : ℚ) ≤ Fintype.card ι by positivity]
  exact odd_unitary_moment_three_dimension_contradiction hq hm hlow hN (by exact_mod_cast hminQ)

/-- The dyadic case uses the actual prime-coprime degree rather than
an additional restriction on the position of the represented root. -/
theorem no_odd_psu_higher_socle_of_dyadic_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 2 ≤ j) (hd : Fintype.card ι = 2^j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 2 ≤ m) (hp2 : p ≠ 2) (hexc : (m+2,p^f) ≠ (4,3))
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      (5 ≤ p^f ∧ ∃ B : Mat ι, B ≠ 0 ∧ (∀ g, (ρ g).val * B * (ρ g).val.transpose = B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)) : False := by
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hnd : ¬ (p^f)^m ∣ Fintype.card ι := by
    intro hpdiv
    have hdiv : p ∣ Fintype.card ι := by
      rw [← pow_mul] at hpdiv
      exact (dvd_pow_self p (Nat.mul_ne_zero (by omega : f≠0) (by omega : m≠0))).trans hpdiv
    rw [hd] at hdiv
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv))
  have hd₀ : 3 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 3 ≤ (2 : ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hj)
  rcases hmom with h₂ | ⟨hq,B,hB0,hB,h₃⟩
  · exact no_odd_psu_higher_socle_of_moment_two ρ hρ (by omega) h₂ A hm hp2 hexc hK (Or.inr hnd)
  · exact no_odd_psu_higher_socle_of_moment_three ρ hρ hd₀ B hB0 hB h₃ A hm hp2 hq hK (Or.inr hnd)

/-- The odd unitary dyadic exclusion with the exceptional PSU(4,3)
dispatched by its actual projective order at width at least seven. -/
theorem no_odd_psu_higher_socle_of_large_dyadic_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 7 ≤ j) (hd : Fintype.card ι = 2^j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 4 ≤ n) (hp2 : p ≠ 2)
    (hK : LieModel A.simpleSubgroup .PSU n p f)
    (hmom : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      (5 ≤ p^f ∧ ∃ B : Mat ι, B ≠ 0 ∧ (∀ g, (ρ g).val * B * (ρ g).val.transpose = B) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)) : False := by
  by_cases hex : (n,p^f) = (4,3)
  · have hn4 : n=4 := congrArg Prod.fst hex
    have hq : p^f=3 := congrArg Prod.snd hex
    have hd₀ : 102 ≤ Fintype.card ι := by
      rw [hd]
      exact (by decide : 102 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) hj)
    have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by
      rcases hmom with h₂ | ⟨_,B,hB0,hB,h₃⟩
      · rw [h₂]; norm_num
      · rw [h₃]; norm_num
    exact no_psu_four_three_of_degree_ge_102 ρ hd₀ hlt A hq (by simpa only [hn4] using hK)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    exact no_odd_psu_higher_socle_of_dyadic_moment ρ hρ (by omega) hd A
      (by omega) hp2 hex hK hmom

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
