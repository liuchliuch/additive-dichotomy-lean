import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicPerfectFactors
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddSocle
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenOrthogonal
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeConjugationKernel
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadic

/-! Original orbit and wire data for the actual dyadic catalogue
dispatch, allowing a binary conjugation kernel of order dividing three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeBinaryGLCocycle NativeParitySubdirect NativeParityOrthogonalGraph
open NativePauliEvenToUnary NativePauliTransitiveCore
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierAlternating
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeFiniteFourthMomentAlmostSimple (sporadicProjectiveOrderBound titsProjectiveOrderBound)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The perfect image descends through the abelian conjugation kernel
and belongs to the original normal subgroup. -/
theorem perfect_image_le_normal_of_ker_dvd_three
    {A Q : Type*} [Group A] [Group.IsPerfect A] [Group Q] [Finite Q]
    (N : Subgroup Q) [N.Normal] [Group.IsSolvable (Outer N)]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3) (f : A →* Q) :
    f.range ≤ N := by
  let action : Q →* MulAut N := MulAut.conjNormal
  let C := action.ker
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic C := isCyclic_of_card_dvd_prime hC
  let : IsMulCommutative C := IsCyclic.isMulCommutative
  let π := QuotientGroup.mk' N
  let u := π.comp f
  have hLift (a : A) : ∃ c : C, u a = π c.val := by
    obtain ⟨n,hn⟩ := perfect_action_inner (action.comp f) a
    have hEq : action n.val = MulAut.conj n := by
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      simp only [action,MulAut.conjNormal_apply,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_inv]
    let y := n.val⁻¹ * f a
    have hy : y ∈ C := by
      change action (n.val⁻¹ * f a) = 1
      rw [map_mul,map_inv,hEq,show action (f a) = MulAut.conj n from hn,inv_mul_cancel]
    have hN : π n.val = 1 := (QuotientGroup.eq_one_iff (N := N) n.val).mpr n.property
    exact ⟨⟨y,hy⟩,by
      change π (f a) = π (n.val⁻¹ * f a)
      rw [map_mul,map_inv,hN,inv_one,one_mul]⟩
  let : Group.IsPerfect u.range := Group.IsPerfect.range u
  let : IsMulCommutative u.range := IsMulCommutative.of_comm (by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    obtain ⟨x,hx⟩ := hLift a
    obtain ⟨y,hy⟩ := hLift b
    apply Subtype.ext
    change u a * u b = u b * u a
    rw [hx,hy,← map_mul,← map_mul]
    exact congrArg π (congrArg Subtype.val
      ((isMulCommutative_iff.mp (show IsMulCommutative C from inferInstance)) x y)))
  rintro _ ⟨a,rfl⟩
  have hu : u a = 1 := congrArg Subtype.val (show u.rangeRestrict a = 1 from
    Group.IsPerfect.subsingleton_of_isMulCommutative.elim _ _)
  exact (QuotientGroup.eq_one_iff (N := N) (f a)).mp hu

/-- Small conjugation kernel preserves the entire two-part relevant to
the literal wire permutation subgroup. -/
theorem dvd_aut_of_coprime_ker {Q : Type*} [Group Q] [Finite Q]
    (N : Subgroup Q) [N.Normal] {k : ℕ}
    (hC : Nat.Coprime k (Nat.card (MulAut.conjNormal (H := N)).ker))
    (hk : k ∣ Nat.card Q) : k ∣ Nat.card (MulAut N) := by
  let f : Q →* MulAut N := MulAut.conjNormal
  rw [← Subgroup.card_ker_mul_card_range f] at hk
  exact (hC.dvd_of_dvd_mul_left hk).trans
    (Subgroup.card_dvd_of_injective f.range.subtype f.range.subtype_injective)

/-- An actual faithful wire action embeds its alternating subgroup
into the normal core when the outer group is solvable. -/
theorem rank_three_wire_alt_of_small_ker {Q : Type*} [Group Q] [Finite Q]
    {wires : ℕ} (hd : 5 ≤ wires) (W : Equiv.Perm (Fin wires) →* Q)
    (hW : Function.Injective W) (N : Subgroup Q) [N.Normal] [Group.IsSolvable (Outer N)]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3) :
    ∃ x : alternatingGroup (Fin wires) →* N, Function.Injective x := by
  let Alt := alternatingGroup (Fin wires)
  let : Group.IsPerfect Alt := ⟨commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; omega)⟩
  let a := W.comp Alt.subtype
  have h := perfect_image_le_normal_of_ker_dvd_three N hC a
  exact ⟨a.codRestrict N (fun x => h ⟨x,rfl⟩),
    fun x y he => Alt.subtype_injective (hW (congrArg Subtype.val he))⟩

/-- The alternating physical wire group embeds in the normal core
as soon as its outer group is solvable. -/
theorem canonical_rank_three_wire_alt_of_small_ker
    (G : GateLibrary) {d : ℕ} (hd : 4 ≤ d) {e : Bit}
    (hP : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (s : System (Label d) (parityLabels (d+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (d+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (d+1) e hP) hn))
    [N.Normal] [Group.IsSolvable (Outer N)]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3) :
    ∃ x : alternatingGroup (Fin (d+1)) →* N, Function.Injective x :=
  rank_three_wire_alt_of_small_ker (by omega) (canonicalRankThreeWireAction G hP s hn)
    (canonicalRankThreeWireAction_injective G hd hP s hn) N hC

/-- The physical wire group is available in the required form even
if a scalar kernel of order three is present. -/
theorem canonical_dyadic_odd_model_excluded
    (G : GateLibrary) {k : ℕ} (hd : 994 < k+1) {ε : Bool} {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)) [N.Normal]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2) : ¬ LieModel N t n p f := by
  let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn
  let W := canonicalRankThreeWireAction G hP s hn
  have hW : Function.Injective W := canonicalRankThreeWireAction_injective G (by omega) hP s hn
  have altIn (hSolv : Group.IsSolvable (Outer N)) :
      ∃ φ : alternatingGroup (Fin (k+2)) →* N, Function.Injective φ := by
    let : Group.IsSolvable (Outer N) := hSolv
    exact canonical_rank_three_wire_alt_of_small_ker G (by omega : 4 ≤ k+1) hP s hn N hC
  have hWire := Subgroup.card_dvd_of_injective W hW
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := Fin (k+2)),Fintype.card_fin] at hWire
  have h16Q := (by decide : 16 ∣ (6 : ℕ).factorial).trans
    ((Nat.factorial_dvd_factorial (by omega : 6 ≤ k+2)).trans hWire)
  have h16Aut := dvd_aut_of_coprime_ker N ((by decide : Nat.Coprime 16 3).of_dvd_right hC) h16Q
  exact no_rank_three_odd_model_of_wire_order hd (card_normal_subgroup_dvd_ambient_sp
    (by omega) hA hO N) altIn h16Aut hp2

private theorem add_three_le_two_pow {a : ℕ} (ha : 4 ≤ a) : a+3 ≤ 2^a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction b with
  | zero => decide
  | succ b ih =>
      rw [show 4+b.succ = (4+b)+1 by omega,pow_succ]
      omega

/-- The smallest possible prime in the singular orbit is not primitive
when the half-rank is dyadic. -/
theorem dyadic_singular_primitive_ge {d a q : ℕ} (hd : 16 ≤ d) (hPow : d = 2^a)
    {ε : Bool} (hq : IsPrimitivePrimeDivisor q (if ε then 2*(d-1) else d-1)) :
    4*d-3 ≤ q := by
  let p := if ε then 2*(d-1) else d-1
  change IsPrimitivePrimeDivisor q p at hq
  have hp : 0 < p := by dsimp only [p]; cases ε <;> simp <;> omega
  let : Fact q.Prime := ⟨hq.prime⟩
  have hq2 := hq.ne_two hp
  have hOdd := hq.prime.odd_of_ne_two hq2
  have htwo : 2 ∣ q-1 := by
    obtain ⟨b,hb⟩ := hOdd
    exact ⟨b,by omega⟩
  have hcast : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq.prime Nat.prime_two).mp hdiv)
  have hdiv := ZMod.orderOf_dvd_card_sub_one hcast
  rw [primitive_binary_order hp hq] at hdiv
  have hapos : a ≠ 0 := by intro h; simp [h] at hPow; omega
  have hEven : Even d := by
    rw [hPow,show a = (a-1)+1 by omega,pow_succ]
    exact ⟨2^(a-1),by omega⟩
  have hdOdd : Odd (d-1) := by
    obtain ⟨b,hb⟩ := hEven
    exact ⟨b-1,by omega⟩
  have hDiv2 : 2*(d-1) ∣ q-1 := by
    cases ε
    · change d-1 ∣ q-1 at hdiv
      have hc : Nat.Coprime 2 (d-1) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr hdOdd.not_two_dvd_nat
      exact hc.mul_dvd_of_dvd_of_dvd htwo hdiv
    · exact hdiv
  obtain ⟨b,hb⟩ := hDiv2
  have hq2' := hq.prime.two_le
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb; omega
  have hb1 : b ≠ 1 := by
    intro h
    rw [h,mul_one] at hb
    have hqe : q = 2*d-1 := by omega
    have hA : a+1 < p := by
      have h4 : 4 ≤ a := by
        by_contra! h
        interval_cases a <;> norm_num at hPow <;> omega
      have ha := add_three_le_two_pow h4
      rw [← hPow] at ha
      dsimp only [p]
      cases ε <;> simp <;> omega
    have hqD : q ∣ 2^(a+1)-1 := by rw [hqe,hPow,pow_succ,Nat.mul_comm 2]
    exact (hq.2.2 (a+1) (by omega) hA) hqD
  have hb2 : 2 ≤ b := by omega
  have hle := Nat.mul_le_mul_left (2*(d-1)) hb2
  omega

/-- The actual singular orbit produces a prime too large for
alternating models of either sign. -/
theorem dyadic_orbit_large_prime {d a : ℕ} (hd : 16 ≤ d) (hPow : d = 2^a)
    {ε : Bool} (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) :
    ∃ q : ℕ, q.Prime ∧ 4*d-3 ≤ q ∧ q ∣ Nat.card Q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  have hStd : IsStdSpace ε A (d-1+1) := by rwa [show d-1+1=d by omega]
  obtain ⟨q,hq,hQ⟩ := exists_primitive_divisor_of_singular_transitive (by omega : 4 ≤ d-1)
    (by omega : d-1 ≠ 6) hStd Q.subtype
    (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x)
    (fun x y hx hy hAx hAy => hT x y hx hy (hAx.trans hAy.symm))
    (MonoidHom.id Q) Function.injective_id
  exact ⟨q,hq.prime,dyadic_singular_primitive_ge hd hPow hq,hQ⟩

/-- The prime in the actual automorphism order defeats the alternating
degree bound at dyadic width. -/
theorem no_dyadic_alternating_model {N : Type} [Group N] [Finite N]
    {d n q : ℕ} (hd : 16 ≤ d) (hn : 5 ≤ n) (hq : q.Prime) (hqLarge : 4*d-3 ≤ q)
    (e : N ≃* alternatingGroup (Fin n))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : q ∣ Nat.card (MulAut N)) : False := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  have hOuter : Nat.card (Outer N) ≤ 4 := by
    by_cases h : n = 6
    · subst n
      exact DegreeSix.outer_card_le_four_of_equiv e
    · exact (Nat.le_of_dvd (by decide : 0 < 2)
        (outer_card_dvd_two_of_equiv_outside_six (by omega) e)).trans (by decide)
  have hqN := outer_prime_in_group hq
    (fun h => (Nat.le_of_dvd Nat.card_pos h).not_gt (by omega)) hAut
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcardN : Nat.card N = n.factorial/2 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  rw [hcardN] at hqN hSp
  have hqle : q ≤ n := (hq.dvd_factorial).mp
    (hqN.trans (Nat.div_dvd_of_dvd (Nat.prime_two.dvd_factorial.mpr (by omega))))
  have hsmall := alternating_degree_lt_dyadic_threshold hd hSp (by omega)
  omega

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
