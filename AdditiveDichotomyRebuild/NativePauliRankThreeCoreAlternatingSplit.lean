import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingSocle
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenSymplectic

/-! For split prime rank, the actual orbit order alone excludes an
alternating socle. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NativePauliTransitiveCore
open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierAlternating
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- At prime exponents above three, the split orbit's odd factor has a
prime divisor exceeding four times the exponent. -/
theorem exists_large_prime_divisor_prime_mersenne {d : ℕ} (hp : d.Prime) (hd : 3 < d) :
    ∃ q : ℕ, q.Prime ∧ 4*d < q ∧ q ∣ 2^d-1 := by
  have hlarge : 1 < (2:ℕ)^d-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ d)
    norm_num at h
    omega
  by_contra! h
  have honly {q : ℕ} (hq : q.Prime) (hqd : q ∣ 2^d-1) : q = 2*d+1 := by
    obtain ⟨a,ha⟩ := prime_divisor_mersenne_mul_dvd_sub_one hp (by omega) hq hqd
    have hq2 := hq.two_le
    have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha; omega
    have ha2 : a < 2 := by
      by_contra! hb
      have he := Nat.mul_le_mul_left (2*d) hb
      have hgt : 4*d < q := by omega
      exact h q hq hgt hqd
    have ha1 : a = 1 := by omega
    simp only [ha1,mul_one] at ha
    omega
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2^d-1 ≠ 1)
  have hQ : (2*d+1).Prime := honly hq hqd ▸ hq
  obtain ⟨a,ha⟩ : ∃ a, (2:ℕ)^d-1 = (2*d+1)^a :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) honly⟩
  have h8 : (2 : ZMod 8)^d = 0 := by
    rw [show d = 3+(d-3) by omega,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
  have hs8 : ∀ x : ZMod 8, (2*x+1)^2 = 1 := by decide
  have he : ¬ Even a := by
    rintro ⟨b,hb⟩
    have hcast := congrArg (fun n : ℕ => (n : ZMod 8)) ha
    push_cast [Nat.cast_sub Nat.one_le_two_pow] at hcast
    rw [h8,hb,← two_mul,pow_mul,hs8,one_pow] at hcast
    exact (by decide : ¬ (0 - 1 : ZMod 8) = 1) hcast
  have haOdd := Nat.not_even_iff_odd.mp he
  have hdOdd := hp.odd_of_ne_two (by omega)
  have hd3 : ¬ 3 ∣ d := fun h => ((Nat.dvd_prime hp).mp h).elim (by decide) (by omega)
  have hQ3 : ¬ 3 ∣ 2*d+1 := fun h => ((Nat.dvd_prime hQ).mp h).elim (by decide) (by omega)
  have hmod : (2*d+1) % 3 = 2 := by omega
  have hQcast : ((2*d+1 : ℕ) : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod, hmod]
    decide
  have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) ha
  rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_one,Nat.cast_pow,
    hQcast,show (↑(2:ℕ) : ZMod 3) = -1 by decide,hdOdd.neg_one_pow,haOdd.neg_one_pow] at hcast
  exact (by decide : ¬ (-1 - 1 : ZMod 3) = -1) hcast

/-- A prime divisor of the automorphism order exceeding four times the
rank contradicts the three-part bound in the ambient symplectic group. -/
theorem no_alternating_of_large_prime_aut {N : Type} [Group N] [Finite N]
    {d n q : ℕ} (hd : 4 < d) (hn : 5 ≤ n) (hq : q.Prime) (hqLarge : 4*d < q)
    (e : N ≃* alternatingGroup (Fin n))
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (hAut : q ∣ Nat.card (MulAut N)) : False := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  have houter : Nat.card (Outer N) ≤ 4 := by
    by_cases hsix : n = 6
    · subst n
      exact DegreeSix.outer_card_le_four_of_equiv e
    · exact (Nat.le_of_dvd (by decide : 0 < 2)
        (outer_card_dvd_two_of_equiv_outside_six (by omega) e)).trans (by decide)
  have hdiv := hAut
  rw [← (inner N).card_mul_index] at hdiv
  change q ∣ Nat.card (inner N) * Nat.card (Outer N) at hdiv
  have hqN : q ∣ Nat.card N := by
    rcases hq.dvd_mul.mp hdiv with hi | ho
    · exact hi.trans (Subgroup.card_range_dvd (MulAut.conj : N →* MulAut N))
    · have := Nat.le_of_dvd Nat.card_pos ho
      omega
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcardN : Nat.card N = n.factorial/2 := by
    rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  rw [hcardN] at hqN hSp
  have hqle : q ≤ n := (hq.dvd_factorial).mp
    (hqN.trans (Nat.div_dvd_of_dvd (Nat.prime_two.dvd_factorial.mpr (by omega))))
  have hne := alternating_degree_le_four_half hd hSp (by omega)
  omega

/-- The actual parity quotient excludes each alternating candidate if
the odd factor of its nonsingular orbit has a sufficiently large prime. -/
theorem canonical_rank_three_no_alternating_of_sign_prime
    {k q : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    (hq : q.Prime) (hqLarge : 4*(k+1) < q)
    (hqSign : q ∣ if ε then 2^(k+1)-1 else 2^(k+1)+1)
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N)))
    {n : ℕ} (hn5 : 5 ≤ n) (b : N ≃* alternatingGroup (Fin n)) : False := by
  classical
  let Q := canonicalLabelQuotient s u hn
  let : Fintype Q := Fintype.ofSurjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let B := polarBilin A
  have hpres (g : Q) (x : HyperbolicSpace (k+1)) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hAlt : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := hpres ⟨g,hg⟩
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨EJ⟩ := nonempty_isometryGroup_mulEquiv_statedSp hAlt
    (standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA) hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp (k+1) (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have hNZ (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hsign := sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres hNZ
  exact no_alternating_of_large_prime_aut (by omega) hn5 hq hqLarge b hSp
    (hqSign.trans (hsign.trans (Subgroup.card_dvd_of_injective MulAut.conjNormal hfaith)))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
