import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicSUNatural
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreNearSinger
import AdditiveDichotomyRebuild.NativeCharacteristicPCore
import CFSG.Adapters.LieModelSimple

/-! Use the two actual orbit periods to detect the even unitary
parameters even when ambient conjugation has a nontrivial kernel. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap Representation
open NativeBinaryGLCocycle NativeParitySubdirect NativeCharacteristicPCore
open NativeBinaryQuadraticLevels
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds CFSG.Timmesfeld

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem commute_conjNormal_ker {G : Type} [Group G] {N : Subgroup G} [N.Normal]
    (x : (MulAut.conjNormal : G →* MulAut N).ker) (y : N) :
    Commute x.val y.val := by
  have h := congrArg (fun a : MulAut N => ((a y : N) : G))
    (show MulAut.conjNormal x.val = 1 from x.property)
  rw [MulAut.conjNormal_apply] at h
  change x.val*y.val*x.val⁻¹ = y.val at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem prime_dvd_aut_of_not_dvd_ker {G : Type} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {r : ℕ} (hr : r.Prime) (hrG : r ∣ Nat.card G)
    (h : ¬ r ∣ Nat.card (MulAut.conjNormal : G →* MulAut N).ker) :
    r ∣ Nat.card (MulAut N) := by
  let π : G →* MulAut N := MulAut.conjNormal
  rw [← Subgroup.card_ker_mul_card_range π] at hrG
  exact ((hr.dvd_mul.mp hrG).resolve_left h).trans
    (Subgroup.card_dvd_of_injective π.range.subtype π.range.subtype_injective)

theorem fixed_of_actual_normal_core {d : ℕ} {Q : Subgroup (HyperbolicLinear d)}
    (N : Subgroup Q) [N.Normal] [Nontrivial N] [IsIrreducible (labelRepresentation Q)]
    (x : HyperbolicSpace d) (hx : ∀ n : N, n.val.val x = x) : x = 0 := by
  let W := normalFixedSubrepresentation (labelRepresentation Q) N
  have hW : W = ⊥ := by
    refine (eq_bot_or_eq_top W).resolve_right ?_
    intro ht
    obtain ⟨n,hn⟩ := exists_ne (1 : N)
    apply hn
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    have hy : y ∈ W := by
      rw [ht]
      trivial
    exact (mem_normalFixedSubrepresentation (labelRepresentation Q) N y).mp hy n
  have hm : x ∈ W := hx
  rw [hW] at hm
  exact hm

/-- The two orbit primes survive the conjugation kernel of the actual
even-unitary socle. This supplies the V4 rank-three alternative even
when ambient conjugation is nonfaithful. -/
theorem dyadic_rank_three_alternatives_of_even_psu_actual
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ a : ℕ, d = 2^a)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) :
    RankThreeAlternatives K A d Q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  let : IsSimpleGroup N := hmodel.isSimpleGroup_of_mem_classicalTags (by decide)
  let : Nontrivial N := IsSimpleGroup.toNontrivial
  let φ := Q.subtype.comp N.subtype
  have hφ : Function.Injective φ := Q.subtype_injective.comp N.subtype_injective
  have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hdim' : finrank (ZMod 2) (HyperbolicSpace d) = 2*(d-1)+2 := by omega
  let B := polarBilin A
  have hAlt : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  have hnd : B.Nondegenerate := by
    obtain ⟨e,he⟩ := hA
    exact (isometry_plus_facts e he).2.2
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [B,polarBilin_apply_apply] using hx y)
  let : IsIrreducible (labelRepresentation Q) :=
    irreducible_of_level_transitive hPolar (by omega) (labelRepresentation Q) hT
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt hnd hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  obtain ⟨-,hf,hn,hsmall⟩ := hmodel.admissible
  have h₂ := two_dvd_card_even_psu hn hf hmodel
  let C := (MulAut.conjNormal : Q →* MulAut N).ker
  have hR (r : ℕ) (hr : IsPrimitivePrimeDivisor r (2*(d-1))) (hrQ : r ∣ Nat.card Q) :
      r ∣ Nat.card (MulAut N) := by
    apply prime_dvd_aut_of_not_dvd_ker hr.prime hrQ
    intro hC
    let : Fact r.Prime := ⟨hr.prime⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := C) r hC
    have hx' : orderOf x.val.val = r :=
      (orderOf_injective (Q.subtype.comp C.subtype)
        (Q.subtype_injective.comp C.subtype_injective) x).trans hx
    apply no_normal_simple_commutes_nearSinger (by omega) hr hdim' hx' φ hφ h₂
      (fixed_of_actual_normal_core N)
    exact fun y => (commute_conjNormal_ker x y).map Q.subtype
  have hpres (g : Q) (x : HyperbolicSpace d) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hStd : IsStdSpace true A (d-1+1) := by rwa [show d-1+1=d by omega]
  have hS := preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hStd
    Q.subtype hpres (fun x y hx hy hax hay => hT x y hx hy (hax.trans hay.symm))
  simp only [ite_true] at hS
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(d-1)) (by omega) (by omega)
  have hrplus := (hr.dvd_add_one_iff (by omega) (d-1)).mpr
    ⟨dvd_rfl, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  have hN := dyadic_singular_prime_dvd_psu hd hn hf hmodel
    (fun h => hsmall (Prod.ext h.1 h.2)) hSp hr (hR r hr (hrplus.trans hS))
  let : Fact r.Prime := ⟨hr.prime⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := N) r hN
  have hy' : orderOf (φ y) = r := (orderOf_injective φ hφ y).trans hy
  have hQprime (q : ℕ) (hq : IsPrimitivePrimeDivisor q d) (hqQ : q ∣ Nat.card Q) :
      q ∣ Nat.card (MulAut N) := by
    apply prime_dvd_aut_of_not_dvd_ker hq.prime hqQ
    intro hC
    let : Fact q.Prime := ⟨hq.prime⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := C) q hC
    have hx' : orderOf x.val.val = q := (orderOf_injective (Q.subtype.comp C.subtype)
      (Q.subtype_injective.comp C.subtype_injective) x).trans hx
    have hkd : ¬ d ∣ 2*(d-1) := by
      intro h
      have hh := Nat.dvd_sub (show d ∣ 2*d from dvd_mul_left _ _) h
      have he : 2*d-2*(d-1) = 2 := by omega
      rw [he] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
    apply no_commuting_nearSinger_prime (by omega) hr hq (by omega) hkd hdim' hy' hx'
    exact ((commute_conjNormal_ker x y).map Q.subtype).symm
  exact Or.inr (Or.inr (Or.inl (dyadic_natural_unitary_of_actual_model hK hd hPow A hA Q hO hT N
    (fun q hq h => hq.elim (fun hp => hQprime q hp h) (fun hp => hR q hp h)) hmodel)))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
