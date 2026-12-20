import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualSUNatural
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSingularDivisor
import CFSG.Adapters.LieModelSimple
import CFSG.Open.StatedSUFieldChange

/-! At dyadic rank, recognize the model of an actual even projective
unitary normal subgroup of the split binary Pauli label action. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap
open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.Timmesfeld

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The dyadic-width model supplier uses the same four-element field as
the paired V4 endpoint. Ambient conjugation may have a kernel. -/
theorem dyadic_natural_unitary_of_fixed_parameters
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ a : ℕ, d = 2^a)
    (Q : Subgroup (HyperbolicLinear d)) (N : Subgroup Q) [N.Normal] [Nontrivial N]
    (hmodel : LieModel N .PSU d 2 1) : NaturalUnitaryCore K d Q := by
  obtain ⟨-,F,hField,hFinite,hF,⟨E⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFinite
  let : Fintype F := Fintype.ofFinite F
  let φ : F ≃+* K := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,hF,hK]
    decide)
  let e := E.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv φ d 2)
  have h3 : ¬ 3 ∣ d := by
    obtain ⟨a,rfl⟩ := hPow
    intro h
    have he := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three Nat.prime_two h
    omega
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  exact naturalUnitaryCore_of_minimal_binary_psu (Nat.card_eq_fintype_card.trans hK)
    (by omega) h3 hV Q N e

/-- The dyadic split rank-three action and surviving even PSU candidate
produce a natural unitary core on the original binary labels if the
two orbit primes survive in the conjugation image. -/
theorem dyadic_natural_unitary_of_actual_model
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ a : ℕ, d = 2^a)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Nontrivial N]
    (hperiod : ∀ r, (IsPrimitivePrimeDivisor r d ∨ IsPrimitivePrimeDivisor r (2*(d-1))) →
      r ∣ Nat.card Q → r ∣ Nat.card (MulAut N))
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) : NaturalUnitaryCore K d Q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  have hpres (g : Q) (x : HyperbolicSpace d) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hdEq : d-1+1 = d := by omega
  have hStd : IsStdSpace true A (d-1+1) := by rwa [hdEq]
  have hS := preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hStd
    Q.subtype hpres (fun x y hx hy hax hay => hT x y hx hy (hax.trans hay.symm))
  simp only [ite_true] at hS
  have hNS := sign_factor_dvd_card_of_nonsingular_transitive hStd Q.subtype hpres
    (fun x y hx hy => hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm))
  simp only [ite_true,hdEq] at hNS
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(d-1)) (by omega) (by omega)
  have hrplus := (hr.dvd_add_one_iff (by omega) (d-1)).mpr
    ⟨dvd_rfl, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by omega)
  have hrQ := hperiod r (Or.inr hr) (hrplus.trans hS)
  have hqQ := hperiod q (Or.inl hq) (hq.dvd.trans hNS)
  let B := polarBilin A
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
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hnd : B.Nondegenerate := by
    obtain ⟨e,he⟩ := hA
    exact (isometry_plus_facts e he).2.2
  obtain ⟨EJ⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hAlt hnd hdim
  let j := (Subgroup.inclusion hle).comp N.subtype
  have hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
    rw [← Nat.card_congr EJ.toEquiv]
    exact Subgroup.card_dvd_of_injective j ((Subgroup.inclusion_injective hle).comp N.subtype_injective)
  obtain ⟨-,hf,hn,hsmall⟩ := hmodel.admissible
  obtain ⟨rfl,rfl⟩ := even_unitary_parameters_of_split_dyadic_periods hd hPow hn hf
    hmodel (fun h => hsmall (Prod.ext h.1 h.2)) hSp hr hrQ hq hqQ
  exact dyadic_natural_unitary_of_fixed_parameters hK hd hPow Q N hmodel

/-- On the original paired endpoint, an even projective unitary candidate
supplies the natural unitary clause over the endpoint's fixed field. -/
theorem dyadic_rank_three_alternatives_of_even_psu
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {d : ℕ} (hd : 16 ≤ d) (hPow : ∃ a : ℕ, d = 2^a)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Nontrivial N]
    (hfaith : Function.Injective (MulAut.conjNormal : Q →* MulAut N))
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) :
    RankThreeAlternatives K A d Q :=
  Or.inr (Or.inr (Or.inl (dyadic_natural_unitary_of_actual_model hK hd hPow A hA Q hO hT N
    (fun _ _ h => h.trans (Subgroup.card_dvd_of_injective _ hfaith)) hmodel)))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
