import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualSUNatural
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeConjugationKernel
import CFSG.Adapters.LieModelSimple
import CFSG.Open.StatedSUFieldChange

/-! Prime-width actual even PSU recognition uses only the large orbit
prime in the automorphism image; the ambient kernel may have order three. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeParitySubdirect NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore (primitive_binary_order)
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial CFSG.Assembly.LowTwoRank
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds CFSG.Timmesfeld

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A primitive prime from the actual nonsingular orbit survives any
conjugation kernel of order dividing three. -/
theorem primitive_nonsingular_period_dvd_actual_aut
    {k : ℕ} (hk : 4 ≤ k) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (Q : Subgroup (HyperbolicLinear (k+1))) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {r : ℕ} (hr : IsPrimitivePrimeDivisor r (if ε then k+1 else 2*(k+1))) :
    r ∣ Nat.card (MulAut N) := by
  classical
  let : Finite (HyperbolicSpace (k+1)) := Module.finite_of_finite (ZMod 2)
  let : Finite Q := Finite.of_injective (fun g : Q => (g.val : HyperbolicSpace (k+1) → HyperbolicSpace (k+1)))
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let : Fintype Q := Fintype.ofFinite Q
  have hpres (g : Q) (v : HyperbolicSpace (k+1)) : A (g.val v) = A v :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) v
  have htrans (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hAut := sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres htrans
  have hk' : 0 < (if ε then k+1 else 2*(k+1)) := by cases ε <;> simp <;> omega
  let : Fact r.Prime := ⟨hr.prime⟩
  have hperiod := ZMod.orderOf_dvd_card_sub_one (Bang.two_ne_zero_zmod (hr.ne_two hk'))
  rw [primitive_binary_order hk' hr] at hperiod
  have hrle := Nat.le_of_dvd (by have := hr.prime.two_le; omega : 0 < r-1) hperiod
  have hr3 : 3 < r := by cases ε <;> simp at hrle <;> omega
  apply prime_dvd_conjugation_order_of_kernel_card_dvd_three N hC hr.prime hr3
  cases ε
  · have hr' : IsPrimitivePrimeDivisor r (2*(k+1)) := hr
    exact ((hr'.dvd_add_one_iff (by omega) (k+1)).mpr
      ⟨dvd_rfl,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩).trans (by simpa using hAut)
  · have hr' : IsPrimitivePrimeDivisor r (k+1) := hr
    exact hr'.dvd.trans (by simpa using hAut)

/-- An actual even projective unitary normal subgroup in the prime-rank
quadratic action supplies the natural model over the caller's fixed four field. -/
theorem rank_three_prime_natural_unitary_of_small_conjugation_kernel
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {k : ℕ} (hk : 6 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (Q : Subgroup (HyperbolicLinear (k+1))) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) :
    ε = false ∧ NaturalUnitaryCore K (k+1) Q := by
  have hper (r : ℕ) (hr : IsPrimitivePrimeDivisor r (if ε then k+1 else 2*(k+1))) :=
    primitive_nonsingular_period_dvd_actual_aut (by omega) A hA Q hO hT N hC hr
  obtain ⟨he,rfl,rfl⟩ := rank_three_even_unitary_socle_parameters_of_primitive
    (by omega) hp A hA Q hO N hper hmodel
  have h3 : ¬3 ∣ k+1 := fun h => by
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  let : IsSimpleGroup N := hmodel.isSimpleGroup_of_mem_classicalTags (by decide)
  let : Nontrivial N := IsSimpleGroup.toNontrivial
  obtain ⟨-,F,hField,hFinite,hF,⟨e⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFinite
  let : Fintype F := Fintype.ofFinite F
  let φ : F ≃+* K := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,hF,hK]
    decide)
  let E := e.trans (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv φ (k+1) 2)
  have hV : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  exact ⟨he,naturalUnitaryCore_of_minimal_binary_psu
    (Nat.card_eq_fintype_card.trans hK) (by omega) h3 hV Q N E⟩

/-- The original physical width action gives the even PSU alternative
from any irreducible normal PSU candidate. The kernel bound is derived
from the original wire permutation. -/
theorem canonical_prime_rank_three_alternatives_of_even_psu_noFaith
    {K : Type} [Field K] [Fintype K] [CharP K 2] (hK : Fintype.card K = 4)
    {k : ℕ} (hk : 6 ≤ k) (hp : (k+1).Prime) {ε : Bool} {e : Bit}
    (G : GateLibrary)
    (hP : ∀ g : widthGroup G (k+1+1), PreservesPhysicalParity (g.val.val : QubitMatrix (k+1+1)))
    (s : System (Label (k+1)) (parityLabels (k+1+1) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+1+1) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1)) :
    let Q := canonicalLabelQuotient s (parityWidthRepresentation G (k+1+1) e hP) hn
    Q ≤ TauCeti.QuadraticMap.orthogonalGroup A →
    (∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) →
    ∀ (N : Subgroup Q) [N.Normal],
      Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype) →
      ∀ {n f : ℕ}, LieModel N .PSU n 2 f → ε = false ∧ RankThreeAlternatives K A (k+1) Q := by
  intro Q hO hT N _ hI n f hmodel
  have hC := (canonical_conjugation_kernel_card_dvd_three (by omega : 2 < k+1) G hP s hn N hI).1
  obtain ⟨he,hNat⟩ := rank_three_prime_natural_unitary_of_small_conjugation_kernel
    hK hk hp A hA Q hO hT N hC hmodel
  exact ⟨he,Or.inr (Or.inr (Or.inl hNat))⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
