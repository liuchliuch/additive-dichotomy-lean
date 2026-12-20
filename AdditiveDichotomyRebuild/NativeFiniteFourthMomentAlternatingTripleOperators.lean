import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddAlternatingCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormAntiFixed
import CFSG.Permutation.AlternatingAutomorphism.ThreeCycle

/-! Nonzero symmetric and skew operators attached to each actual
alternating 3-cycle in odd degree. They are equivariant for ambient
conjugation and transform with the two signs under reversal. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv NativeResidualAlmostSimple
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open CFSG.AlternatingAutomorphism
open Representation Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

/-- Two orientations of each three-element support. -/
def AlternatingThreeCycles (n : ℕ) :=
  {x : AltGroup n // (x.val : Perm (Fin n)).IsThreeCycle}

/-- Unoriented supports of the actual 3-cycles. -/
def AlternatingTriples (n : ℕ) := {s : Finset (Fin n) // s.card = 3}

def AlternatingThreeCycles.support (x : AlternatingThreeCycles n) : AlternatingTriples n :=
  ⟨x.val.val.support, x.property.card_support⟩

def AlternatingThreeCycles.reverse (x : AlternatingThreeCycles n) : AlternatingThreeCycles n :=
  ⟨x.val⁻¹, x.property.inv⟩

def AlternatingThreeCycles.conjugate (g : Perm (Fin n)) (x : AlternatingThreeCycles n) :
    AlternatingThreeCycles n :=
  ⟨MulAut.conjNormal (H := AltGroup n) g x.val, isThreeCycle_conj x.property g⟩

theorem AlternatingThreeCycles.same_support
    {x y : AlternatingThreeCycles n} (h : x.support = y.support) :
      y = x ∨ y = x.reverse := by
  have he := eq_or_eq_inv_of_support_eq x.property y.property (congrArg Subtype.val h)
  exact he.imp (fun h => Subtype.ext (Subtype.ext h)) (fun h => Subtype.ext (Subtype.ext h))

theorem AlternatingThreeCycles.exists_conjugate_reverse (hn : 5 ≤ n)
    (x : AlternatingThreeCycles n) :
    ∃ g : AltGroup n, g * x.val * g⁻¹ = x.val⁻¹ :=
  isConj_iff.mp (alternatingGroup.isThreeCycle_isConj (by simpa only [Nat.card_fin] using hn)
    x.property x.property.inv)

variable (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)

abbrev alternatingCycleMatrix (x : AltGroup n) : Mat ι :=
  (ρ (s.lift x)).val

private theorem alternatingCycle_conj (g : G) (x : AlternatingThreeCycles n) :
    conjugationRepresentation (matrixUnitHom ρ) g (alternatingCycleMatrix s ρ x.val) =
      alternatingCycleMatrix s ρ (x.conjugate (s.conjugation g)).val := by
  let u := matrixUnitHom ρ
  change (u g : Mat ι) * (u (s.lift x.val) : Mat ι) * (↑(u g)⁻¹ : Mat ι) =
    (u (s.lift (MulAut.conjNormal (H := AltGroup n) (s.conjugation g) x.val)) : Mat ι)
  rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, s.conjugation_mem]

/-- The operator for the trivial orientation character. -/
def alternatingCyclePlus (x : AlternatingThreeCycles n) : Mat ι :=
  alternatingCycleMatrix s ρ x.val + alternatingCycleMatrix s ρ x.val⁻¹

/-- The operator for the sign orientation character. -/
def alternatingCycleMinus (x : AlternatingThreeCycles n) : Mat ι :=
  alternatingCycleMatrix s ρ x.val - alternatingCycleMatrix s ρ x.val⁻¹

def alternatingCycleTracelessPlus (x : AlternatingThreeCycles n) : TraceZero ι :=
  ⟨alternatingCyclePlus s ρ x -
      (Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)) • (1 : Mat ι), by
    change Matrix.trace (_ - _ • (1 : Mat ι)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]⟩

theorem alternatingCyclePlus_reverse (x : AlternatingThreeCycles n) :
    alternatingCyclePlus s ρ x.reverse = alternatingCyclePlus s ρ x := by
  simp [alternatingCyclePlus, AlternatingThreeCycles.reverse, add_comm]

theorem alternatingCycleMinus_reverse (x : AlternatingThreeCycles n) :
    alternatingCycleMinus s ρ x.reverse = -alternatingCycleMinus s ρ x := by
  simp [alternatingCycleMinus, AlternatingThreeCycles.reverse, neg_sub]

theorem alternatingCyclePlus_conjugate (g : G) (x : AlternatingThreeCycles n) :
    conjugationRepresentation (matrixUnitHom ρ) g (alternatingCyclePlus s ρ x) =
      alternatingCyclePlus s ρ (x.conjugate (s.conjugation g)) := by
  rw [alternatingCyclePlus, map_add, alternatingCycle_conj]
  simpa only [alternatingCyclePlus, AlternatingThreeCycles.reverse, AlternatingThreeCycles.conjugate,
    map_inv] using congrArg (_ + ·) (alternatingCycle_conj s ρ g x.reverse)

theorem alternatingCycleMinus_conjugate (g : G) (x : AlternatingThreeCycles n) :
    conjugationRepresentation (matrixUnitHom ρ) g (alternatingCycleMinus s ρ x) =
      alternatingCycleMinus s ρ (x.conjugate (s.conjugation g)) := by
  rw [alternatingCycleMinus, map_sub, alternatingCycle_conj]
  simpa only [alternatingCycleMinus, AlternatingThreeCycles.reverse, AlternatingThreeCycles.conjugate,
    map_inv] using congrArg (_ - ·) (alternatingCycle_conj s ρ g x.reverse)

private theorem cycle_order (x : AlternatingThreeCycles n) : orderOf x.val = 3 := by
  rw [← orderOf_injective (alternatingGroup (Fin n)).subtype Subtype.val_injective]
  exact x.property.orderOf

private theorem cycle_cube (x : AlternatingThreeCycles n) : x.val ^ 3 = 1 := by
  rw [← cycle_order x, pow_orderOf_eq_one]

private theorem cycle_not_one (x : AlternatingThreeCycles n) : x.val ≠ 1 := fun h =>
  x.property.ne_one (congrArg Subtype.val h)

private theorem cycle_not_inv (x : AlternatingThreeCycles n) : x.val ≠ x.val⁻¹ := by
  intro h
  have h₂ : x.val ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel _
  have hd := orderOf_dvd_of_pow_eq_one h₂
  rw [cycle_order x] at hd
  omega

private theorem cycle_conjugate_to_reverse (hn : 5 ≤ n) (x : AlternatingThreeCycles n) :
    ∃ k : G, x.conjugate (s.conjugation k) = x.reverse := by
  obtain ⟨a, ha⟩ := x.exists_conjugate_reverse hn
  refine ⟨s.lift a, ?_⟩
  apply Subtype.ext
  change MulAut.conjNormal (H := AltGroup n) (s.conjugation (s.lift a)) x.val = x.val⁻¹
  rw [s.conjugation_lift, MulAut.conjNormal_val, MulAut.conj_apply]
  exact ha

/-- The sign operator is genuinely traceless and nonzero. -/
theorem alternatingCycleMinus_trace_zero (hn : 5 ≤ n) (x : AlternatingThreeCycles n) :
    Matrix.trace (alternatingCycleMinus s ρ x) = 0 := by
  obtain ⟨g, hg⟩ := cycle_conjugate_to_reverse s hn x
  have h := alternatingCycleMinus_conjugate s ρ g x
  rw [hg, alternatingCycleMinus_reverse] at h
  have ht := congrArg Matrix.trace h
  change Matrix.trace ((matrixUnitHom ρ g : Mat ι) * alternatingCycleMinus s ρ x *
    (↑(matrixUnitHom ρ g)⁻¹ : Mat ι)) = _ at ht
  rw [Matrix.trace_units_conj, Matrix.trace_neg] at ht
  linear_combination ht / 2

theorem alternatingCycleMinus_ne_zero (hf : Function.Injective ρ) (x : AlternatingThreeCycles n) :
    alternatingCycleMinus s ρ x ≠ 0 := by
  intro h
  apply cycle_not_inv x
  apply s.lift_injective
  apply hf
  apply Subtype.ext
  exact sub_eq_zero.mp h

/-- A scalar symmetric sum would make the skew difference invertible
and similar to its negative, which is impossible in odd degree. -/
theorem alternatingCycleTracelessPlus_ne_zero
    (hn : 5 ≤ n) (hd : Odd (Fintype.card ι)) (hf : Function.Injective ρ)
    (x : AlternatingThreeCycles n) : alternatingCycleTracelessPlus s ρ x ≠ 0 := by
  intro hz
  let u := (matrixUnitHom ρ).comp s.lift
  let P : Mat ι := (u x.val).val
  let Q : Mat ι := (u x.val⁻¹).val
  let c := Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)
  have hPQ : P + Q = c • (1 : Mat ι) := by
    have h := congrArg Subtype.val hz
    change P + Q - c • (1 : Mat ι) = 0 at h
    exact sub_eq_zero.mp h
  have hP₃ : P ^ 3 = 1 := by
    have h := congrArg (fun g => (u g : Mat ι)) (cycle_cube x)
    simpa only [map_pow, Units.val_pow_eq_pow_val, map_one, Units.val_one] using h
  have hQ₂ : Q = P ^ 2 := by
    have he : x.val⁻¹ = x.val ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', cycle_cube x]
    change (u x.val⁻¹ : Mat ι) = (u x.val : Mat ι) ^ 2
    rw [he, map_pow, Units.val_pow_eq_pow_val]
  have hP₁ : P ≠ 1 := by
    intro h
    apply cycle_not_one x
    apply s.lift_injective
    apply hf
    apply Subtype.ext
    have h1 : (ρ (1 : G)).val = (1 : Mat ι) :=
      congrArg (fun M : Matrix.unitaryGroup ι ℂ => M.val) ρ.map_one
    exact h.trans ((congrArg (fun g : G => (ρ g).val) s.lift.map_one).trans h1).symm
  have hc : c = -1 := by
    have h0 : (P + Q + 1) * (P - 1) = 0 := by
      rw [hQ₂]
      calc
        _ = P ^ 3 - 1 := by noncomm_ring
        _ = 0 := by rw [hP₃, sub_self]
    have hsum : c • (1 : Mat ι) + 1 = (c + 1) • (1 : Mat ι) := by
      rw [add_smul, one_smul]
    rw [hPQ, hsum, Matrix.smul_mul, Matrix.one_mul] at h0
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hP₁))
  have hD₂ : (P - Q) ^ 2 = (-3 : ℂ) • (1 : Mat ι) := by
    have h14 : P ^ 4 = P := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hP₃, one_mul]
    have hsum : P + Q = -(1 : Mat ι) := by simpa only [hc, neg_one_smul] using hPQ
    calc
      (P - Q) ^ 2 = P ^ 2 - 2 * P ^ 3 + P ^ 4 := by rw [hQ₂]; noncomm_ring
      _ = (-3 : ℂ) • (1 : Mat ι) := by
        rw [← hQ₂, hP₃, h14]
        calc
          Q - 2 * 1 + P = (P + Q) - (2 : ℕ) • (1 : Mat ι) := by simp [two_nsmul, two_mul]; abel
          _ = _ := by rw [hsum]; module
  have hdet0 : Matrix.det (P - Q) ≠ 0 := by
    intro h
    have hdet := congrArg Matrix.det hD₂
    rw [Matrix.det_pow, h, zero_pow (by decide : (2 : ℕ) ≠ 0), Matrix.det_smul,
      Matrix.det_one, mul_one] at hdet
    exact (pow_ne_zero _ (by norm_num : (-3 : ℂ) ≠ 0)) hdet.symm
  obtain ⟨g, hg⟩ := cycle_conjugate_to_reverse s hn x
  have h := alternatingCycleMinus_conjugate s ρ g x
  rw [hg, alternatingCycleMinus_reverse] at h
  change (matrixUnitHom ρ g : Mat ι) * (P - Q) *
    (↑(matrixUnitHom ρ g)⁻¹ : Mat ι) = -(P - Q) at h
  have he := congrArg Matrix.det h
  rw [Matrix.det_units_conj, Matrix.det_neg, hd.neg_one_pow, neg_one_mul] at he
  apply hdet0
  linear_combination he / 2

/-- The literal symmetric-form adjoint exchanges the oriented cycle
and its inverse. Thus the two operators lie in the actual moment-three
constituents, with the symmetric one made traceless. -/
theorem alternatingCycle_in_form_constituents
    (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (x : AlternatingThreeCycles n) :
    (alternatingCycleTracelessPlus s ρ x).val ∈ formFixedTraceless B ∧
      alternatingCycleMinus s ρ x ∈ formAntiFixed B := by
  let u := matrixUnitHom ρ
  have h (t : AltGroup n) : formAdjoint B (alternatingCycleMatrix s ρ t) =
      alternatingCycleMatrix s ρ t⁻¹ := by
    change formAdjoint B (u (s.lift t) : Mat ι) = (u (s.lift t⁻¹) : Mat ι)
    rw [formAdjoint_representation u B hB, s.lift.map_inv]
  have hp : formAdjoint B (alternatingCyclePlus s ρ x) = alternatingCyclePlus s ρ x := by
    simp only [alternatingCyclePlus, map_add, h, inv_inv, add_comm]
  have hm : formAdjoint B (alternatingCycleMinus s ρ x) = -alternatingCycleMinus s ρ x := by
    simp only [alternatingCycleMinus, map_sub, h, inv_inv, neg_sub]
  refine ⟨(mem_formFixedTraceless _ _).mpr ⟨(alternatingCycleTracelessPlus s ρ x).property, ?_⟩,
    (mem_formAntiFixed _ _).mpr hm⟩
  change formAdjoint B (alternatingCyclePlus s ρ x -
    (Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)) • 1) = _
  rw [map_sub, map_smul, hp, formAdjoint_one]
  rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
