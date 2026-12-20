import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddPSL2Degree
import CFSG.LieType.Ree.SuzukiBorelStructure

/-! The scalar commutator of a Suzuki root group has radical of size at
most two in each nontrivial central weight. The computation uses the
literal field automorphism and unipotent coordinates of the CFSG model. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LieType.Ree
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {a : ℕ} {K : Type} [Field K] [Finite K]
variable (hK : Nat.card K = 2 ^ (2 * a + 1))

/-- The unipotent commutator form in the actual Suzuki field. -/
def suzukiBilinear (a : ℕ) (x y : K) : K :=
  x ^ 2 ^ (a + 1) * y + y ^ 2 ^ (a + 1) * x

private def suzukiThetaShift : K →+ K where
  toFun x := x + x ^ 2 ^ (a + 1)
  map_zero' := by simp
  map_add' x y := by
    change x + y + (x + y) ^ 2 ^ (a + 1) = _
    rw [(suzuki_frob_data a hK).2.1]
    ring

private theorem suzukiThetaShift_ker_iff (x : K) :
    x ∈ (suzukiThetaShift hK).ker ↔ x = 0 ∨ x = 1 := by
  obtain ⟨h2, _, hθθ⟩ := suzuki_frob_data a hK
  constructor
  · intro hx
    change x + x ^ 2 ^ (a + 1) = 0 at hx
    have hfix : x ^ 2 ^ (a + 1) = x := by linear_combination hx - x * h2
    have hsq : x ^ 2 = x :=
      (hθθ x).symm.trans ((congrArg (fun z : K => z ^ 2 ^ (a + 1)) hfix).trans hfix)
    rcases mul_eq_zero.mp (show x * (x - 1) = 0 by linear_combination hsq) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · change (0 : K) + 0 ^ 2 ^ (a + 1) = 0
      simp
    · change (1 : K) + 1 ^ 2 ^ (a + 1) = 0
      simpa only [one_pow, one_add_one_eq_two] using h2

private theorem suzukiThetaShift_card_ker :
    Nat.card (suzukiThetaShift hK).ker = 2 := by
  classical
  let e : Bool ≃ (suzukiThetaShift hK).ker := Equiv.ofBijective
    (fun b => if b then ⟨1, (suzukiThetaShift_ker_iff hK 1).mpr (Or.inr rfl)⟩
      else ⟨0, (suzukiThetaShift_ker_iff hK 0).mpr (Or.inl rfl)⟩) (by
      constructor
      · intro b c h
        cases b <;> cases c <;> first | rfl | exfalso
        · exact zero_ne_one (congrArg Subtype.val h)
        · exact one_ne_zero (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        rcases (suzukiThetaShift_ker_iff hK x).mp hx with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩)
  rw [← Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem suzukiThetaShift_card_range :
    2 * Nat.card (suzukiThetaShift hK).range = Nat.card K := by
  simpa only [suzukiThetaShift_card_ker hK] using
    AddSubgroup.card_ker_mul_card_range (suzukiThetaShift hK)

section Character

variable (χ : K → ℂ)
variable (hχadd : ∀ x y, χ (x + y) = χ x * χ y)
variable (hχsq : ∀ x, χ x * χ x = 1) (hχone : χ 1 = -1)

include hχsq in
private theorem chi_value_eq (x : K) : χ x = 1 ∨ χ x = -1 :=
  mul_self_eq_one_iff.mp (hχsq x)

include hχadd hχsq hχone in
private theorem suzukiKernel_scaling_trivial
    (c : K) (hc : ∀ z, χ (c * z) = 1 ↔ χ z = 1) : c = 1 := by
  have hsame (z : K) : χ (c * z) = χ z := by
    rcases chi_value_eq χ hχsq (c * z) with h | h
    · exact h.trans ((hc z).mp h).symm
    · rcases chi_value_eq χ hχsq z with h' | h'
      · exact False.elim ((by norm_num : (-1 : ℂ) ≠ 1)
          (h.symm.trans ((hc z).mpr h')))
      · exact h.trans h'.symm
  by_contra hne
  have hcne : c - 1 ≠ 0 := sub_ne_zero.mpr hne
  let z := (c - 1)⁻¹
  have he : c * z = z + 1 := by
    apply (sub_eq_iff_eq_add').mp
    calc c * z - z = (c - 1) * z := by ring
         _ = 1 := mul_inv_cancel₀ hcne
  have he' := hsame z
  rw [he, hχadd, hχone, mul_neg_one] at he'
  have hz : χ z = 0 := by linear_combination -he' / 2
  have hsq := hχsq z
  rw [hz, zero_mul] at hsq
  exact zero_ne_one hsq

include hχadd hχsq hχone in
private theorem scaledThetaShift_surjective_to_weight_kernel
    (x : Kˣ) (hx : ∀ y, χ (suzukiBilinear a (x : K) y) = 1) :
    ∀ z : K, χ z = 1 → ∃ t : K, (x : K) ^ (2 ^ (a + 1) + 1) *
      (suzukiThetaShift hK t) = z := by
  let μ := (x : K) ^ (2 ^ (a + 1) + 1)
  have hμ : μ ≠ 0 := pow_ne_zero _ x.ne_zero
  have hscale (t : K) : suzukiBilinear a (x : K) ((x : K) * t) =
      μ * suzukiThetaShift hK t := by
    change (x : K) ^ 2 ^ (a + 1) * ((x : K) * t) +
      ((x : K) * t) ^ 2 ^ (a + 1) * (x : K) =
      (x : K) ^ (2 ^ (a + 1) + 1) * (t + t ^ 2 ^ (a + 1))
    rw [mul_pow, pow_succ]
    ring
  let R := (suzukiThetaShift hK).range
  let C := {z : K // χ z = 1}
  let f : R → C := fun z => ⟨μ * z.val, by
    obtain ⟨t, ht⟩ := z.property
    rw [← ht, ← hscale]
    exact hx _⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply mul_left_cancel₀ hμ
    exact congrArg Subtype.val h
  let : CharP K 2 := (suzuki_frobenius_exponents a K hK).1
  have hcard : Nat.card C = Nat.card R := by
    have h₁ := two_mul_card_eq (χ := χ) (by norm_num : (2 : ℂ) ≠ 0) hχadd hχsq hχone
    have h₂ := suzukiThetaShift_card_range hK
    change 2 * Nat.card C = Nat.card K at h₁
    change 2 * Nat.card R = Nat.card K at h₂
    omega
  have hsurj := (hf.bijective_of_nat_card_le hcard.le).surjective
  intro z hz
  obtain ⟨u, hu⟩ := hsurj ⟨z, hz⟩
  obtain ⟨t, ht⟩ := u.property
  refine ⟨t, ?_⟩
  rw [ht]
  exact congrArg Subtype.val hu

include hK hχadd hχsq hχone in
/-- There is at most one nonzero direction in the radical of the
actual Suzuki scalar pairing at a nontrivial central weight. -/
theorem suzuki_weight_radical_nonzero_unique (x y : Kˣ)
    (hx : ∀ t, χ (suzukiBilinear a (x : K) t) = 1)
    (hy : ∀ t, χ (suzukiBilinear a (y : K) t) = 1) :
    x = y := by
  let b := 2 ^ (a + 1) + 1
  let u := (x : K) ^ b
  let v := (y : K) ^ b
  have hu : u ≠ 0 := pow_ne_zero _ x.ne_zero
  have hv : v ≠ 0 := pow_ne_zero _ y.ne_zero
  have hχscaled (w : Kˣ) (hw : ∀ t, χ (suzukiBilinear a (w : K) t) = 1)
      (t : K) : χ ((w : K) ^ b * suzukiThetaShift hK t) = 1 := by
    have hform : (w : K) ^ b * suzukiThetaShift hK t =
        suzukiBilinear a (w : K) ((w : K) * t) := by
      dsimp [b, suzukiThetaShift, suzukiBilinear]
      rw [mul_pow, pow_succ]
      ring
    rw [hform]
    exact hw _
  have hc (z : K) : χ ((v / u) * z) = 1 ↔ χ z = 1 := by
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := scaledThetaShift_surjective_to_weight_kernel hK χ hχadd hχsq hχone
        y hy _ hz
      have h : z = u * suzukiThetaShift hK t := by
        apply mul_left_cancel₀ (show v / u ≠ 0 from div_ne_zero hv hu)
        change (v / u) * z = (v / u) * (u * suzukiThetaShift hK t)
        rw [← mul_assoc, div_mul_cancel₀ _ hu]
        exact ht.symm
      rw [h]
      exact hχscaled x hx t
    · intro hz
      obtain ⟨t, ht⟩ := scaledThetaShift_surjective_to_weight_kernel hK χ hχadd hχsq hχone
        x hx _ hz
      rw [← ht, ← mul_assoc, div_mul_cancel₀ _ hu]
      exact hχscaled y hy t
  have he : v / u = 1 := suzukiKernel_scaling_trivial χ hχadd hχsq hχone (v / u) hc
  have hVU : v = u := by simpa using (div_eq_iff hu).mp he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpow, -⟩ := suzuki_frobenius_exponents a K hK
  apply hpow.injective
  apply Units.ext
  simpa only [show (2 ^ (a + 1) + 1 : ℤ) = (b : ℤ) by simp [b],
    zpow_natCast, Units.val_pow_eq_pow_val] using hVU.symm

include hK hχadd hχsq hχone in
/-- A nontrivial Suzuki weight yields at least q/2 distinct
commutator characters of the quotient of the root group by its center. -/
theorem suzuki_weight_radical_card_le_two :
    Nat.card {x : K // ∀ t, χ (suzukiBilinear a x t) = 1} ≤ 2 := by
  classical
  let R := {x : K // ∀ t, χ (suzukiBilinear a x t) = 1}
  let f : R → Bool := fun x => decide (x.val = 0)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_cases hx : x.val = 0
    · have hy : y.val = 0 := by simpa [f, hx] using h.symm
      exact hx.trans hy.symm
    · have hy : y.val ≠ 0 := by simpa [f, hx] using h.symm
      exact congrArg Units.val (suzuki_weight_radical_nonzero_unique hK χ hχadd hχsq hχone
        (Units.mk0 x.val hx) (Units.mk0 y.val hy) x.property y.property)
  have hc := Nat.card_le_card_of_injective f hi
  simpa using hc

end Character

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
