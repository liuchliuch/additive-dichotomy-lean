import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeisFixed
import AdditiveDichotomyRebuild.NativeCubicHeisenbergInvariantTensor

/-! Apply the cubic Heisenberg dimension bound to the actual lifted
Eichler operators of two orthogonal hyperbolic directions. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.SignalizerFunctorTheorem.NonLocal.Orth
open NativeFiniteFourthMomentOddOrthogonalWeights NativeCubicHeisenbergMovedWeights
open NativeFiniteFourthMomentEvenOrthogonalWeights
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V E M : Type} [Field K] [Fintype K] [CharP K 3]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group E] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {Q : QuadraticForm K V}

/-- The actual signed representation has two full nontrivial central
weights, independently of the action in the central fixed space. -/
theorem orthogonal_heis_moved_finrank
    (hQ : (polarBilin Q).Nondegenerate)
    (P L : HypPair Q) (hPL : P.Orth L)
    (hW : (polarBilin (Q.restrict (tail P L))).Nondegenerate)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hpC : Nat.Coprime 3 (Nat.card π.ker))
    (σ : Representation ℂ E M) (hDetect : ∀ x : E, x^3 = 1 → σ x = 1 → x = 1)
    (A : M → M) (hA : Function.Injective A) (hA₀ : A 0 = 0)
    (hAs : ∀ c v, A (c • v) = starRingEnd ℂ c • A v)
    (hAe : ∀ g v, A (σ g v) = σ g (A v)) :
    2*Nat.card (tail P L) +
      finrank ℂ (centerFixedSpace (longCenter π hπ hC Nat.prime_three hpC P L hPL) σ) ≤
      finrank ℂ M := by
  let W := tail P L
  let R := Q.restrict W
  let Z := longCenter π hπ hC Nat.prime_three hpC P L hPL
  let X := tailPoint π hπ hC Nat.prime_three hpC P W inf_le_left
  let Y := tailPoint π hπ hC Nat.prime_three hpC L W inf_le_right
  let b (x y : W) := polar R x y
  letI : Finite W := Module.finite_of_finite K
  have hb₀ {v : W} (hv : v ≠ 0) : ∃ x : W, b x v ≠ 0 := by
    by_contra! h
    exact hv (hW.1 v (fun x => by
      change polar R v x=0
      rw [polar_comm]
      exact h x))
  have hb ⦃y y' : W⦄ (h : y ≠ y') (t : K) : ∃ x : W, b x y - b x y' = t := by
    obtain ⟨x,hx⟩ := hb₀ (sub_ne_zero.mpr h)
    refine ⟨(t*(b x (y-y'))⁻¹) • x,?_⟩
    change polar R _ y-polar R _ y'=t
    rw [← polar_sub_right,polar_smul_left_eq]
    change t*(b x (y-y'))⁻¹*b x (y-y') = t
    rw [mul_assoc,inv_mul_cancel₀ hx,mul_one]
  have hZX (z : Multiplicative K) (x : Multiplicative W) : Commute (Z z) (X x) :=
    (longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL z.toAdd x.toAdd).1
  have hZY (z : Multiplicative K) (x : Multiplicative W) : Commute (Z z) (Y x) :=
    (longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL z.toAdd x.toAdd).2
  have hXY (x y : W) : (Y (Multiplicative.ofAdd y))⁻¹ * X (Multiplicative.ofAdd x) *
      Y (Multiplicative.ofAdd y) = Z (Multiplicative.ofAdd (b x y)) * X (Multiplicative.ofAdd x) := by
    have h := tailPoint_commutator π hπ hC Nat.prime_three hpC P L hPL x y
    change ⁅(Y (Multiplicative.ofAdd y))⁻¹,X (Multiplicative.ofAdd x)⁆ =
      Z (Multiplicative.ofAdd (b x y)) at h
    rw [commutatorElement_def,inv_inv] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hz : σ (Z (Multiplicative.ofAdd 1)) ≠ 1 := by
    intro h
    have he : Z (Multiplicative.ofAdd 1) = 1 :=
      hDetect _ (longCenter_spec π hπ hC Nat.prime_three hpC P L hPL 1).2 h
    let v : P.perp := ⟨L.e,HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩⟩
    have hZ := (orthogonalPointLift_spec P π hπ hC Nat.prime_three hpC v).1
    have hZ' : orthogonalPointLift P π hπ hC Nat.prime_three hpC (Multiplicative.ofAdd v) =
      Z (Multiplicative.ofAdd 1) := by
      change _ = orthogonalPointLift P π hπ hC Nat.prime_three hpC (Multiplicative.ofAdd ((1:K) • v))
      rw [one_smul]
    rw [hZ',he,π.map_one,← (pointRoot P).map_one] at hZ
    exact L.e_ne_zero
      (congrArg (fun z : Multiplicative P.perp => z.toAdd.val) ((pointRoot_injective hQ P) hZ).symm)
  have hMoved := cubic_heisenberg_moved_finrank σ Z X Y b hb hZX hZY hXY hz A hA hA₀ hAs hAe
  let D := σ (Z (Multiplicative.ofAdd 1)) - 1
  have hFixed : centerFixedSpace Z σ ≤ LinearMap.ker D := by
    intro v hv
    rw [LinearMap.mem_ker]
    change σ (Z (Multiplicative.ofAdd 1)) v-v=0
    exact sub_eq_zero.mpr (hv _)
  calc
    2*Nat.card W+finrank ℂ (centerFixedSpace Z σ) ≤
        finrank ℂ (LinearMap.range D)+finrank ℂ (LinearMap.ker D) :=
      Nat.add_le_add hMoved (Submodule.finrank_mono hFixed)
    _ = finrank ℂ M := D.finrank_range_add_finrank_ker

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis
