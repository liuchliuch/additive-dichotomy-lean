import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalExclusion
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentRootNormalizerIndex
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailCharTwoSign
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailSubspaceCount

/-! A uniform bound on the singular two-plane counts, and the
large-field arithmetic of the corresponding moment obstruction. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis PSUOddHigher
open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.LieType.Universal.Spin
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem singular_plane_expression_le
    (q : ℚ) (hq : 2 ≤ q) {i j k l a : ℕ} (ha : 4 ≤ a)
    (hexp : i+j+k+l = 4*a-4) (s t : ℚ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ((q^i+s)*(q^j-s))*((q^k+t)*(q^l-t))/((q-1)*(q^2-1)) ≤ 64*q^(4*a-7) := by
  have hq₀ : 0 < q := by linarith
  have hPow (n : ℕ) : 1 ≤ q^n := one_le_pow₀ (by linarith)
  have hpos (n : ℕ) (u : ℚ) (hu : u = 1 ∨ u = -1) : 0 ≤ q^n+u := by
    rcases hu with rfl | rfl <;> linarith [hPow n]
  have hle (n : ℕ) (u : ℚ) (hu : u = 1 ∨ u = -1) : q^n+u ≤ 2*q^n := by
    rcases hu with rfl | rfl <;> linarith [hPow n]
  have hneg (u : ℚ) (hu : u = 1 ∨ u = -1) : -u = 1 ∨ -u = -1 := by
    rcases hu with rfl | rfl <;> norm_num
  have hN :
      ((q^i+s)*(q^j-s))*((q^k+t)*(q^l-t)) ≤ 16*q^(4*a-4) := by
    simp only [sub_eq_add_neg]
    calc
      _ ≤ ((2*q^i)*(2*q^j))*((2*q^k)*(2*q^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (hle i s hs) (hle j (-s) (hneg s hs))
            (hpos j (-s) (hneg s hs)) (by positivity)
        · exact mul_le_mul (hle k t ht) (hle l (-t) (hneg t ht))
            (hpos l (-t) (hneg t ht)) (by positivity)
        · exact mul_nonneg (hpos k t ht) (hpos l (-t) (hneg t ht))
        · positivity
      _ = 16*q^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  have hq2 : 2 ≤ q^2 := by nlinarith
  have hD : q^3/4 ≤ (q-1)*(q^2-1) := by
    calc
      _ = (q/2)*(q^2/2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hDpos : 0 < (q-1)*(q^2-1) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hDpos).mpr
  have hp : q^(4*a-4) = q^(4*a-7)*q^3 := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ 16*q^(4*a-4) := hN
    _ = (64*q^(4*a-7))*(q^3/4) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The actual split two-plane incidence has this bound over any finite field. -/
theorem split_singular_plane_count_le {K : Type} [Field K] [Finite K] {a : ℕ} (ha : 4 ≤ a) :
    Nat.card (singularSubspaces (quadPlus a K) 2) ≤ 64*Nat.card K^(4*a-7) := by
  have hK : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcount := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at hcount
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at hcount
  have h := singular_plane_expression_le (Nat.card K : ℚ) (by exact_mod_cast hK) ha
    (show a+(a-1)+(a-1)+(a-2)=4*a-4 by omega) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      64*(Nat.card K : ℚ)^(4*a-7) := by
    rw [hcount]
    simpa only [← sub_eq_add_neg,sub_neg_eq_add] using h
  exact_mod_cast hRat

/-- The actual nonsplit incidence is transported from its anisotropic-tail model. -/
theorem nonsplit_singular_plane_count_le {K : Type} [Field K] [Finite K] {a : ℕ} (ha : 4 ≤ a)
    {b c : K} (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤ 64*Nat.card K^(4*a-7) := by
  let e := minusTailIsometry a K b c
  rw [← card_singularSubspaces_eq e.toLinearEquiv e.map_app 2]
  have hK : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcount := (orthogonal_geometry_tail_singular_subspace_count (K := K) (r := a-1)
    (by omega) (anisotropic_minusTailForm hIrr) (nondegenerate_minusTailForm hIrr) (k := 2) (by omega)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI,finrank_fin_two_fun] at hcount
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega,
    show a-1+2-1 = a by omega,show a-1+2-1-1 = a-1 by omega] at hcount
  have h := singular_plane_expression_le (Nat.card K : ℚ) (by exact_mod_cast hK) ha
    (show (a-1)+a+(a-2)+(a-1)=4*a-4 by omega) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hRat : (Nat.card (singularSubspaces (quadTail (a-1) (minusTailForm K b c)) 2) : ℚ) ≤
      64*(Nat.card K : ℚ)^(4*a-7) := by
    rw [hcount]
    simpa only [← sub_eq_add_neg,sub_neg_eq_add] using h
  exact_mod_cast hRat

private theorem two_pow_gt_linear_6144 {f : ℕ} (hf : 18 ≤ f) : 6144*f < 2^f := by
  obtain ⟨k,rfl⟩ : ∃ k, f = 18+k := ⟨f-18,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 18+(k+1)=18+k+1 by omega,pow_succ]
    omega

/-- The point-radical degree already exceeds the largest possible
constituent compatible with the singular-plane index for large fields. -/
theorem even_orthogonal_degree_contradicts_plane_index
    {a f d I : ℕ} (ha : 4 ≤ a) (hf : 18 ≤ f) (hd : 4 ≤ d)
    (hD : (2^f-1)*(2^f)^(2*a-4) ≤ d)
    (hI : I ≤ (6*f)*(64*(2^f)^(4*a-7)))
    (hM : d*(d-1)-2 ≤ 2*I) : False := by
  let q : ℕ := 2^f
  change (q-1)*q^(2*a-4) ≤ d at hD
  change I ≤ (6*f)*(64*q^(4*a-7)) at hI
  have hq : 2 ≤ q := Nat.one_lt_two_pow (by omega)
  have hl : q^(2*a-3) ≤ 2*d := by
    calc
      _ = q*q^(2*a-4) := by rw [show 2*a-3=2*a-4+1 by omega,pow_succ,mul_comm]
      _ ≤ (2*(q-1))*q^(2*a-4) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((q-1)*q^(2*a-4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : q^(4*a-6) ≤ 4*d^2 := by
    calc
      _ = q^(2*a-3)*q^(2*a-3) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2*d)*(2*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hnd : 2 ≤ d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 3 ≤ d-1 by omega)
    omega
  have hsub : 1 ≤ d := by omega
  have hsquare : d^2 ≤ 2*(d*(d-1)-2) := by
    zify [hsub,hnd]
    have hd' : (4 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hBig : q^(4*a-6) ≤ (6144*f)*q^(4*a-7) := calc
    _ ≤ 4*d^2 := hl₂
    _ ≤ 4*(2*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hsquare
    _ ≤ 4*(2*(2*I)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
    _ ≤ 4*(2*(2*((6*f)*(64*q^(4*a-7))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI))
    _ = _ := by ring
  rw [show 4*a-6=4*a-7+1 by omega,pow_succ,mul_comm (q^(4*a-7)) q] at hBig
  exact (not_le_of_gt (two_pow_gt_linear_6144 hf))
    (Nat.le_of_mul_le_mul_right hBig (by positivity))

/-- The remaining geometric input for a large even field is a nonscalar
average of an actual subgroup and one singular-plane index bound. -/
theorem no_large_even_orthogonal_socle_of_rootNormalizer
    {G ι Z : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Group Z] [Fintype Z]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hf : 18 ≤ f) (hd : 4 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (β : Z →* G) (J : Subgroup G)
    (hIndex : J.index ≤ (6*f)*(64*(2^f)^(4*a-7)))
    (hN : ∀ g ∈ J, ∃ e : Equiv.Perm Z, ∀ z, g*β z*g⁻¹ = β (e z))
    (hAvg : ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False := by
  have ⟨_,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  have hD := degree_lower_even_orthogonal_of_actual_socle ρ hρ A
    (fun _ _ => by omega) hModel
  have hM := fourthMoment_degree_le_rootNormalizer_index ρ (by omega) β J hN hAvg hm
  exact even_orthogonal_degree_contradicts_plane_index ha hf hd hD hIndex hM

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
