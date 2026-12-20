import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryAdjacentActual
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryShearRank

/-! The binary singular-plane count below the threshold needed for
point-radical multiplicity one. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap Module
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
  (orthogonal_geometry_plus_point_family_orbit)
open CFSG.Timmesfeld.ClassicalOrders

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private theorem binary_singular_plane_expression_le
    {i j k l a : ℕ} (ha : 8 ≤ a)
    (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k) (hl : 5 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    (((2:ℚ)^i-1)*(2^j+1))*((2^k-1)*(2^l+1))/((2-1)*(2^2-1)) ≤ 3*2^(4*a-7) := by
  have hpow (n : ℕ) (hn : 5 ≤ n) : (32:ℚ) ≤ 2^n :=
    (by norm_num : (32:ℚ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num) hn)
  have hplus (n : ℕ) (hn : 5 ≤ n) : (2:ℚ)^n+1 ≤ (33/32 : ℚ)*2^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 5 ≤ n) : 0 ≤ (2:ℚ)^n-1 := by linarith [hpow n hn]
  have hN : (((2:ℚ)^i-1)*(2^j+1))*((2^k-1)*(2^l+1)) ≤
      (1089/1024 : ℚ)*2^(4*a-4) := by
    calc
      _ ≤ (2^i*((33/32 : ℚ)*2^j))*(2^k*((33/32 : ℚ)*2^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) (hplus j hj) (by positivity) (by positivity)
        · exact mul_le_mul (by linarith) (hplus l hl) (by positivity) (by positivity)
        · exact mul_nonneg (hminus k hk) (by positivity)
        · positivity
      _ = (1089/1024 : ℚ)*2^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  apply (div_le_iff₀ (by norm_num : (0:ℚ) < (2-1)*(2^2-1))).mpr
  have hP : (2:ℚ)^(4*a-4) = 8*2^(4*a-7) := by
    rw [show 4*a-4 = 3+(4*a-7) by omega,pow_add]
    norm_num
  calc
    _ ≤ (1089/1024 : ℚ)*2^(4*a-4) := hN
    _ = (1089/128 : ℚ)*2^(4*a-7) := by rw [hP]; ring
    _ ≤ 9*2^(4*a-7) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The split singular-plane count is at most three times of its leading power. -/
theorem split_binary_singular_plane_count {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 8 ≤ a) (hK : Nat.card K = 2) :
    Nat.card (singularSubspaces (quadPlus a K) 2) ≤ 3*2^(4*a-7) := by
  have h := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      3*(2:ℚ)^(4*a-7) := by
    rw [h,hK]
    exact binary_singular_plane_expression_le ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact_mod_cast hRat

/-- The nonsplit count has the same uniform leading-power estimate. -/
theorem nonsplit_binary_singular_plane_count {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 8 ≤ a) (hK : Nat.card K = 2) {b c : K}
    (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤ 3*2^(4*a-7) := by
  let e := minusTailIsometry a K b c
  rw [← card_singularSubspaces_eq e.toLinearEquiv e.map_app 2]
  have h := (orthogonal_geometry_tail_singular_subspace_count (K := K) (r := a-1)
    (by omega) (anisotropic_minusTailForm hIrr) (nondegenerate_minusTailForm hIrr) (k := 2) (by omega)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI,finrank_fin_two_fun] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega,
    show a-1+2-1 = a by omega,show a-1+2-1-1 = a-1 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadTail (a-1) (minusTailForm K b c)) 2) : ℚ) ≤
      3*(2:ℚ)^(4*a-7) := by
    rw [h,hK]
    exact binary_singular_plane_expression_le ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact_mod_cast hRat

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The sharp two-plane estimate in the actual binary projective group. -/
theorem binary_even_orthogonal_scaled_plane_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} {split : Bool}
    (ha : 8 ≤ a) (hd : 3 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 1)
    (hOdd : Odd (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Fintype.card ι*(Fintype.card ι-1)-2 ≤ 6*2^(4*a-7) := by
  let S := A.simpleSubgroup
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  cases split
  · have hWitness := hStd
    obtain ⟨_,K,_,_,hK,b,c,hIrr,⟨w⟩⟩ := hWitness
    have ha1 : 1 ≤ a := by omega
    have hK2 : Nat.card K = 2 := by simpa using hK
    let Q := coordinateQuadMinus a K ha1 b c
    let I := coordinateMinusIsometry a K ha1 b c
    let P (i : Fin (a-1)) := isometricHypPair I (minusPair K b c i)
    have hP (i j : Fin (a-1)) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      isometricHypPair_orth I (minusPair_orth (fun h => hij (congrArg Fin.val h)))
    have hW := coordinate_model_witness_minus hStd K hK b c hIrr w
    letI : CharP K 2 := ringChar.of_eq hW.1
    have hGeom : matrixProjectiveImage Q = ⊤ := by
      rw [show Q = coordinateQuadMinus a K ha1 b c from rfl,
        ← ((orthogonal_geometry_model_stabilizer_preserving_image S .POmegaMinus
          (.inr (.inr rfl)) a 2 1 hStd) ha1 K hK b c hIrr w).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant S .POmegaMinus
        (.inr rfl) a 2 1 hStd) ha1 K hK b c hIrr).2
    have hCount := nonsplit_binary_singular_plane_count ha hK2 hIrr
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    have hi := (evenOrthogonal_semilinear_plane_moment_bounds hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0:ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0:ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1:ℕ) ≠ 2)) hW.2.2.2.1 hGeom
      ρ hρ A (coordinateMinusWitnessEquiv K ha1 b c w) hd hOdd hm).1
    exact hi.trans (by simpa only [← mul_assoc,show 2*3=6 by decide] using Nat.mul_le_mul_left 2 hCount)
  · have hWitness := hStd
    obtain ⟨_,K,_,_,hK,⟨w⟩⟩ := hWitness
    have hK2 : Nat.card K = 2 := by simpa using hK
    let Q := coordinateQuadPlus a K
    let I := coordinatePlusIsometry a K
    let P (i : Fin a) := isometricHypPair I (plusPair K i)
    have hP (i j : Fin a) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      isometricHypPair_orth I (plusPair_orth (fun h => hij (congrArg Fin.val h)))
    have hW := coordinate_model_witness_plus hStd K hK w
    letI : CharP K 2 := ringChar.of_eq hW.1
    have hGeom : matrixProjectiveImage Q = ⊤ := by
      rw [show Q = coordinateQuadPlus a K from rfl,
        ← ((orthogonal_geometry_model_stabilizer_preserving_image S .POmegaPlus
          (.inr (.inl rfl)) a 2 1 hStd) K hK w).1]
      exact (orthogonal_geometry_plus_point_family_orbit hStd hK w).2.2.2.2.1 (by omega)
    have hCount := split_binary_singular_plane_count ha hK2
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    have hi := (evenOrthogonal_semilinear_plane_moment_bounds hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0:ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0:ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1:ℕ) ≠ 2)) hW.2.2.2.1 hGeom
      ρ hρ A (coordinatePlusWitnessEquiv K w) hd hOdd hm).1
    exact hi.trans (by simpa only [← mul_assoc,show 2*3=6 by decide] using Nat.mul_le_mul_left 2 hCount)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
