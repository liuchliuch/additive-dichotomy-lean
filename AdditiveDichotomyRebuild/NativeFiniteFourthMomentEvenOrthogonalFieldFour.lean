import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalSemilinearPlane
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalFieldEight
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbitModel

/-! In rank at least five, the full semilinear stabilizer and the two-chart
complex degree bound exclude both signs over every even field with at least
four elements. -/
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
set_option maxHeartbeats 3000000

private theorem singular_plane_expression_of_card_ge_four
    (q : ℚ) (hq : 4 ≤ q) {i j k l a : ℕ} (ha : 5 ≤ a)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1))/((q-1)*(q^2-1)) ≤ (3/2 : ℚ)*q^(4*a-7) := by
  have hq0 : 0 < q := by linarith
  have hq3 : 64 ≤ q^3 := by
    calc
      64 = (4:ℚ)^3 := by norm_num
      _ ≤ q^3 := by gcongr
  have hpow (n : ℕ) (hn : 3 ≤ n) : 64 ≤ q^n :=
    hq3.trans (pow_le_pow_right₀ (by linarith) hn)
  have hplus (n : ℕ) (hn : 3 ≤ n) : q^n+1 ≤ (65/64 : ℚ)*q^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 3 ≤ n) : 0 ≤ q^n-1 := by
    linarith [hpow n hn]
  have hN :
      ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1)) ≤ (4225/4096 : ℚ)*q^(4*a-4) := by
    calc
      _ ≤ (q^i*((65/64 : ℚ)*q^j))*(q^k*((65/64 : ℚ)*q^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) (hplus j hj) (by positivity) (by positivity)
        · exact mul_le_mul (by linarith) (hplus l hl) (by positivity) (by positivity)
        · exact mul_nonneg (hminus k hk) (by positivity)
        · positivity
      _ = (4225/4096 : ℚ)*q^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  have hq2 : 16 ≤ q^2 := by
    calc
      16 = (4:ℚ)^2 := by norm_num
      _ ≤ q^2 := by gcongr
  have hD : (45/64 : ℚ)*q^3 ≤ (q-1)*(q^2-1) := by
    calc
      _ = ((3/4 : ℚ)*q)*((15/16 : ℚ)*q^2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : 0 < (q-1)*(q^2-1) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hDpos).mpr
  have hp : q^(4*a-4) = q^(4*a-7)*q^3 := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (4225/4096 : ℚ)*q^(4*a-4) := hN
    _ ≤ (135/128 : ℚ)*q^(4*a-4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((3/2 : ℚ)*q^(4*a-7))*((45/64 : ℚ)*q^3) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The split singular-plane count is at most three halves of its leading power. -/
private theorem split_singular_plane_count_ge_four {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 5 ≤ a) (hK : 4 ≤ Nat.card K) :
    2*Nat.card (singularSubspaces (quadPlus a K) 2) ≤ 3*Nat.card K^(4*a-7) := by
  have h := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      (3/2 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact singular_plane_expression_of_card_ge_four _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 2)
  rw [← mul_assoc,show (2:ℚ)*(3/2)=3 by norm_num] at hScaled
  exact_mod_cast hScaled

/-- The nonsplit count has the same uniform leading-power estimate. -/
private theorem nonsplit_singular_plane_count_ge_four {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 5 ≤ a) (hK : 4 ≤ Nat.card K) {b c : K}
    (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    2*Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤ 3*Nat.card K^(4*a-7) := by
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
      (3/2 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact singular_plane_expression_of_card_ge_four _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 2)
  rw [← mul_assoc,show (2:ℚ)*(3/2)=3 by norm_num] at hScaled
  exact_mod_cast hScaled

def isometricHypPair {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} {Q' : QuadraticForm K W}
    (I : Q.IsometryEquiv Q') (P : HypPair Q) : HypPair Q' where
  e := I P.e
  f := I P.f
  Q_e := (I.map_app P.e).trans P.Q_e
  Q_f := (I.map_app P.f).trans P.Q_f
  polar_ef := by
    change Q' (I P.e + I P.f) - Q' (I P.e) - Q' (I P.f) = _
    rw [← map_add,I.map_app,I.map_app,I.map_app]
    exact P.polar_ef

theorem isometricHypPair_orth {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : QuadraticForm K V} {Q' : QuadraticForm K W}
    (I : Q.IsometryEquiv Q') {P L : HypPair Q} (h : P.Orth L) :
    (isometricHypPair I P).Orth (isometricHypPair I L) := by
  have hpol (x y : V) : polar Q' (I x) (I y) = polar Q x y := by
    change Q' (I x + I y) - Q' (I x) - Q' (I y) = _
    rw [← map_add,I.map_app,I.map_app,I.map_app]
    rfl
  exact ⟨(hpol _ _).trans h.ee,(hpol _ _).trans h.ef,(hpol _ _).trans h.fe,
    (hpol _ _).trans h.ff⟩

private theorem two_patch_degree_contradicts_semilinear_plane_bound
    {q a d : ℕ} (hq : 4 ≤ q) (ha : 5 ≤ a)
    (hD : (q-1)*(q+1)*q^(2*a-5) ≤ d)
    (hM : d*(d-1)-2 ≤ 3*q^(4*a-7)) : False := by
  have hq1 : 1 ≤ q := by omega
  have hfac : 15*q^2 ≤ 16*((q-1)*(q+1)) := by
    zify [hq1]
    have hqZ : (4:ℤ) ≤ q := by exact_mod_cast hq
    nlinarith [sq_nonneg ((q:ℤ)-4)]
  have hPatchPow : 4 ≤ q^(2*a-5) := by
    calc
      4 ≤ q^1 := by simpa using hq
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hFactor : 15 ≤ (q-1)*(q+1) :=
    Nat.mul_le_mul (by omega : 3 ≤ q-1) (by omega : 5 ≤ q+1)
  have hd : 20 ≤ d :=
    (show 20 ≤ 15*4 by decide).trans ((Nat.mul_le_mul hFactor hPatchPow).trans hD)
  have hl : 15*q^(2*a-3) ≤ 16*d := by
    calc
      _ = (15*q^2)*q^(2*a-5) := by rw [show 2*a-3=2+(2*a-5) by omega,pow_add]; ring
      _ ≤ (16*((q-1)*(q+1)))*q^(2*a-5) := Nat.mul_le_mul_right _ hfac
      _ = 16*((q-1)*(q+1)*q^(2*a-5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : 225*q^(4*a-6) ≤ 256*d^2 := by
    calc
      _ = (15*q^(2*a-3))*(15*q^(2*a-3)) := by
        rw [show 4*a-6=(2*a-3)+(2*a-3) by omega,pow_add]; ring
      _ ≤ (16*d)*(16*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hnd : 2 ≤ d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 19 ≤ d-1 by omega)
    omega
  have hsub : 1 ≤ d := by omega
  have hsquare : 15*d^2 ≤ 16*(d*(d-1)-2) := by
    zify [hsub,hnd]
    have hd' : (20 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d:ℤ)-20)]
  have hBig : (3375*q)*q^(4*a-7) ≤ 12288*q^(4*a-7) := calc
    _ = 15*(225*q^(4*a-6)) := by rw [show 4*a-6=4*a-7+1 by omega,pow_succ]; ring
    _ ≤ 15*(256*d^2) := Nat.mul_le_mul_left _ hl₂
    _ = 256*(15*d^2) := by ring
    _ ≤ 256*(16*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hsquare
    _ = 4096*(d*(d-1)-2) := by ring
    _ ≤ 4096*(3*q^(4*a-7)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  have hNum : 3375*q ≤ 12288 := Nat.le_of_mul_le_mul_right hBig (by positivity)
  omega

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Both signs are impossible in rank at least five over a nonbinary
even field, for the ordinary and the form-preserving fourth moment. -/
theorem no_nonbinary_even_orthogonal_socle_of_fourthMoment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (ha : 5 ≤ a) (hf : 2 ≤ f) (hd : 3 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) : False := by
  let S := A.simpleSubgroup
  letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hTag : (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .PSp ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaPlus ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaMinus := by
    cases split <;> simp
  have hBoundary :
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus,a,f) ∉
        [(.PSp,3,1),(.POmegaPlus,4,1)] := by
    cases split <;> simp [show f ≠ 1 by omega]
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  have hOdd := even_symplectic_orthogonal_perfect_central_kernel_odd_off_two_boundaries
    (socleLiftProjection A) (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    hTag hStd hBoundary
  have hD := degree_lower_even_orthogonal_two_patches_of_actual_socle ρ hρ A
    (fun _ _ => by omega) hModel
  have hq : 4 ≤ (2:ℕ)^f := (by decide : 4 ≤ (2:ℕ)^2).trans
    (Nat.pow_le_pow_right (by decide) hf)
  apply two_patch_degree_contradicts_semilinear_plane_bound hq ha hD
  cases split
  · have hWitness := hStd
    obtain ⟨_,K,_,_,hK,b,c,hIrr,⟨w⟩⟩ := hWitness
    have ha1 : 1 ≤ a := by omega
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
          (.inr (.inr rfl)) a 2 f hStd) ha1 K hK b c hIrr w).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant S .POmegaMinus
        (.inr rfl) a 2 f hStd) ha1 K hK b c hIrr).2
    have hCount := nonsplit_singular_plane_count_ge_four ha (hK.symm ▸ hq) hIrr
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2,hK] at hCount
    exact (evenOrthogonal_semilinear_plane_moment_bounds hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) hW.2.2.2.1 hGeom
      ρ hρ A (coordinateMinusWitnessEquiv K ha1 b c w) hd hOdd hm).1.trans hCount
  · have hWitness := hStd
    obtain ⟨_,K,_,_,hK,⟨w⟩⟩ := hWitness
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
          (.inr (.inl rfl)) a 2 f hStd) K hK w).1]
      exact (orthogonal_geometry_plus_point_family_orbit hStd hK w).2.2.2.2.1 ha
    have hCount := split_singular_plane_count_ge_four ha (hK.symm ▸ hq)
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2,hK] at hCount
    exact (evenOrthogonal_semilinear_plane_moment_bounds hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) hW.2.2.2.1 hGeom
      ρ hρ A (coordinatePlusWitnessEquiv K w) hd hOdd hm).1.trans hCount

/-- After the bounded-rank exclusions, only binary even orthogonal
socles remain in either complex fourth-moment branch. -/
theorem even_orthogonal_socle_binary_of_fourthMoment
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hd : max 10 (evenOrthogonalBoundedRankCutoff 4) ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    5 ≤ a ∧ f = 1 := by
  obtain ⟨ha,hf,_⟩ := even_orthogonal_socle_remaining_parameters_of_fourthMoment ρ hρ A hd hModel hm
  refine ⟨ha,?_⟩
  by_contra! hne
  exact no_nonbinary_even_orthogonal_socle_of_fourthMoment ρ hρ A ha (by omega)
    ((by decide : 3 ≤ 10).trans ((le_max_left _ _).trans hd)) hModel hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
