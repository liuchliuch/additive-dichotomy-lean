import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalRootNormalizer
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentBoundedEvenOrthogonal
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalPlusOuterOrder

/-! The exact singular two-plane formula and the sharper outer order
above rank four remove the remaining moderate even fields. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativePauliTransitiveCore (even_orthogonal_minus_outer_control)
open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.Timmesfeld.ClassicalOrders
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem singular_plane_expression_tight
    (q : ℚ) (hq : 8 ≤ q) {i j k l a : ℕ} (ha : 4 ≤ a)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1))/((q-1)*(q^2-1)) ≤ (5/4 : ℚ)*q^(4*a-7) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 64 ≤ q^2 := by nlinarith
  have hpow (n : ℕ) (hn : 2 ≤ n) : 64 ≤ q^n :=
    hq2.trans (pow_le_pow_right₀ (by linarith) hn)
  have hplus (n : ℕ) (hn : 2 ≤ n) : q^n+1 ≤ (65/64 : ℚ)*q^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 2 ≤ n) : 0 ≤ q^n-1 := by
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
  have hD : (441/512 : ℚ)*q^3 ≤ (q-1)*(q^2-1) := by
    calc
      _ = ((7/8 : ℚ)*q)*((63/64 : ℚ)*q^2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : 0 < (q-1)*(q^2-1) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hDpos).mpr
  have hp : q^(4*a-4) = q^(4*a-7)*q^3 := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (4225/4096 : ℚ)*q^(4*a-4) := hN
    _ ≤ (2205/2048 : ℚ)*q^(4*a-4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((5/4 : ℚ)*q^(4*a-7))*((441/512 : ℚ)*q^3) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The split singular-plane count is at most five quarters of its leading power. -/
theorem split_singular_plane_count_tight {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 8 ≤ Nat.card K) :
    4*Nat.card (singularSubspaces (quadPlus a K) 2) ≤ 5*Nat.card K^(4*a-7) := by
  have h := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      (5/4 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact singular_plane_expression_tight _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 4)
  rw [← mul_assoc,show (4:ℚ)*(5/4)=5 by norm_num] at hScaled
  exact_mod_cast hScaled

/-- The nonsplit count has the same uniform leading-power estimate. -/
theorem nonsplit_singular_plane_count_tight {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 8 ≤ Nat.card K) {b c : K}
    (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    4*Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤ 5*Nat.card K^(4*a-7) := by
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
      (5/4 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact singular_plane_expression_tight _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 4)
  rw [← mul_assoc,show (4:ℚ)*(5/4)=5 by norm_num] at hScaled
  exact_mod_cast hScaled

private theorem two_pow_orthogonal_medium_inequality {f : ℕ} (hf : 5 ≤ f) :
    327680*f < 57660*2^f := by
  obtain ⟨k,rfl⟩ : ∃ k, f = 5+k := ⟨f-5,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 5+(k+1)=5+k+1 by omega,pow_succ]
    omega

/-- For rank at least five the sharper outer factor and plane count
make the same degree comparison work already over `𝔽₃₂`. -/
theorem even_orthogonal_degree_contradicts_tight_plane_index
    {a f d : ℕ} (ha : 5 ≤ a) (hf : 5 ≤ f)
    (hD : (2^f-1)*(2^f)^(2*a-4) ≤ d)
    (hM : 4*(d*(d-1)-2) ≤ (20*f)*(2^f)^(4*a-7)) : False := by
  let q : ℕ := 2^f
  change (q-1)*q^(2*a-4) ≤ d at hD
  change 4*(d*(d-1)-2) ≤ (20*f)*q^(4*a-7) at hM
  have hq : 32 ≤ q :=
    (by decide : 32 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hf)
  have hd : 20 ≤ d := by
    have hPow : 1 ≤ q^(2*a-4) := Nat.one_le_pow _ _ (by omega)
    have h := (Nat.mul_le_mul_left (q-1) hPow).trans hD
    simp only [Nat.mul_one] at h
    omega
  have hl : 31*q^(2*a-3) ≤ 32*d := by
    calc
      _ = (31*q)*q^(2*a-4) := by
        rw [show 2*a-3=2*a-4+1 by omega,pow_succ]; ring
      _ ≤ (32*(q-1))*q^(2*a-4) := Nat.mul_le_mul_right _ (by omega)
      _ = 32*((q-1)*q^(2*a-4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : 961*q^(4*a-6) ≤ 1024*d^2 := by
    calc
      _ = (31*q^(2*a-3))*(31*q^(2*a-3)) := by
        rw [show 4*a-6=(2*a-3)+(2*a-3) by omega,pow_add]; ring
      _ ≤ (32*d)*(32*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hnd : 2 ≤ d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 19 ≤ d-1 by omega)
    omega
  have hsub : 1 ≤ d := by omega
  have hsquare : 15*d^2 ≤ 16*(d*(d-1)-2) := by
    zify [hsub,hnd]
    have hd' : (20 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d:ℤ)-20)]
  have hBig : (57660*q)*q^(4*a-7) ≤ (327680*f)*q^(4*a-7) := calc
    _ = 60*(961*q^(4*a-6)) := by rw [show 4*a-6=4*a-7+1 by omega,pow_succ]; ring
    _ ≤ 60*(1024*d^2) := Nat.mul_le_mul_left _ hl₂
    _ = 4096*(15*d^2) := by ring
    _ ≤ 4096*(16*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hsquare
    _ = 16384*(4*(d*(d-1)-2)) := by ring
    _ ≤ 16384*((20*f)*q^(4*a-7)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  exact (not_le_of_gt (two_pow_orthogonal_medium_inequality hf))
    (Nat.le_of_mul_le_mul_right hBig (by positivity))

private theorem scaled_orthogonal_moment_bound {d I C f qpow : ℕ} (hI : I ≤ 2*f)
    (hCount : 4*C ≤ 5*qpow) (h : d*(d-1)-2 ≤ 2*(I*C)) :
    4*(d*(d-1)-2) ≤ (20*f)*qpow := by
  calc
    _ ≤ 4*(2*(I*C)) := Nat.mul_le_mul_left 4 h
    _ = 2*(I*(4*C)) := by ring
    _ ≤ 2*((2*f)*(5*qpow)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hI hCount)
    _ = _ := by ring

private theorem scaled_orthogonal_ordinary_bound {d I C f qpow : ℕ} (hI : I ≤ 2*f)
    (hCount : 4*C ≤ 5*qpow) (h : d^2-1 ≤ I*C) :
    4*(d^2-1) ≤ (10*f)*qpow := by
  calc
    _ ≤ 4*(I*C) := Nat.mul_le_mul_left 4 h
    _ = I*(4*C) := by ring
    _ ≤ (2*f)*(5*qpow) := Nat.mul_le_mul hI hCount
    _ = _ := by ring

/-- Numerical bounds using the literal projective socle and its actual
long-root average, retaining the ordinary trace-zero dimension. -/
theorem even_orthogonal_scaled_plane_moment_bounds
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (ha : 5 ≤ a) (hf : 3 ≤ f) (hd : 3 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (4*(Fintype.card ι*(Fintype.card ι-1)-2) ≤ (20*f)*(2^f)^(4*a-7)) ∧
    (FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 →
      4*(Fintype.card ι^2-1) ≤ (10*f)*(2^f)^(4*a-7)) := by
  letI : Group.IsPerfect (socleLift A) := socleLift_perfect A
  have hTag : (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .PSp ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaPlus ∨
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus) = .POmegaMinus := by
    cases split <;> simp
  have hf1 : f ≠ 1 := by omega
  have hBoundary :
      (if split then StatedLieTag.POmegaPlus else StatedLieTag.POmegaMinus,a,f) ∉
        [(.PSp,3,1),(.POmegaPlus,4,1)] := by
    cases split <;> simp [hf1]
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  have hOdd := even_symplectic_orthogonal_perfect_central_kernel_odd_off_two_boundaries
    (socleLiftProjection A) (socleLiftProjection_surjective A) (socleLiftProjection_ker_central A)
    hTag hStd hBoundary
  have hOuter : A.simpleSubgroup.index ≤ 2*f := by
    have hj := index_dvd_card_outer A
    cases split
    · exact (Nat.le_of_dvd Nat.card_pos hj).trans (even_orthogonal_minus_outer_control hStd).1
    · have hO := card_outer_dvd_of_pOmegaPlus A.simpleSubgroup hStd
      rw [gcd_four_eq_one (odd_two_pow_pow_sub_one (by omega) (by omega)),
        if_neg (show a ≠ 4 by omega),one_mul,mul_comm f 2] at hO
      exact Nat.le_of_dvd (by omega) (hj.trans hO)
  have hK8 : 8 ≤ (2:ℕ)^f :=
    (by decide : 8 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) hf)
  cases split
  · obtain ⟨K,_,_,_,b,c,hK,_,hIrr,⟨e⟩⟩ := exists_mulEquiv_elementaryGroup_of_lieModel_POmegaMinus hModel
    let P (i : Fin (a-1)) := minusPair K b c i
    have hP (i j : Fin (a-1)) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      minusPair_orth (fun h => hij (congrArg Fin.val h))
    have hCount := nonsplit_singular_plane_count_tight (K := K) (by omega) (hK.symm ▸ hK8) hIrr
    rw [hK] at hCount
    have hi := evenOrthogonal_plane_moment_bounds
      (nondegenerate_polarBilin_quadMinus_of_finite a K hIrr)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) ρ hρ A e (by omega) hOdd hm
    exact ⟨scaled_orthogonal_moment_bound hOuter hCount hi.1,
      fun h₂ => scaled_orthogonal_ordinary_bound hOuter hCount (hi.2 h₂)⟩
  · obtain ⟨K,_,_,_,hK,_,⟨e⟩⟩ := OrthogonalSplit.exists_mulEquiv_elementaryGroup_of_lieModel hModel
    let P (i : Fin a) := plusPair K i
    have hP (i j : Fin a) (hij : i.val ≠ j.val) : (P i).Orth (P j) :=
      plusPair_orth (fun h => hij (congrArg Fin.val h))
    have hCount := split_singular_plane_count_tight (K := K) (by omega : 4 ≤ a) (hK.symm ▸ hK8)
    rw [hK] at hCount
    have hi := evenOrthogonal_plane_moment_bounds
      (nondegenerate_polarBilin_quadPlus a K)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2)) ρ hρ A e (by omega) hOdd hm
    exact ⟨scaled_orthogonal_moment_bound hOuter hCount hi.1,
      fun h₂ => scaled_orthogonal_ordinary_bound hOuter hCount (hi.2 h₂)⟩

/-- The form-uniform bound excludes fields of size at least 32
in all ranks at least five. -/
theorem no_moderate_field_even_orthogonal_socle_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (ha : 5 ≤ a) (hf : 5 ≤ f) (hd : 10 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    False :=
  even_orthogonal_degree_contradicts_tight_plane_index ha hf
    (degree_lower_even_orthogonal_of_actual_socle ρ hρ A (fun _ _ => by omega) hModel)
    (even_orthogonal_scaled_plane_moment_bounds ρ hρ A ha (by omega) (by omega) hModel hm).1

private theorem two_pow_orthogonal_ordinary_inequality {f : ℕ} (hf : 4 ≤ f) :
    43520*f < 14400*2^f := by
  obtain ⟨k,rfl⟩ : ∃ k, f = 4+k := ⟨f-4,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4+(k+1)=4+k+1 by omega,pow_succ]
    omega

/-- The full trace-zero dimension excludes the ordinary fourth moment
also over the sixteen-element field in rank at least five. -/
theorem no_moderate_field_even_orthogonal_socle_of_ordinary_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (ha : 5 ≤ a) (hf : 4 ≤ f) (hd : 10 ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) : False := by
  let d := Fintype.card ι
  let q : ℕ := 2^f
  have hd₀ : 10 ≤ d := hd
  have hD := degree_lower_even_orthogonal_of_actual_socle ρ hρ A (fun _ _ => by omega) hModel
  change (q-1)*q^(2*a-4) ≤ d at hD
  have hM := (even_orthogonal_scaled_plane_moment_bounds ρ hρ A ha (by omega) (by omega) hModel
    (Or.inl hm)).2 hm
  change 4*(d^2-1) ≤ (10*f)*q^(4*a-7) at hM
  have hq : 16 ≤ q :=
    (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) hf)
  have hl : 15*q^(2*a-3) ≤ 16*d := by
    calc
      _ = (15*q)*q^(2*a-4) := by rw [show 2*a-3=2*a-4+1 by omega,pow_succ]; ring
      _ ≤ (16*(q-1))*q^(2*a-4) := Nat.mul_le_mul_right _ (by omega)
      _ = 16*((q-1)*q^(2*a-4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : 225*q^(4*a-6) ≤ 256*d^2 := by
    calc
      _ = (15*q^(2*a-3))*(15*q^(2*a-3)) := by
        rw [show 4*a-6=(2*a-3)+(2*a-3) by omega,pow_add]; ring
      _ ≤ (16*d)*(16*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hDS : 100 ≤ d^2 := by
    simpa only [pow_two] using Nat.mul_le_mul hd₀ hd₀
  have hsquare : 16*d^2 ≤ 17*(d^2-1) := by omega
  have hBig : (14400*q)*q^(4*a-7) ≤ (43520*f)*q^(4*a-7) := calc
    _ = 64*(225*q^(4*a-6)) := by rw [show 4*a-6=4*a-7+1 by omega,pow_succ]; ring
    _ ≤ 64*(256*d^2) := Nat.mul_le_mul_left _ hl₂
    _ = 1024*(16*d^2) := by ring
    _ ≤ 1024*(17*(d^2-1)) := Nat.mul_le_mul_left _ hsquare
    _ = 4352*(4*(d^2-1)) := by ring
    _ ≤ 4352*((10*f)*q^(4*a-7)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  exact (not_le_of_gt (two_pow_orthogonal_ordinary_inequality hf))
    (Nat.le_of_mul_le_mul_right hBig (by positivity))

/-- Beyond the fixed rank-four cutoff, an actual even orthogonal
socle in either moment branch has rank at least five over a field of
size at most sixteen. -/
theorem even_orthogonal_socle_small_field_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a f : ℕ} {split : Bool}
    (hd : max 10 (evenOrthogonalBoundedRankCutoff 4) ≤ Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 2 f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    5 ≤ a ∧ (f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) := by
  obtain ⟨hd₀,hd₁⟩ := max_le_iff.mp hd
  have ⟨hf₁,_⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hModel.admissible.2
  have ha : 5 ≤ a := by
    by_contra! ha
    exact no_bounded_rank_even_orthogonal_socle_of_fourthMoment ρ hρ A
      (by omega : a ≤ 4) (by omega) hd₁ hModel hm
  have hf : f < 5 := by
    by_contra! hf
    exact no_moderate_field_even_orthogonal_socle_of_fourthMoment ρ hρ A ha hf hd₀ hModel hm
  exact ⟨ha,by omega⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
