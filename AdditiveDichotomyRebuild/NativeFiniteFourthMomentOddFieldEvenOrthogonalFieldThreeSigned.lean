import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddFieldEvenOrthogonalFieldThree
import AdditiveDichotomyRebuild.NativeOrthogonalProjectiveCoverPullback
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeisWeights
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalHeisMoved

/-! Sharp root-plane counts for the actual odd-field even-dimensional
form-preserving degree. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOrthogonalProjectiveWeights NativeOrthogonalProjectiveCoverPullback
open NativeFiniteFourthMomentOddOrthogonalHeis NativeCubicHeisenbergMovedWeights
open CFSG.Blueprint CFSG.Blueprint.Multiplier CFSG.Assembly.LowTwoRank CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin QuadraticMap Module
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit
  (orthogonal_geometry_plus_point_family_orbit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

private theorem sharp_three_singular_plane_expression
    {i j k l a : ℕ} (ha : 11 ≤ a)
    (hi : 9 ≤ i) (hj : 9 ≤ j) (hk : 9 ≤ k) (hl : 9 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    (((3:ℚ)^i-1)*((3:ℚ)^j+1))*(((3:ℚ)^k-1)*((3:ℚ)^l+1))/16 ≤
      (81081/16000:ℚ)*(3:ℚ)^(4*a-8) := by
  let q := (3:ℚ)
  have hpow (n : ℕ) (hn : 9 ≤ n) : (4096:ℚ)≤ q^n :=
    (by decide : (4096:ℚ)≤(3:ℚ)^9).trans (pow_le_pow_right₀ (by norm_num [q]) hn)
  have hplus (n : ℕ) (hn : 9≤n) : q^n+1 ≤ (4097/4096:ℚ)*q^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 9≤n) : 0≤q^n-1 := by
    linarith [hpow n hn]
  have hN :
      ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1)) ≤ (16785409/16777216 : ℚ)*q^(4*a-4) := by
    calc
      _ ≤ (q^i*((4097/4096 : ℚ)*q^j))*(q^k*((4097/4096 : ℚ)*q^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) (hplus j hj) (by positivity) (by positivity)
        · exact mul_le_mul (by linarith) (hplus l hl) (by positivity) (by positivity)
        · exact mul_nonneg (hminus k hk) (by positivity)
        · positivity
      _ = (16785409/16777216 : ℚ)*q^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  change ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1))/16 ≤
    (81081/16000:ℚ)*q^(4*a-8)
  have he : q^(4*a-4)=81*q^(4*a-8) := by
    rw [show 4*a-4=4*a-8+4 by omega,pow_add]
    norm_num [q] <;> ring
  rw [he] at hN
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<16)).mpr
  exact hN.trans (by
    have hp : 0≤q^(4*a-8) := by positivity
    nlinarith [hp])

/-- The split singular-plane count is bounded sharply over the three-element field. -/
private theorem sharp_split_singular_plane_count_three {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 11 ≤ a) (hK : Nat.card K=3) :
    16000*Nat.card (singularSubspaces (quadPlus a K) 2) ≤81081*3^(4*a-8) := by
  have h := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      (81081/16000 : ℚ)*(3:ℚ)^(4*a-8) := by
    rw [h,hK]
    have he := sharp_three_singular_plane_expression ha
      (i:=a) (j:=a-1) (k:=a-1) (l:=a-2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num at he ⊢
    exact he
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 16000)
  rw [← mul_assoc,show (16000:ℚ)*(81081/16000)=81081 by norm_num] at hScaled
  exact_mod_cast hScaled

/-- The nonsplit count has the same uniform leading-power estimate. -/
private theorem sharp_nonsplit_singular_plane_count_three {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 11 ≤ a) (hK : Nat.card K=3) {b c : K}
    (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    16000*Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤81081*3^(4*a-8) := by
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
      (81081/16000 : ℚ)*(3:ℚ)^(4*a-8) := by
    rw [h,hK]
    have he := sharp_three_singular_plane_expression ha
      (i:=a-1) (j:=a) (k:=a-2) (l:=a-1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    norm_num at he ⊢
    exact he
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 16000)
  rw [← mul_assoc,show (16000:ℚ)*(81081/16000)=81081 by norm_num] at hScaled
  exact_mod_cast hScaled

private def isometricHypPair {K V W : Type} [Field K]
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

private theorem isometricHypPair_orth {K V W : Type} [Field K]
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

/-- The rank-one Heisenberg fixed lower bound already beats the sharp
singular-plane index for high even-dimensional rank over the field of
three elements, after the two nontrivial centre weights are included. -/
theorem odd_field_three_even_orthogonal_heisenberg_degree_contradicts_planes {a d N : ℕ}
    (ha : 11≤a) (hd : 2^78≤d) (hD : 32*3^(2*a-7)+2*3^(2*a-4)≤d)
    (hM : d*(d-1)-2≤2*N) (hN : 16000*N≤81081*3^(4*a-8)) : False := by
  have hD' : 86*3^(2*a-7)≤d := by
    calc
      _ = 32*3^(2*a-7)+2*3^(2*a-4) := by
        rw [show 2*a-4=2*a-7+3 by omega,pow_add]
        ring
      _ ≤ d := hD
  have hSquare : 7396*3^(4*a-8)≤729*d^2 := by
    calc
      _ = 729*(86*3^(2*a-7))^2 := by
        rw [mul_pow,←pow_mul,show (2*a-7)*2=4*a-14 by omega,
          show 4*a-8=4*a-14+6 by omega,pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD' 2)
  have hd' : 10002≤d := by omega
  have h1 : 1≤d := by omega
  have h2 : 2≤d*(d-1) :=
    (by decide : 2≤10002*10001).trans (Nat.mul_le_mul hd' (by omega))
  have hI : 9999*d^2≤10000*(d*(d-1)-2) := by
    zify [h1,h2]
    have he : (10002:ℤ)≤(d:ℤ) := by exact_mod_cast hd'
    nlinarith [sq_nonneg ((d:ℤ)-10002)]
  let x := (3:ℕ)^(4*a-8)
  have hComparison : (16000*9999*7396)*x ≤ (729*10000*2*81081)*x := by
    calc
      _ = 16000*9999*(7396*x) := by ring
      _ ≤ 16000*9999*(729*d^2) := Nat.mul_le_mul_left _ hSquare
      _ = 16000*729*(9999*d^2) := by ring
      _ ≤ 16000*729*(10000*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hI
      _ ≤ 16000*729*(10000*(2*N)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
      _ = (729*10000*2)*(16000*N) := by ring
      _ ≤ (729*10000*2)*(81081*x) := Nat.mul_le_mul_left _ hN
      _ = _ := by ring
  exact (by decide : ¬ (16000*9999*7396:ℕ)≤729*10000*2*81081)
    (Nat.le_of_mul_le_mul_right hComparison (by positivity))

/-- At the project's uniform complex-degree cutoff the actual
orthogonal field-three models of rank at most ten are bounded by order. -/
theorem no_small_rank_even_orthogonal_field_three_of_small_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (split : Bool) {a : ℕ} (ha : a≤10) (hd : 2^78≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4) : False := by
  have ha4 : 4 ≤ a := by cases split <;> exact hModel.admissible.2.2
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hS : Nat.card A.simpleSubgroup≤(2:ℕ)^303 := by
    cases split
    · have ha₄ := hModel.admissible.2.2
      have hC := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
        (hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0))).2.2.2.2.2 rfl
      rw [hC]
      interval_cases a <;> decide
    · have ha₄ := hModel.admissible.2.2
      have hC := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
        (hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0))).2.2.2.2.1 rfl
      rw [hC]
      interval_cases a <;> decide
  have hI : A.simpleSubgroup.index≤24 := by
    cases split
    · have h := (index_dvd_card_outer A).trans (card_outer_dvd_of_pOmegaMinus A.simpleSubgroup
        (hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)))
      have hpos : 0<Nat.gcd 4 (((3:ℕ)^1)^a+1)*1*2 :=
        by positivity
      have hh := Nat.le_of_dvd hpos h
      exact hh.trans ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 1 (Nat.gcd_le_left _ (by decide)))).trans
        (by decide))
    · simpa using outer_index_plus_le_24f A hModel
  have hQ : Nat.card (G ⧸ Subgroup.center G)≤(2:ℕ)^308 := by
    rw [←A.simpleSubgroup.card_mul_index]
    exact (Nat.mul_le_mul hS hI).trans (by decide)
  have h := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hd' : (2:ℝ)^78≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hQ' : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^308 := by exact_mod_cast hQ
  have h' := (pow_le_pow_left₀ (by positivity) hd' 4).trans (h.trans
    ((mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hQ' (by norm_num))))
  rw [←pow_mul,show (78:ℕ)*4=308+4 by decide,pow_add,
    show (2:ℝ)^4=16 by norm_num] at h'
  have hpos : 0 < (2:ℝ)^308 := pow_pos (by norm_num) _
  rw [mul_comm ((2:ℝ)^308) 16] at h'
  have hcoeff : (16:ℝ) ≤ 4 := le_of_mul_le_mul_right h' hpos
  norm_num at hcoeff

private theorem actual_high_rank_plane_bound_from_model
    {G ι K : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] {a : ℕ} [CharP K 3]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {Q : QuadraticForm K (Fin (2*a) → K)} (hQ : (polarBilin Q).Nondegenerate)
    {P₀ P₁ P₂ : HypPair Q} (h₁ : P₀.Orth P₁) (h₂ : P₀.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (e : A.simpleSubgroup ≃* matrixProjectiveDerived Q)
    (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,TauCeti.QuadraticMap.orthogonalGroup Q⁆ =
      elementaryGroup Q) (hGeom : matrixProjectiveImage Q=⊤)
    (hCop : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker)) (hd : 3≤Fintype.card ι)
    (hPlane : 16000*Nat.card (singularSubspaces Q 2)≤81081*3^(4*a-8))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) :
    ∃ N : ℕ, Fintype.card ι*(Fintype.card ι-1)-2≤2*N ∧ 16000*N≤81081*3^(4*a-8) := by
  have h := (projectiveOrthogonal_semilinear_plane_moment_bounds hQ h₁ h₂ h₁₂
    hE 1 (by rw [hGeom,Subgroup.index_top]) ρ hρ A e hd Nat.prime_three (by decide) hCop hm).1
  rw [one_mul] at h
  exact ⟨Nat.card (singularSubspaces Q 2),h,hPlane⟩

/-- The actual field-three orthogonal root orbit has the sharp
plane bound needed for the Heisenberg degree. -/
theorem actual_high_rank_even_orthogonal_field_three_plane_bound
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (ha₁₁ : 11≤a) (split : Bool) (hd : 3≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) :
    ∃ N : ℕ, Fintype.card ι*(Fintype.card ι-1)-2≤2*N ∧ 16000*N≤81081*3^(4*a-8) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cases split
  · have hStd := hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    have hWitness := hStd
    obtain ⟨⟨_,_,ha⟩,K,hField,hFinite,hK,b,c,hIrr,⟨w⟩⟩ := hWitness
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 3 := charP_of_card_eq_prime_pow (f:=1) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK3 : Nat.card K=3 := by simpa using hK
    obtain ⟨_,⟨m⟩⟩ := pomegaMinus_three_hopfMultiplier' (n := a) (p := 3) (f := 1)
      ha hIrr hK hK3
    have h₄ : Nat.Coprime 3 4 := by decide
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := 3) A w m.toEquiv (by
      rw [card_multiplicative_zmod]
      exact h₄.of_dvd_right (Nat.gcd_dvd_left _ _))
    have ha1 : 1≤a := by omega
    let Q := coordinateQuadMinus a K ha1 b c
    let I := coordinateMinusIsometry a K ha1 b c
    let P (i : Fin (a-1)) := isometricHypPair I (minusPair K b c i)
    have hP (i j : Fin (a-1)) (hij : i.val≠j.val) : (P i).Orth (P j) :=
      isometricHypPair_orth I (minusPair_orth (fun h => hij (congrArg Fin.val h)))
    have hW := coordinate_model_witness_minus hStd K hK b c hIrr w
    have hGeom : matrixProjectiveImage Q=⊤ := by
      change matrixProjectiveImage (coordinateQuadMinus a K ha1 b c)=⊤
      rw [←((orthogonal_geometry_model_stabilizer_preserving_image A.simpleSubgroup .POmegaMinus
        (.inr (.inr rfl)) a 3 1 hStd) ha1 K hK b c hIrr w).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant A.simpleSubgroup
        .POmegaMinus (.inr rfl) a 3 1 hStd) ha1 K hK b c hIrr).2
    have hCount := sharp_nonsplit_singular_plane_count_three ha₁₁ hK3 hIrr
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact actual_high_rank_plane_bound_from_model (a := a) (Q := Q) ρ hρ A hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinateMinusWitnessEquiv K ha1 b c w) hW.2.2.2.1 hGeom hCop hd hCount hm
  · have hStd := hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    have hWitness := hStd
    obtain ⟨⟨_,_,ha⟩,K,hField,hFinite,hK,⟨w⟩⟩ := hWitness
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 3 := charP_of_card_eq_prime_pow (f:=1) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK3 : Nat.card K=3 := by simpa using hK
    obtain ⟨_,⟨m⟩⟩ := pomegaPlus_three_hopfMultiplier (n := a) (p := 3) (f := 1) ha hK hK3
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := 3) A w m.toEquiv
      (coprime_generic_plus_multiplier (a:=a) (f:=1) Nat.prime_three (by decide))
    let Q := coordinateQuadPlus a K
    let I := coordinatePlusIsometry a K
    let P (i : Fin a) := isometricHypPair I (plusPair K i)
    have hP (i j : Fin a) (hij : i.val≠j.val) : (P i).Orth (P j) :=
      isometricHypPair_orth I (plusPair_orth (fun h => hij (congrArg Fin.val h)))
    have hW := coordinate_model_witness_plus hStd K hK w
    have hGeom : matrixProjectiveImage Q=⊤ := by
      change matrixProjectiveImage (coordinateQuadPlus a K)=⊤
      rw [←((orthogonal_geometry_model_stabilizer_preserving_image A.simpleSubgroup .POmegaPlus
        (.inr (.inl rfl)) a 3 1 hStd) K hK w).1]
      exact (orthogonal_geometry_plus_point_family_orbit (n := a) hStd hK w).2.2.2.2.1
        (by omega : 5 ≤ a)
    have hCount := sharp_split_singular_plane_count_three ha₁₁ hK3
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact actual_high_rank_plane_bound_from_model (a := a) (Q := Q) ρ hρ A hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinatePlusWitnessEquiv K w) hW.2.2.2.1 hGeom hCop hd hCount hm


/-- The stated actual form branch follows once both Heisenberg
contributions have been counted in the underlying representation. -/
theorem no_even_orthogonal_field_three_of_heisenberg_degree_bound
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (split : Bool) (hd : 2^78≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (hD : 11≤a → 32*3^(2*a-7)+2*3^(2*a-4)≤Fintype.card ι) : False := by
  by_cases ha : 11≤a
  · obtain ⟨N,hM,hN⟩ := actual_high_rank_even_orthogonal_field_three_plane_bound
      ρ hρ A ha split (by omega) hModel hm
    exact odd_field_three_even_orthogonal_heisenberg_degree_contradicts_planes ha hd (hD ha) hM hN
  · exact no_small_rank_even_orthogonal_field_three_of_small_moment
      ρ A split (by omega) hd hModel (by rcases hm with h|⟨_,_,_,h⟩ <;> rw [h] <;> norm_num)

private def orthogonalCommonPair {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {P L : HypPair Q} (J : HypPair Q)
    (hP : P.Orth J) (hL : L.Orth J) : HypPair (Q.restrict (tail P L)) :=
  J.restrict (Submodule.mem_inf.mpr ⟨HypPair.mem_perp.mpr ⟨hP.ee,hP.fe⟩,
    HypPair.mem_perp.mpr ⟨hL.ee,hL.fe⟩⟩)
    (Submodule.mem_inf.mpr ⟨HypPair.mem_perp.mpr ⟨hP.ef,hP.ff⟩,
      HypPair.mem_perp.mpr ⟨hL.ef,hL.ff⟩⟩)

private theorem orthogonalCommonPair_orth {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {P L J J' : HypPair Q}
    (hP : P.Orth J) (hL : L.Orth J) (hP' : P.Orth J') (hL' : L.Orth J')
    (h : J.Orth J') :
    (orthogonalCommonPair J hP hL).Orth (orthogonalCommonPair J' hP' hL') :=
  ⟨h.ee,h.ef,h.fe,h.ff⟩

private theorem field_three_projective_orthogonal_form_degree_from_model
    {G ι K V : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [CharP K 3]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {a : ℕ}
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (hK : Nat.card K=3) (ha : 5≤a) (hDim : finrank K V=2*a)
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (P : Fin 5 → HypPair Q) (hP : ∀ i j, i ≠ j → (P i).Orth (P j))
    (e : A.simpleSubgroup ≃* ProjElementary Q)
    (hCop : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (T : Mat ι) (hT : IsUnit T) (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose=T) :
    32*3^(2*a-7)+2*3^(2*a-4)≤Fintype.card ι := by
  let E := socleLift A
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hC : π.ker≤Subgroup.center E := hker.symm ▸ socleLiftProjection_ker_central A
  have hCop' : Nat.Coprime 3 (Nat.card π.ker) := hker.symm ▸ hCop
  let σ := (MultiplicityBellForms.representation ρ).comp E.subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  let P₀ := P 0
  let P₁ := P 1
  let P₂ := P 2
  let P₃ := P 3
  let P₄ := P 4
  have h01 : P₀.Orth P₁ := hP 0 1 (by decide)
  let L₂ := orthogonalCommonPair P₂ (hP 0 2 (by decide)) (hP 1 2 (by decide))
  let L₃ := orthogonalCommonPair P₃ (hP 0 3 (by decide)) (hP 1 3 (by decide))
  let L₄ := orthogonalCommonPair P₄ (hP 0 4 (by decide)) (hP 1 4 (by decide))
  have h23 : L₂.Orth L₃ := orthogonalCommonPair_orth _ _ _ _ (hP 2 3 (by decide))
  have h24 : L₂.Orth L₄ := orthogonalCommonPair_orth _ _ _ _ (hP 2 4 (by decide))
  have h34 : L₃.Orth L₄ := orthogonalCommonPair_orth _ _ _ _ (hP 3 4 (by decide))
  obtain ⟨hTail,hRank⟩ := tail_nonDegenerate_and_finrank hQ P₀ P₁ h01
  have hRank' : finrank K (tail P₀ P₁)=2*a-4 := by omega
  have hTC : Nat.card (tail P₀ P₁)=3^(2*a-4) := by
    rw [Module.natCard_eq_pow_finrank (K := K),hK,hRank']
  let πN := geometric π
  have hπN : Function.Surjective πN := geometric_surjective π hπ
  have hCN : πN.ker≤Subgroup.center (pullback π) := geometric_kernel_central π hC
  have hCopN : Nat.Coprime 3 (Nat.card πN.ker) := geometric_kernel_coprime π hCop'
  let σN := σ.comp (first π)
  have hDetect : ∀ x : pullback π, x^3=1 → σN x=1 → x=1 :=
    detects_prime_exponent π Nat.prime_three (by decide) P₀ σ hσ
  have hFixed := finrank_centerFixed_ge_of_three_tail_hypPairs P₀ P₁ h01 πN hπN hCN hCopN σN
    hK hQ h23 h24 h34 hDetect
  obtain ⟨B,hB,hB₀,hBs,hBe⟩ := exists_actual_form_antilinear_symmetry ρ T hT hPres
  have hMoved := orthogonal_heis_moved_finrank hQ P₀ P₁ h01 hTail πN hπN hCN hCopN σN hDetect
    B hB hB₀ hBs (fun g v => hBe (first π g).val v)
  have h := (Nat.add_le_add_left hFixed _).trans hMoved
  rw [hTC,hRank',show (2*a-4)-3=2*a-7 by omega,Module.finrank_fintype_fun_eq_card] at h
  simpa only [add_comm] using h

private theorem field_three_even_orthogonal_form_degree
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} (ha₁₁ : 11≤a)
    (split : Bool)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (T : Mat ι) (hT : IsUnit T) (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose=T) :
    32*3^(2*a-7)+2*3^(2*a-4)≤Fintype.card ι := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cases split
  · obtain ⟨⟨_,_,ha⟩,K,hField,hFinite,hK,b,c,hIrr,⟨w⟩⟩ :=
      hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 3 := charP_of_card_eq_prime_pow (f:=1) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK3 : Nat.card K=3 := by simpa only [pow_one] using hK
    obtain ⟨_,⟨m⟩⟩ := pomegaMinus_three_hopfMultiplier' (n := a) (p := 3) (f := 1)
      ha hIrr hK hK3
    have h₄ : Nat.Coprime 3 4 := by decide
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := 3) A w m.toEquiv (by
      rw [card_multiplicative_zmod]
      exact h₄.of_dvd_right (Nat.gcd_dvd_left _ _))
    let P (i : Fin 5) := minusPair K b c (⟨i.val,by have := i.isLt; omega⟩ : Fin (a-1))
    have hP (i j : Fin 5) (hij : i ≠ j) : (P i).Orth (P j) :=
      minusPair_orth (fun h => hij (Fin.ext (congrArg (fun k : Fin (a-1) => k.val) h)))
    exact field_three_projective_orthogonal_form_degree_from_model (a := a)
      (Q := quadMinus a K b c) ρ hρ A hK3 (by omega : 5 ≤ a)
      (by rw [CFSG.GroupTheory.WeirSylow.finrank_quadMinus_space (by omega : 1≤a)])
      (nondegenerate_polarBilin_quadMinus_of_finite a K hIrr) P hP
      (w.trans (statedProjEquiv (coe_quadMinus a K b c) (commutator_orthogonalGroup_quadMinus ha hIrr)))
      hCop T hT hPres
  · obtain ⟨⟨_,_,ha⟩,K,hField,hFinite,hK,⟨w⟩⟩ :=
      hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : CharP K 3 := charP_of_card_eq_prime_pow (f:=1) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK3 : Nat.card K=3 := by simpa only [pow_one] using hK
    obtain ⟨_,⟨m⟩⟩ := pomegaPlus_three_hopfMultiplier (n := a) (p := 3) (f := 1) ha hK hK3
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := 3) A w m.toEquiv
      (coprime_generic_plus_multiplier (a:=a) (f:=1) Nat.prime_three (by decide))
    let P (i : Fin 5) := plusPair K (⟨i.val,by have := i.isLt; omega⟩ : Fin a)
    have hP (i j : Fin 5) (hij : i ≠ j) : (P i).Orth (P j) :=
      plusPair_orth (fun h => hij (Fin.ext (congrArg (fun k : Fin a => k.val) h)))
    exact field_three_projective_orthogonal_form_degree_from_model (a := a)
      (Q := quadPlus a K) ρ hρ A hK3 (by omega : 5 ≤ a)
      (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,←two_mul])
      (nondegenerate_polarBilin_quadPlus a K) P hP
      (w.trans (statedProjEquiv (coe_quadPlus a K)
        (commutator_orthogonalGroup_quadPlus (n := a) (K := K) (by omega : 3 ≤ a))))
      hCop T hT hPres

/-- The actual fourth-moment-three action with either invariant
bilinear form sign has no even-dimensional orthogonal field-three
socle at the uniform project cutoff. -/
theorem no_even_orthogonal_field_three_socle_of_general_moment_three
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {a : ℕ} (split : Bool) (hd : 2^78≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (T : Mat ι) (hT : T ≠ 0) (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose=T)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hUnit,_⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) T hT hPres hm
  exact no_even_orthogonal_field_three_of_heisenberg_degree_bound ρ hρ A split hd hModel
    (Or.inr ⟨T,hT,hPres,hm⟩)
    (fun ha => field_three_even_orthogonal_form_degree ρ hρ A ha split hModel T hUnit hPres)

/-- Both complex fourth moments for the even-dimensional orthogonal
socles over all odd defining fields, at the uniform project cutoff. -/
theorem no_odd_field_even_orthogonal_socle_of_general_moments
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (split : Bool) (hp₂ : p≠2) (hd : 2^78≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  by_cases hq : 5≤p^f
  · exact no_odd_field_even_orthogonal_socle_of_fourthMoment_field_ge_five
      ρ hρ A split hp₂ hq (by omega) hModel hm
  have hp : p.Prime := by cases split <;> exact hModel.admissible.1
  have hf : 1≤f := by cases split <;> exact hModel.admissible.2.1
  have hLarge : 3≤p^f :=
    (show 3≤p by have := hp.two_le; omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have hOdd : Odd (p^f) := (hp.odd_of_ne_two hp₂).pow
  have hq₃ : p^f=3 := by obtain ⟨j,hj⟩ := hOdd; omega
  have hp₃ : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (show p∣3 by rw [←hq₃]; exact dvd_pow_self _ (by omega))
  subst p
  have hf₁ : f=1 := Nat.pow_right_injective (by decide : 2≤(3:ℕ)) (hq₃.trans (pow_one _).symm)
  subst f
  rcases hm with hm|⟨T,hT,hPres,hm⟩
  · exact no_odd_field_three_even_orthogonal_socle_of_moment_two ρ hρ A split (by omega) hModel hm
  · exact no_even_orthogonal_field_three_socle_of_general_moment_three ρ hρ A split hd hModel T hT hPres hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
