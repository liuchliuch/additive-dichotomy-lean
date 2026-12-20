import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddFieldEvenOrthogonalModerate
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalProjectiveSemilinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.ClassicalInvolution.Orders.Classical
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbitModel
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

import CFSG.LieType.Steinberg.CentralExt.SpinPlusThree
import CFSG.LieType.Steinberg.CentralExt.SpinMinusFour

/-! The ordinary moment-two branch in the three-element defining
field. Both even-dimensional orthogonal signs have actual coprime
covers and the two-patch degree bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOrthogonalProjectiveWeights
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

private theorem three_singular_plane_expression
    (q : ℚ) (hq : 3 ≤ q) {i j k l a : ℕ} (ha : 4 ≤ a)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1))/((q-1)*(q^2-1)) ≤ (9/4 : ℚ)*q^(4*a-7) := by
  have hq0 : 0 < q := by linarith
  have hq3 : 9 ≤ q^2 := by
    calc
      9 = (3:ℚ)^2 := by norm_num
      _ ≤ q^2 := by gcongr
  have hpow (n : ℕ) (hn : 2 ≤ n) : 9 ≤ q^n :=
    hq3.trans (pow_le_pow_right₀ (by linarith) hn)
  have hplus (n : ℕ) (hn : 2 ≤ n) : q^n+1 ≤ (10/9 : ℚ)*q^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 2 ≤ n) : 0 ≤ q^n-1 := by
    linarith [hpow n hn]
  have hN :
      ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1)) ≤ (100/81 : ℚ)*q^(4*a-4) := by
    calc
      _ ≤ (q^i*((10/9 : ℚ)*q^j))*(q^k*((10/9 : ℚ)*q^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) (hplus j hj) (by positivity) (by positivity)
        · exact mul_le_mul (by linarith) (hplus l hl) (by positivity) (by positivity)
        · exact mul_nonneg (hminus k hk) (by positivity)
        · positivity
      _ = (100/81 : ℚ)*q^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  have hD : (16/27 : ℚ)*q^3 ≤ (q-1)*(q^2-1) := by
    calc
      _ = ((2/3 : ℚ)*q)*((8/9 : ℚ)*q^2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : 0 < (q-1)*(q^2-1) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hDpos).mpr
  have hp : q^(4*a-4) = q^(4*a-7)*q^3 := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (100/81 : ℚ)*q^(4*a-4) := hN
    _ ≤ (4/3 : ℚ)*q^(4*a-4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((9/4 : ℚ)*q^(4*a-7))*((16/27 : ℚ)*q^3) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The split singular-plane count is at most nine quarters of its leading power. -/
private theorem split_singular_plane_count_ge_three {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 3 ≤ Nat.card K) :
    4*Nat.card (singularSubspaces (quadPlus a K) 2) ≤ 9*Nat.card K^(4*a-7) := by
  have h := (orthogonal_geometry_split_singular_subspace_count (K := K)
    (by omega : 1 ≤ a) (by omega : 2 ≤ a)).1
  have hI : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hI] at h
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Finset.prod_insert (by decide : (1:ℕ) ∉ {2}),
    Finset.prod_singleton,Nat.sub_zero,one_mul,pow_one,show a-1-1 = a-2 by omega] at h
  have hRat : (Nat.card (singularSubspaces (quadPlus a K) 2) : ℚ) ≤
      (9/4 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact three_singular_plane_expression _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 4)
  rw [← mul_assoc,show (4:ℚ)*(9/4)=9 by norm_num] at hScaled
  exact_mod_cast hScaled

/-- The nonsplit count has the same uniform leading-power estimate. -/
private theorem nonsplit_singular_plane_count_ge_three {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 3 ≤ Nat.card K) {b c : K}
    (hIrr : ∀ u : K, u^2+b*u+c ≠ 0) :
    4*Nat.card (singularSubspaces (quadMinus a K b c) 2) ≤ 9*Nat.card K^(4*a-7) := by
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
      (9/4 : ℚ)*(Nat.card K : ℚ)^(4*a-7) := by
    rw [h]
    exact three_singular_plane_expression _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 4)
  rw [← mul_assoc,show (4:ℚ)*(9/4)=9 by norm_num] at hScaled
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

private theorem q_three_ordinary_arithmetic {a d N : ℕ} (ha : 4≤a) (hd : 2≤d)
    (hD : 8*3^(2*a-5)≤d) (hM : d^2-1≤N) (hN : 4*N≤9*3^(4*a-7)) : False := by
  have hL : 64*3^(4*a-10)≤d^2 := calc
    _ = (8*3^(2*a-5))^2 := by
      rw [mul_pow,←pow_mul,show (2*a-5)*2=4*a-10 by omega]
      norm_num
    _ ≤ _ := Nat.pow_le_pow_left hD 2
  have hD2 : d^2≤N+1 := by
    have h : 1≤d^2 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < d) 2)
    omega
  have hUp : 4*(64*3^(4*a-10))≤9*3^(4*a-7)+4 := calc
    _ ≤ 4*(N+1) := Nat.mul_le_mul_left _ (hL.trans hD2)
    _ ≤ _ := by rw [Nat.mul_add,mul_one]; exact Nat.add_le_add_right hN _
  rw [show 4*a-7=4*a-10+3 by omega,pow_add] at hUp
  have hFinal : (256:ℕ)*3^(4*a-10)≤243*3^(4*a-10)+4 := by
    calc
      _ = 4*(64*3^(4*a-10)) := by ring
      _ ≤ 9*(3^(4*a-10)*3^3)+4 := hUp
      _ = _ := by ring
  have hPos : 1≤(3:ℕ)^(4*a-10) :=
    Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3 : ℕ)) (4*a-10))
  omega

/-- The finite rank-four boundaries of both signs are bounded by the
actual projective order. -/
theorem no_rank_four_odd_field_three_even_orthogonal_socle_of_small_moment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (split : Bool) (hd : 2^40≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) 4 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4) : False := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hS : Nat.card A.simpleSubgroup≤(2:ℕ)^60 := by
    cases split
    · have hC := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
        (hModel.statedClassicalModel_of_ne_zero (by decide))).2.2.2.2.2 rfl
      rw [hC]
      decide
    · have hC := (card_statedClassicalModel_of_ne_two (by decide : (3:ℕ)≠2)
        (hModel.statedClassicalModel_of_ne_zero (by decide))).2.2.2.2.1 rfl
      rw [hC]
      decide
  have hI : A.simpleSubgroup.index≤24 := by
    cases split
    · have h := (index_dvd_card_outer A).trans (card_outer_dvd_of_pOmegaMinus A.simpleSubgroup
        (hModel.statedClassicalModel_of_ne_zero (by decide)))
      exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · simpa using outer_index_plus_le_24f A hModel
  have hQ : Nat.card (G ⧸ Subgroup.center G)≤(2:ℕ)^65 := by
    rw [←A.simpleSubgroup.card_mul_index]
    exact (Nat.mul_le_mul hS hI).trans (by decide)
  have h := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hd' : (2:ℝ)^40≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hQ' : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^65 := by exact_mod_cast hQ
  have h' := (pow_le_pow_left₀ (by positivity) hd' 4).trans (h.trans
    ((mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hQ' (by norm_num))))
  norm_num at h'

private theorem no_odd_field_three_semilinear_model
    {G ι K : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] {a : ℕ} [CharP K 3]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (ha : 4≤a) (hK : Nat.card K=3) (hd : 3≤Fintype.card ι)
    {Q : QuadraticForm K (Fin (2*a) → K)}
    (hQ : (polarBilin Q).Nondegenerate)
    {P₀ P₁ P₂ : HypPair Q} (h₁ : P₀.Orth P₁) (h₂ : P₀.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (e : A.simpleSubgroup ≃* matrixProjectiveDerived Q)
    (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,TauCeti.QuadraticMap.orthogonalGroup Q⁆ =
      elementaryGroup Q) (hGeom : matrixProjectiveImage Q=⊤)
    (hCop : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (hPlane : 4*Nat.card (singularSubspaces Q 2)≤9*Nat.card K^(4*a-7))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2) : False := by
  have hUB := (projectiveOrthogonal_semilinear_plane_moment_bounds hQ h₁ h₂ h₁₂
    hE 1 (by rw [hGeom,Subgroup.index_top]) ρ hρ A e hd Nat.prime_three (by decide) hCop
    (Or.inl hm)).2 hm
  rw [one_mul] at hUB
  rw [hK] at hPlane
  let eN := e.trans (matrixNativeProjectiveEquiv Q hE)
  let π := eN.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := eN.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact eN.map_eq_one_iff
  have hC : π.ker≤Subgroup.center (socleLift A) := hker.symm ▸ socleLiftProjection_ker_central A
  have hCop' : Nat.Coprime 3 (Nat.card π.ker) := hker.symm ▸ hCop
  let σ := (MultiplicityBellForms.representation ρ).comp (socleLift A).subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  have h1e : P₁.e ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₁.ee,h₁.fe⟩
  have h1f : P₁.f ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₁.ef,h₁.ff⟩
  have h2e : P₂.e ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₂.ee,h₂.fe⟩
  have h2f : P₂.f ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₂.ef,h₂.ff⟩
  have hDim : 6≤finrank K (Fin (2*a)→K) := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  have hD := degree_ge_projective_orthogonal_two_level_patches hQ P₀
    (h₁₂.restrict h1e h1f h2e h2f) hDim π hπ hC Nat.prime_three (by decide) hCop' σ hσ
  rw [hK,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hD
  rw [Module.finrank_fintype_fun_eq_card] at hD
  exact q_three_ordinary_arithmetic ha (by omega)
    (by simpa only [show (3-1)*(3+1)=8 by decide] using hD) hUB hPlane

/-- The ordinary moment-two case over the actual defining field of
three elements, for both even-dimensional signs and every rank. -/
theorem no_odd_field_three_even_orthogonal_socle_of_moment_two
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} (split : Bool)
    (hd : 2^40≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a 3 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2) : False := by
  have ha4 : 4 ≤ a := by cases split <;> exact hModel.admissible.2.2
  by_cases ha₄ : a=4
  · subst a
    exact no_rank_four_odd_field_three_even_orthogonal_socle_of_small_moment ρ A split hd hModel
      (by rw [hm]; norm_num)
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
    have hCount := nonsplit_singular_plane_count_ge_three (K := K) (a := a) ha hK3.symm.le hIrr
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact no_odd_field_three_semilinear_model (a := a) (Q := Q)
      ρ hρ A ha hK3 (by omega : 3 ≤ Fintype.card ι) hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinateMinusWitnessEquiv K ha1 b c w) hW.2.2.2.1 hGeom hCop hCount hm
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
    have hCount := split_singular_plane_count_ge_three (K := K) (a := a) ha hK3.symm.le
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact no_odd_field_three_semilinear_model (a := a) (Q := Q)
      ρ hρ A ha hK3 (by omega : 3 ≤ Fintype.card ι) hW.2.1
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinatePlusWitnessEquiv K w) hW.2.2.2.1 hGeom hCop hCount hm

/-- The complete odd-characteristic even-dimensional orthogonal
exclusion in the ordinary fourth-moment-two branch. -/
theorem no_odd_field_even_orthogonal_socle_of_general_moment_two
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ} (split : Bool)
    (hp₂ : p ≠ 2) (hd : 2^40≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2) : False := by
  by_cases hq : 5≤p^f
  · exact no_odd_field_even_orthogonal_socle_of_fourthMoment_field_ge_five
      ρ hρ A split hp₂ hq hd hModel (Or.inl hm)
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
  exact no_odd_field_three_even_orthogonal_socle_of_moment_two ρ hρ A split hd hModel hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
