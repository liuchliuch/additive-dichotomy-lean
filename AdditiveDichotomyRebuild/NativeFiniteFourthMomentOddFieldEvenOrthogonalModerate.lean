import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddFieldEvenOrthogonal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalProjectiveSemilinear
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSL2Orders
import CFSG.ClassicalInvolution.Orders.Classical
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbitModel
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

/-! In odd characteristic the full semilinear plane count excludes
both actual even orthogonal signs over every field of size at least
five. The finite split rank-four triality boundary is bounded by order. -/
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

private theorem odd_singular_plane_expression
    (q : ℚ) (hq : 5 ≤ q) {i j k l a : ℕ} (ha : 4 ≤ a)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hexp : i+j+k+l = 4*a-4) :
    ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1))/((q-1)*(q^2-1)) ≤ (3/2 : ℚ)*q^(4*a-7) := by
  have hq0 : 0 < q := by linarith
  have hq3 : 25 ≤ q^2 := by
    calc
      25 = (5:ℚ)^2 := by norm_num
      _ ≤ q^2 := by gcongr
  have hpow (n : ℕ) (hn : 2 ≤ n) : 25 ≤ q^n :=
    hq3.trans (pow_le_pow_right₀ (by linarith) hn)
  have hplus (n : ℕ) (hn : 2 ≤ n) : q^n+1 ≤ (26/25 : ℚ)*q^n := by
    linarith [hpow n hn]
  have hminus (n : ℕ) (hn : 2 ≤ n) : 0 ≤ q^n-1 := by
    linarith [hpow n hn]
  have hN :
      ((q^i-1)*(q^j+1))*((q^k-1)*(q^l+1)) ≤ (676/625 : ℚ)*q^(4*a-4) := by
    calc
      _ ≤ (q^i*((26/25 : ℚ)*q^j))*(q^k*((26/25 : ℚ)*q^l)) := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) (hplus j hj) (by positivity) (by positivity)
        · exact mul_le_mul (by linarith) (hplus l hl) (by positivity) (by positivity)
        · exact mul_nonneg (hminus k hk) (by positivity)
        · positivity
      _ = (676/625 : ℚ)*q^(i+j+k+l) := by simp only [pow_add]; ring
      _ = _ := by rw [hexp]
  have hD : (96/125 : ℚ)*q^3 ≤ (q-1)*(q^2-1) := by
    calc
      _ = ((4/5 : ℚ)*q)*((24/25 : ℚ)*q^2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDpos : 0 < (q-1)*(q^2-1) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hDpos).mpr
  have hp : q^(4*a-4) = q^(4*a-7)*q^3 := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (676/625 : ℚ)*q^(4*a-4) := hN
    _ ≤ (144/125 : ℚ)*q^(4*a-4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((3/2 : ℚ)*q^(4*a-7))*((96/125 : ℚ)*q^3) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The split singular-plane count is at most three halves of its leading power. -/
private theorem split_singular_plane_count_ge_five {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 5 ≤ Nat.card K) :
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
    exact odd_singular_plane_expression _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 2)
  rw [← mul_assoc,show (2:ℚ)*(3/2)=3 by norm_num] at hScaled
  exact_mod_cast hScaled

/-- The nonsplit count has the same uniform leading-power estimate. -/
private theorem nonsplit_singular_plane_count_ge_five {K : Type} [Field K] [Finite K] {a : ℕ}
    (ha : 4 ≤ a) (hK : 5 ≤ Nat.card K) {b c : K}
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
    exact odd_singular_plane_expression _ (by exact_mod_cast hK) ha
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hScaled := mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℚ) ≤ 2)
  rw [← mul_assoc,show (2:ℚ)*(3/2)=3 by norm_num] at hScaled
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

private theorem odd_field_semilinear_arithmetic {q a d r : ℕ}
    (hq : 5≤q) (ha : 4≤a) (hd : 20≤d) (hr : 18750*r<5184*q)
    (hD : (q-1)*(q+1)*q^(2*a-5)≤d)
    (hM : d*(d-1)-2≤r*(3*q^(4*a-7))) : False := by
  have hq1 : 1≤q := by omega
  have hfac : 24*q^2≤25*((q-1)*(q+1)) := by
    zify [hq1]
    have hqZ : (5:ℤ)≤q := by exact_mod_cast hq
    nlinarith [sq_nonneg ((q:ℤ)-5)]
  have hl : 24*q^(2*a-3)≤25*d := by
    calc
      _ = (24*q^2)*q^(2*a-5) := by rw [show 2*a-3=2+(2*a-5) by omega,pow_add]; ring
      _ ≤ (25*((q-1)*(q+1)))*q^(2*a-5) := Nat.mul_le_mul_right _ hfac
      _ = 25*((q-1)*(q+1)*q^(2*a-5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have hl₂ : 576*q^(4*a-6)≤625*d^2 := by
    calc
      _ = (24*q^(2*a-3))*(24*q^(2*a-3)) := by
        rw [show 4*a-6=(2*a-3)+(2*a-3) by omega,pow_add]
        ring
      _ ≤ (25*d)*(25*d) := Nat.mul_le_mul hl hl
      _ = _ := by ring
  have hnd : 2≤d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 19≤d-1 by omega)
    omega
  have hsub : 1≤d := by omega
  have hsquare : 9*d^2≤10*(d*(d-1)-2) := by
    zify [hsub,hnd]
    have hd' : (20:ℤ)≤d := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d:ℤ)-20)]
  have hBig : (5184*q)*q^(4*a-7)≤(18750*r)*q^(4*a-7) := calc
    _ = 9*(576*q^(4*a-6)) := by rw [show 4*a-6=4*a-7+1 by omega,pow_succ]; ring
    _ ≤ 9*(625*d^2) := Nat.mul_le_mul_left _ hl₂
    _ = 625*(9*d^2) := by ring
    _ ≤ 625*(10*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hsquare
    _ = 6250*(d*(d-1)-2) := by ring
    _ ≤ 6250*(r*(3*q^(4*a-7))) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
  exact (not_le_of_gt hr) (Nat.le_of_mul_le_mul_right hBig (by positivity))

private theorem no_small_field_rank_four_odd_split
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp₂ : p ≠ 2) (hq : p^f<11) (hd : 2^40≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup .POmegaPlus 4 p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4) : False := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hf : f≤3 := by
    by_contra! hf
    have hx := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤f by omega)).trans
      (Nat.pow_le_pow_left hModel.admissible.1.two_le f)
    omega
  have hStd := hModel.statedClassicalModel_of_ne_zero (by decide)
  have hCard := (card_statedClassicalModel_of_ne_two hp₂ hStd).2.2.2.2.1 rfl
  have hS : Nat.card A.simpleSubgroup≤(2:ℕ)^120 := by
    rw [hCard]
    generalize p^f=q at hq ⊢
    interval_cases q <;> decide
  have hI := outer_index_plus_le_24f A hModel
  have hI' : A.simpleSubgroup.index≤72 := by omega
  have hQ : Nat.card (G ⧸ Subgroup.center G)≤(2:ℕ)^128 := by
    rw [←A.simpleSubgroup.card_mul_index]
    exact (Nat.mul_le_mul hS hI').trans (by decide)
  have h := degree_pow_four_le_moment_mul_projective_order ρ hm
  have hd' : (2:ℝ)^40≤(Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hQ' : (Nat.card (G ⧸ Subgroup.center G):ℝ)≤(2:ℝ)^128 := by exact_mod_cast hQ
  have h' := (pow_le_pow_left₀ (by positivity) hd' 4).trans (h.trans
    ((mul_le_mul_of_nonneg_right hm.le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hQ' (by norm_num))))
  norm_num at h'

private theorem no_odd_field_semilinear_model
    {G ι K : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] {a p f r : ℕ} [CharP K p]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (ha : 4≤a) (hp : p.Prime) (hp₂ : p ≠ 2) (hK : Nat.card K=p^f)
    (hd : 20≤Fintype.card ι) (hq : 5≤p^f) (hr : 18750*r<5184*p^f)
    {Q : QuadraticForm K (Fin (2*a) → K)}
    (hQ : (polarBilin Q).Nondegenerate)
    {P₀ P₁ P₂ : HypPair Q} (h₁ : P₀.Orth P₁) (h₂ : P₀.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (e : A.simpleSubgroup ≃* matrixProjectiveDerived Q)
    (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,TauCeti.QuadraticMap.orthogonalGroup Q⁆ =
      elementaryGroup Q) (hGeom : (matrixProjectiveImage Q).index≤r)
    (hCop : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
    (hPlane : 2*Nat.card (singularSubspaces Q 2)≤3*Nat.card K^(4*a-7))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have hUpper := (projectiveOrthogonal_semilinear_plane_moment_bounds hQ h₁ h₂ h₁₂
    hE r hGeom ρ hρ A e (by omega) hp hp₂ hCop hm).1
  rw [hK] at hPlane
  have hM := hUpper.trans ((show 2*(r*Nat.card (singularSubspaces Q 2)) =
      r*(2*Nat.card (singularSubspaces Q 2)) by ring).le.trans
    (Nat.mul_le_mul_left r hPlane))
  let eN := e.trans (matrixNativeProjectiveEquiv Q hE)
  let π := eN.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := eN.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact eN.map_eq_one_iff
  have hC : π.ker≤Subgroup.center (socleLift A) := hker.symm ▸ socleLiftProjection_ker_central A
  have hCop' : Nat.Coprime p (Nat.card π.ker) := hker.symm ▸ hCop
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
    (h₁₂.restrict h1e h1f h2e h2f) hDim π hπ hC hp hp₂ hCop' σ hσ
  rw [hK,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hD
  rw [Module.finrank_fintype_fun_eq_card] at hD
  exact odd_field_semilinear_arithmetic hq ha hd hr hD hM

/-- For arbitrary sufficiently large complex degree, both actual
even-dimensional signs in odd characteristic are excluded at every
defining field size at least five. -/
theorem no_odd_field_even_orthogonal_socle_of_fourthMoment_field_ge_five
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ} (split : Bool)
    (hp₂ : p ≠ 2) (hq : 5≤p^f) (hd : 2^40≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have ⟨hpPrime,hfpos,ha4⟩ : p.Prime ∧ 1 ≤ f ∧ 4 ≤ a := by
    cases split <;> exact hModel.admissible
  have hpge2 : 2 ≤ p := hpPrime.two_le
  cases split
  · have hStd := hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    have hWitness := hStd
    obtain ⟨⟨hp,hf,ha⟩,K,hField,hFinite,hK,b,c,hIrr,⟨w⟩⟩ := hWitness
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : Fact p.Prime := ⟨hp⟩
    let : CharP K p := charP_of_card_eq_prime_pow (f:=f) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK4 : 4≤Nat.card K := by rw [hK]; omega
    obtain ⟨_,⟨m⟩⟩ := pomegaMinus_hopfMultiplier (n := a) (p := p) (f := f) ha hIrr hK hK4
    have h₄ : Nat.Coprime p 4 := by
      simpa using (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp₂)).pow_right 2
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := p) A w m.toEquiv
      (by rw [card_multiplicative_zmod]; exact h₄.of_dvd_right (Nat.gcd_dvd_left _ _))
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
        (.inr (.inr rfl)) a p f hStd) ha1 K hK b c hIrr w).1]
      exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant A.simpleSubgroup
        .POmegaMinus (.inr rfl) a p f hStd) ha1 K hK b c hIrr).2
    have hCount := nonsplit_singular_plane_count_ge_five (K := K) (a := a) ha (hK.symm ▸ hq) hIrr
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact no_odd_field_semilinear_model (a := a) (p := p) (f := f) (r := 1) (Q := Q)
      ρ hρ A ha hp hp₂ hK (by omega : 20 ≤ Fintype.card ι) hq
      (by omega : 18750*1<5184*p^f)
      hW.2.1 (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinateMinusWitnessEquiv K ha1 b c w) hW.2.2.2.1
      (by rw [hGeom,Subgroup.index_top]) hCop hCount hm
  · by_cases hSmall : a=4 ∧ p^f<11
    · obtain ⟨rfl,hSmall⟩ := hSmall
      exact no_small_field_rank_four_odd_split ρ A hp₂ hSmall hd hModel
        (by rcases hm with h | ⟨_,_,_,h⟩ <;> rw [h] <;> norm_num)
    have hStd := hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    have hWitness := hStd
    obtain ⟨⟨hp,hf,ha⟩,K,hField,hFinite,hK,⟨w⟩⟩ := hWitness
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : Fact p.Prime := ⟨hp⟩
    let : CharP K p := charP_of_card_eq_prime_pow (f:=f) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK4 : 4≤Nat.card K := by rw [hK]; omega
    obtain ⟨_,⟨m⟩⟩ := pomegaPlus_hopfMultiplier (n := a) (p := p) (f := f)
      (by omega : 3≤a) hK hK4
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := p) A w m.toEquiv
      (coprime_generic_plus_multiplier (a:=a) (f:=f) hp hp₂)
    let Q := coordinateQuadPlus a K
    let I := coordinatePlusIsometry a K
    let P (i : Fin a) := isometricHypPair I (plusPair K i)
    have hP (i j : Fin a) (hij : i.val≠j.val) : (P i).Orth (P j) :=
      isometricHypPair_orth I (plusPair_orth (fun h => hij (congrArg Fin.val h)))
    have hW := coordinate_model_witness_plus hStd K hK w
    let r : ℕ := if a=4 then 3 else 1
    have hGeom : (matrixProjectiveImage Q).index≤r := by
      by_cases ha₄ : a=4
      · subst a
        change (matrixProjectiveImage (coordinateQuadPlus 4 K)).index≤(if (4:ℕ)=4 then 3 else 1)
        simp only [if_pos rfl]
        rcases index_matrixProjectiveImage_plus_four hStd K hK w with h|h <;> rw [h] <;> decide
      · have htop : matrixProjectiveImage Q=⊤ := by
          change matrixProjectiveImage (coordinateQuadPlus a K)=⊤
          rw [←((orthogonal_geometry_model_stabilizer_preserving_image A.simpleSubgroup .POmegaPlus
            (.inr (.inl rfl)) a p f hStd) K hK w).1]
          exact (orthogonal_geometry_plus_point_family_orbit (n := a) hStd hK w).2.2.2.2.1
            (by omega : 5 ≤ a)
        rw [htop,Subgroup.index_top,show r=1 by simp [r,ha₄]]
    have hr : 18750*r<5184*p^f := by
      by_cases ha₄ : a=4
      · have hq₁₁ : 11≤p^f := by omega
        simp only [r,ha₄,if_pos,show (18750:ℕ)*3=56250 by decide]
        omega
      · simp only [r,if_neg ha₄,mul_one]
        omega
    have hCount := split_singular_plane_count_ge_five (K := K) (a := a) ha (hK.symm ▸ hq)
    rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2] at hCount
    exact no_odd_field_semilinear_model (a := a) (p := p) (f := f) (r := r) (Q := Q)
      ρ hρ A ha hp hp₂ hK (by omega : 20 ≤ Fintype.card ι) hq hr
      hW.2.1 (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (coordinatePlusWitnessEquiv K w) hW.2.2.2.1 hGeom hCop hCount hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
