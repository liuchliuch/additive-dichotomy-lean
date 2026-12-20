import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalModel
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalSemilinearPlane
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataCoordinateRegular

/-! The full ambient semilinear plane stabilizer excludes every
odd-dimensional orthogonal socle over fields of size at least five. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOddOrthogonalWeights
open Matrix Module QuadraticMap
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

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

/-- In odd dimension, a scalar isometry in the actual derived matrix
group has determinant one and its square is one, so it is trivial. -/
private theorem projectiveProjection_injective_of_odd_dim
    {K : Type} [Field K] {d : ℕ} (hd : Odd d) (h2 : (2:K) ≠ 0)
    {Q : QuadraticForm K (Fin d → K)} (P : HypPair Q)
    (hE : ⁅TauCeti.QuadraticMap.orthogonalGroup Q,TauCeti.QuadraticMap.orthogonalGroup Q⁆ =
      elementaryGroup Q) : Function.Injective (matrixProjectiveProjection Q) := by
  have hBot : matrixDerivedScalars Q = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    obtain ⟨a,ha⟩ := (mem_matrixDerivedScalars_iff Q x).mp hx
    let y := matrixNativeElementaryEquiv Q hE x
    have hy : ∀ v : Fin d → K, y.val v = (a : K) • v := by
      intro v
      rw [show y.val = matrixLinearEquiv x.val from matrixNativeElementaryEquiv_val Q hE x,
        ←ha,scalarMatrixLinearEquiv]
    have hVal : Q (P.e+P.f)=1 := by
      rw [QuadraticMap.map_add Q,P.Q_e,P.Q_f,P.polar_ef]
      simp
    have hSquare : (a:K)^2=1 := by
      have h : Q ((a:K) • (P.e+P.f))=1 := by
        rw [←hy,map_of_mem (elementaryGroup_le_orthogonalGroup Q y.property),hVal]
      rw [QuadraticMap.map_smul,hVal,smul_eq_mul,mul_one] at h
      simpa only [pow_two] using h
    have hdetKer : matrixDerived Q ≤ (Matrix.GeneralLinearGroup.det (n:=Fin d) (R:=K)).ker :=
      Subgroup.commutator_le.2 fun u _ v _ => by
        rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
        exact Commute.all _ _
    have hdet := MonoidHom.mem_ker.mp (hdetKer x.property)
    have hdetK : ((x.val : GL (Fin d) K) : Matrix (Fin d) (Fin d) K).det=1 := by
      rw [←Matrix.GeneralLinearGroup.val_det_apply,hdet,Units.val_one]
    rw [←ha,Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.det_diagonal,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hdetK
    have ha1 : (a:K)=1 := by
      rcases mul_self_eq_one_iff.mp (by simpa only [pow_two] using hSquare) with h|h
      · exact h
      · rw [h,hd.neg_one_pow] at hdetK
        exact (h2 (by linear_combination -hdetK)).elim
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    rw [←ha,show a=1 from Units.ext ha1,map_one]
    rfl
  rw [←MonoidHom.ker_eq_bot_iff]
  change (QuotientGroup.mk' (matrixDerivedScalars Q)).ker=⊥
  rw [QuotientGroup.ker_mk',hBot]

private theorem odd_orthogonal_semilinear_arithmetic
    {q a d N : ℕ} (hq : 5≤q) (ha : 3≤a) (hd : 20≤d)
    (hD : (q-1)*q^(2*a-3)≤d)
    (hM : d*(d-1)-2≤2*N)
    (hN : (N:ℚ)*(((q:ℚ)-1)*((q:ℚ)^2-1))≤(q:ℚ)^(4*a-2)) : False := by
  let x := (q:ℚ)
  let y := (d:ℚ)
  have hx : 5≤x := by
    change (5:ℚ)≤(q:ℚ)
    exact_mod_cast hq
  have hy : 20≤y := by
    change (20:ℚ)≤(d:ℚ)
    exact_mod_cast hd
  have hyN : y*(y-1)-2≤2*(N:ℚ) := by
    have h₁ : 1≤d := by omega
    have h₂ : 2≤d*(d-1) :=
      (by decide : 2≤20*19).trans (Nat.mul_le_mul hd (by omega))
    have h := (show ((d*(d-1)-2:ℕ):ℚ)≤((2*N:ℕ):ℚ) by exact_mod_cast hM)
    rw [Nat.cast_sub h₂,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul] at h
    simpa only [y,Nat.cast_one,Nat.cast_ofNat] using h
  have hLow : (x-1)*x^(2*a-3)≤y := by
    have h := (show (((q-1)*q^(2*a-3):ℕ):ℚ)≤(d:ℚ) by exact_mod_cast hD)
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_pow,Nat.cast_one] at h
    exact h
  have hld : (4/5:ℚ)*x^(2*a-2)≤y := by
    calc
      _ = ((4/5:ℚ)*x)*x^(2*a-3) := by
        rw [show 2*a-2=2*a-3+1 by omega,pow_succ]
        ring
      _ ≤ (x-1)*x^(2*a-3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ y := hLow
  have hSquare : (16/25:ℚ)*x^(4*a-4)≤y^2 := by
    calc
      _ = ((4/5:ℚ)*x^(2*a-2))*((4/5:ℚ)*x^(2*a-2)) := by
        rw [mul_mul_mul_comm,←pow_add,show (2*a-2)+(2*a-2)=4*a-4 by omega]
        norm_num
      _ ≤ y*y := mul_le_mul hld hld (by positivity) (by linarith)
      _ = _ := (pow_two y).symm
  have hIsq : (9/10:ℚ)*y^2≤y*(y-1)-2 := by nlinarith [sq_nonneg (y-20)]
  have hden : (96/125:ℚ)*x^3≤(x-1)*(x^2-1) := by
    have h₅ : 25≤x^2 := by nlinarith [sq_nonneg (x-5)]
    calc
      _ = ((4/5:ℚ)*x)*((24/25:ℚ)*x^2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hScaled : ((N:ℚ)*(96/125:ℚ))*x^3≤x^(4*a-2) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans hN
  rw [show 4*a-2=4*a-5+3 by omega,pow_add] at hScaled
  have hN' : (N:ℚ)*(96/125:ℚ)≤x^(4*a-5) :=
    le_of_mul_le_mul_right hScaled (by positivity)
  have hFinal : (72/125:ℚ)*x^(4*a-4)≤(250/96:ℚ)*x^(4*a-5) := by
    calc
      _ = (9/10:ℚ)*((16/25:ℚ)*x^(4*a-4)) := by ring
      _ ≤ (9/10:ℚ)*y^2 := mul_le_mul_of_nonneg_left hSquare (by norm_num)
      _ ≤ y*(y-1)-2 := hIsq
      _ ≤ 2*(N:ℚ) := hyN
      _ ≤ _ := by linarith
  rw [show 4*a-4=4*a-5+1 by omega,pow_succ,mul_comm (x^(4*a-5)) x,←mul_assoc] at hFinal
  have h := le_of_mul_le_mul_right hFinal (by positivity)
  linarith

theorem odd_orthogonal_semilinear_bounds_from_coprime_kernel
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hd : 3≤Fintype.card ι) (hModel : LieModel A.simpleSubgroup .POmegaOdd a p f)
    (hh : ∀ (K : Type) [Field K] [Finite K], Nat.card K=p^f → (2:K) ≠ 0 →
      (A.simpleSubgroup ≃* StatedProj (StatedOmega (StatedQuadOdd a K))) →
      Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) :
    let q := p^f
    let d := Fintype.card ι
    ∃ N : ℕ, (q-1)*q^(2*a-3)≤d ∧ (q-1)*(q+1)*q^(2*a-4)≤d ∧
      d*(d-1)-2≤2*N ∧
      (FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 → d^2-1≤N) ∧
      (N:ℚ)*(((q:ℚ)-1)*((q:ℚ)^2-1))≤(q:ℚ)^(4*a-2) := by
  have ha₀ : 3≤a := hModel.admissible.2.2.1
  have hStd := hModel.statedClassicalModel_of_ne_zero (by omega)
  have hStdCopy := hStd
  obtain ⟨⟨hp,hf,ha,hp₂⟩,K,hKField,hFin,hK,⟨w⟩⟩ := hStdCopy
  let : Field K := hKField
  let : Finite K := hFin
  let : Fintype K := Fintype.ofFinite K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime_pow (f := f) (by rw [←Nat.card_eq_fintype_card,hK])
  have h2 : (2:K) ≠ 0 := two_ne_zero_of_charP p hp₂
  have hCop := hh K hK h2 w
  let Q := coordinateQuadOdd a K
  let I := coordinateOddIsometry a K
  let P (i : Fin a) := isometricHypPair I (oddPair K i)
  have hP (i j : Fin a) (hij : i.val≠j.val) : (P i).Orth (P j) :=
    isometricHypPair_orth I (oddPair_orth (fun he => hij (congrArg Fin.val he)))
  let P₀ := P ⟨0,by omega⟩
  let P₁ := P ⟨1,by omega⟩
  let P₂ := P ⟨2,by omega⟩
  have h₁ : P₀.Orth P₁ := hP _ _ (by change (0:ℕ)≠1; omega)
  have h₂ : P₀.Orth P₂ := hP _ _ (by change (0:ℕ)≠2; omega)
  have h₁₂ : P₁.Orth P₂ := hP _ _ (by change (1:ℕ)≠2; omega)
  have hQ := (regular_coordinateQuadOdd a K h2 ha).1
  have hE := commutator_coordinateQuadOdd a K h2 ha
  have hGeom : matrixProjectiveImage Q=⊤ := by
    rw [← ((orthogonal_geometry_model_stabilizer_preserving_image A.simpleSubgroup .POmegaOdd
      (.inl rfl) a p f hStd) K hK w).1]
    exact ((OrthogonalTail.orthogonal_geometry_tail_model_point_family_invariant A.simpleSubgroup
      .POmegaOdd (.inl rfl) a p f hStd) K hK).2
  have hProj : Function.Injective (matrixProjectiveProjection Q) :=
    projectiveProjection_injective_of_odd_dim ⟨a,by ring⟩ h2 P₀ hE
  let e := coordinateOddWitnessEquiv K w
  have hUpper := (oddOrthogonal_semilinear_plane_moment_bounds hQ h₁ h₂ h₁₂ hE hGeom
    ρ hρ A e hd hProj hp hCop hm)
  have hCounts := oddOrthogonal_singular_plane_scaled_count_le h2 ha
  rw [card_singularSubspaces_eq I.toLinearEquiv I.map_app 2,hK] at hCounts
  let eN := e.trans ((MulEquiv.ofBijective (matrixProjectiveProjection Q)
    ⟨hProj,matrixProjectiveProjection_surjective Q⟩).symm.trans (matrixNativeElementaryEquiv Q hE))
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
  have hLower := degree_ge_orthogonal_level_patch hQ P₀
    (h₁₂.restrict h1e h1f h2e h2f) π hπ hC hp hCop' σ hσ
  have hDim : 6≤finrank K (Fin (2*a+1)→K) := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  have hLower₂ := degree_ge_orthogonal_two_level_patches hQ P₀
    (h₁₂.restrict h1e h1f h2e h2f) hDim π hπ hC hp hCop' σ hσ
  rw [hK,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    show 2*a+1-4=2*a-3 by omega] at hLower
  rw [hK,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    show 2*a+1-5=2*a-4 by omega] at hLower₂
  rw [Module.finrank_fintype_fun_eq_card] at hLower hLower₂
  refine ⟨Nat.card (singularSubspaces Q 2),hLower,hLower₂,hUpper.1,hUpper.2,?_⟩
  simpa only [Nat.cast_pow] using hCounts

/-- An actual odd-dimensional orthogonal socle over any field of size
at least five is excluded at degree at least twenty, for either of the
small fourth moments and each invariant form sign. -/
theorem no_odd_orthogonal_socle_of_fourthMoment_field_ge_five
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hfield : 5≤p^f) (hd : 20≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup .POmegaOdd a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have ⟨hp,hf,ha,hp₂⟩ := hModel.admissible
  obtain ⟨N,hD,_,hM,_,hN⟩ := odd_orthogonal_semilinear_bounds_from_coprime_kernel
    ρ hρ A (by omega) hModel (by
      intro K _ _ hK h2 e
      exact odd_orthogonal_actual_kernel_coprime A ha hp hp₂ h2 (hK.symm ▸ hfield) e) hm
  exact odd_orthogonal_semilinear_arithmetic hfield ha hd hD hM hN

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
