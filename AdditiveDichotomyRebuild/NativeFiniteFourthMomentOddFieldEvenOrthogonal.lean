import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalProjectivePlane
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalPlaneCount
import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
import CFSG.LieType.Steinberg.CentralExt.POmegaMinusMultiplier
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalPlusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalMinusOuterOrder

/-! The split and nonsplit even-dimensional orthogonal socles in odd
defining characteristic are excluded in sufficiently large fields. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Blueprint.Multiplier CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed
open CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed
open CFSG.RankThree.PerfectCover
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOrthogonalProjectiveWeights
open Module QuadraticMap
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

theorem coprime_actual_orthogonal_kernel_of_multiplier
    {G S T : Type} [Group G] [Finite G] [Group S]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* S) {p : ℕ}
    (m : griessHopfMultiplier S ≃ T) (hp : Nat.Coprime p (Nat.card T)) :
    Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
  let E := socleLift A
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  letI : Group.IsPerfect E := socleLift_perfect A
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hc : π.ker ≤ Subgroup.center E := hker.symm ▸ socleLiftProjection_ker_central A
  have hdvd := Subgroup.card_dvd_of_surjective (hopfMultiplierToKer_surjective π hπ hc)
  rw [hker,←Nat.card_congr (hopfMultiplierEquivGriess S).toEquiv,Nat.card_congr m] at hdvd
  exact hp.of_dvd_right hdvd

theorem card_multiplicative_zmod (n : ℕ) : Nat.card (Multiplicative (ZMod n))=n := by
  exact (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n)).trans
    (Nat.card_zmod n)

theorem coprime_generic_plus_multiplier {a p f : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    Nat.Coprime p (Nat.card (generic .POmegaPlus a p f)) := by
  have h₂ : Nat.Coprime p 2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp₂)
  have h₄ : Nat.Coprime p 4 := by simpa using h₂.pow_right 2
  rw [Nat.card_prod,card_multiplicative_zmod,card_multiplicative_zmod]
  by_cases hq : Even (p^f)
  · simp [genericOrders,hq]
  · by_cases ha : Even a
    · simpa [genericOrders,hq,ha] using h₄
    · simpa [genericOrders,hq,ha] using
        h₄.of_dvd_right (Nat.gcd_dvd_left 4 ((p^f)^a-1))

theorem outer_index_plus_le_24f {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (h : LieModel A.simpleSubgroup .POmegaPlus a p f) :
    A.simpleSubgroup.index ≤ 24*f := by
  have ⟨hf,ha4⟩ : 1 ≤ f ∧ 4 ≤ a := h.admissible.2
  have hStd := h.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
  have ho := (index_dvd_card_outer A).trans (card_outer_dvd_of_pOmegaPlus A.simpleSubgroup hStd)
  have hG : 0<Nat.gcd 4 ((p^f)^a-1) := Nat.gcd_pos_of_pos_left _ (by decide)
  have hX : 0<(if a=4 then 6 else 2 : ℕ) := by split <;> decide
  have hLe := Nat.le_of_dvd (by positivity) ho
  have hG' : Nat.gcd 4 ((p^f)^a-1)≤4 := Nat.gcd_le_left _ (by decide)
  have hX' : (if a=4 then 6 else 2 : ℕ)≤6 := by split <;> decide
  exact hLe.trans ((Nat.mul_le_mul (Nat.mul_le_mul_right f hG') hX').trans_eq (by ring))

private theorem outer_index_minus_le_24f {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (h : LieModel A.simpleSubgroup .POmegaMinus a p f) :
    A.simpleSubgroup.index ≤ 24*f := by
  have ⟨hf,ha4⟩ : 1 ≤ f ∧ 4 ≤ a := h.admissible.2
  have hStd := h.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
  have ho := (index_dvd_card_outer A).trans (card_outer_dvd_of_pOmegaMinus A.simpleSubgroup hStd)
  have hG : 0<Nat.gcd 4 ((p^f)^a+1) := Nat.gcd_pos_of_pos_left _ (by decide)
  have hLe := Nat.le_of_dvd (by positivity) ho
  have hG' : Nat.gcd 4 ((p^f)^a+1)≤4 := Nat.gcd_le_left _ (by decide)
  exact hLe.trans ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right f hG')).trans (by omega))

private theorem odd_field_plane_arithmetic {q a f d : ℕ} (ha : 4≤a)
    (hq : 2≤q) (hBig : 24576*f<q) (hd : 4≤d)
    (hD : (q-1)*q^(2*a-4)≤d)
    (hI : d*(d-1)-2≤2*((24*f)*(64*q^(4*a-7)))) : False := by
  have h₁ : q^(2*a-3)≤2*d := by
    calc
      _ = q*q^(2*a-4) := by rw [show 2*a-3=2*a-4+1 by omega,pow_succ,mul_comm]
      _ ≤ (2*(q-1))*q^(2*a-4) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((q-1)*q^(2*a-4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have h₂ : q^(4*a-6)≤4*d^2 := by
    calc
      _ = q^(2*a-3)*q^(2*a-3) := by rw [←pow_add]; congr 1; omega
      _ ≤ (2*d)*(2*d) := Nat.mul_le_mul h₁ h₁
      _ = _ := by ring
  have hsub : 1≤d := by omega
  have hmul : 2≤d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 3≤d-1 by omega)
    omega
  have h₃ : d^2≤2*(d*(d-1)-2) := by
    zify [hsub,hmul]
    have hd' : (4:ℤ)≤d := by exact_mod_cast hd
    nlinarith
  have h₄ : q^(4*a-6)≤(24576*f)*q^(4*a-7) :=
    calc
      _ ≤ 4*d^2 := h₂
      _ ≤ 4*(2*(d*(d-1)-2)) := Nat.mul_le_mul_left _ h₃
      _ ≤ 4*(2*(2*((24*f)*(64*q^(4*a-7))))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI)
      _ = _ := by ring
  rw [show 4*a-6=4*a-7+1 by omega,pow_succ,mul_comm (q^(4*a-7)) q] at h₄
  exact (not_le_of_gt hBig) (Nat.le_of_mul_le_mul_right h₄ (by positivity))

private theorem no_projective_orthogonal_odd_field_model
    {G ι K V : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {a p f : ℕ} [CharP K p]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (ha : 4≤a) (hp : p.Prime) (hp₂ : p ≠ 2) (hK : Nat.card K=p^f)
    (hd : 4≤Fintype.card ι) (hq : 24576*f<p^f) (hDim : finrank K V=2*a)
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    {P₀ P₁ P₂ : HypPair Q} (h₁ : P₀.Orth P₁) (h₂ : P₀.Orth P₂) (h₁₂ : P₁.Orth P₂)
    (e : A.simpleSubgroup ≃* ProjElementary Q)
    (hCop : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
    (hOuter : A.simpleSubgroup.index≤24*f)
    (hPlane : Nat.card (singularSubspaces Q 2)≤64*Nat.card K^(4*a-7))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have hUpper := (projectiveOrthogonal_plane_moment_bounds hQ h₁ h₂ h₁₂ ρ hρ A e
    (by omega) hp hp₂ hCop hm).1
  rw [hK] at hPlane
  have hI := hUpper.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hOuter hPlane))
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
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
  have hD := degree_ge_projective_orthogonal_level_patch hQ P₀
    (h₁₂.restrict h1e h1f h2e h2f) π hπ hC hp hp₂ hCop' σ hσ
  rw [hK,hDim,Module.finrank_fintype_fun_eq_card] at hD
  have hq₂ : 2≤p^f := hK ▸ Finite.one_lt_card
  exact odd_field_plane_arithmetic ha hq₂ hq hd hD hI

/-- Both actual even-dimensional orthogonal signs are excluded in
every admissible rank over large odd fields. -/
theorem no_large_odd_field_even_orthogonal_socle_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ} (split : Bool)
    (hp₂ : p ≠ 2) (hq : 24576*f<p^f) (hd : 4≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup (if split then .POmegaPlus else .POmegaMinus) a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have ⟨hpPrime,hfpos,ha4⟩ : p.Prime ∧ 1 ≤ f ∧ 4 ≤ a := by
    cases split <;> exact hModel.admissible
  have hpge2 : 2 ≤ p := hpPrime.two_le
  cases split
  · have hOut := outer_index_minus_le_24f A hModel
    obtain ⟨⟨hp,hf,ha⟩,K,hField,hFinite,hK,b,c,hIrr,⟨e⟩⟩ :=
      hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : Fact p.Prime := ⟨hp⟩
    let : CharP K p := charP_of_card_eq_prime_pow (f:=f) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK4 : 4≤Nat.card K := by rw [hK]; omega
    obtain ⟨_,⟨m⟩⟩ := pomegaMinus_hopfMultiplier (n := a) (p := p) (f := f) ha hIrr hK hK4
    have h₄ : Nat.Coprime p 4 := by
      simpa using (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp₂)).pow_right 2
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := p) A e m.toEquiv
      (by rw [card_multiplicative_zmod]; exact h₄.of_dvd_right (Nat.gcd_dvd_left _ _))
    let P (i : Fin (a-1)) := minusPair K b c i
    have hP (i j : Fin (a-1)) (hij : i.val≠j.val) : (P i).Orth (P j) :=
      minusPair_orth (fun h => hij (congrArg Fin.val h))
    exact no_projective_orthogonal_odd_field_model (a := a) (p := p) (f := f)
      (Q := quadMinus a K b c) ρ hρ A ha hp hp₂ hK hd hq
      (by rw [CFSG.GroupTheory.WeirSylow.finrank_quadMinus_space (by omega : 1≤a)])
      (nondegenerate_polarBilin_quadMinus_of_finite a K hIrr)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (e.trans (statedProjEquiv (coe_quadMinus a K b c) (commutator_orthogonalGroup_quadMinus ha hIrr)))
      hCop hOut (nonsplit_singular_plane_count_le (K := K) (a := a) ha hIrr) hm
  · have hOut := outer_index_plus_le_24f A hModel
    obtain ⟨⟨hp,hf,ha⟩,K,hField,hFinite,hK,⟨e⟩⟩ :=
      hModel.statedClassicalModel_of_ne_zero (by omega : a ≠ 0)
    let : Field K := hField
    let : Finite K := hFinite
    let : Fintype K := Fintype.ofFinite K
    let : Fact p.Prime := ⟨hp⟩
    let : CharP K p := charP_of_card_eq_prime_pow (f:=f) (by rw [←Nat.card_eq_fintype_card,hK])
    have hK4 : 4≤Nat.card K := by rw [hK]; omega
    obtain ⟨_,⟨m⟩⟩ := pomegaPlus_hopfMultiplier (n := a) (p := p) (f := f)
      (by omega : 3≤a) hK hK4
    have hCop := coprime_actual_orthogonal_kernel_of_multiplier (p := p) A e m.toEquiv
      (coprime_generic_plus_multiplier (a:=a) (f:=f) hp hp₂)
    let P (i : Fin a) := plusPair K i
    have hP (i j : Fin a) (hij : i.val≠j.val) : (P i).Orth (P j) :=
      plusPair_orth (fun h => hij (congrArg Fin.val h))
    exact no_projective_orthogonal_odd_field_model (a := a) (p := p) (f := f)
      (Q := quadPlus a K) ρ hρ A ha hp hp₂ hK hd hq
      (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,←two_mul])
      (nondegenerate_polarBilin_quadPlus a K)
      (hP ⟨0,by omega⟩ ⟨1,by omega⟩ (by decide : (0 : ℕ) ≠ 1))
      (hP ⟨0,by omega⟩ ⟨2,by omega⟩ (by decide : (0 : ℕ) ≠ 2))
      (hP ⟨1,by omega⟩ ⟨2,by omega⟩ (by decide : (1 : ℕ) ≠ 2))
      (e.trans (statedProjEquiv (coe_quadPlus a K)
        (commutator_orthogonalGroup_quadPlus (n := a) (K := K) (by omega : 3 ≤ a))))
      hCop hOut (split_singular_plane_count_le (K := K) (a := a) ha) hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
