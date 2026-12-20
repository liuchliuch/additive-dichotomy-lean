import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootOrbit
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2PrimeLine
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The actual general-moment form branch for good odd characteristic
(G_2) over a proper field extension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives
open Module Matrix Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem g2_form_dimension_incompatible {q d w : ℚ}
    (hq : 5 ≤ q) (hd : q^2*(q-1) ≤ d)
    (hw : d*(d-1)/2-1 ≤ w) (hCap : 4*w ≤ q^6-1) : False := by
  have hq0 : 0 ≤ q := by linarith
  have h100 : 100 ≤ d := by
    have ha : (25:ℚ) ≤ q^2 := by nlinarith [sq_nonneg (q-5)]
    calc
      (100 : ℚ) = 25*4 := by norm_num
      _ ≤ q^2*(q-1) := mul_le_mul ha (show (4:ℚ) ≤ q-1 by linarith)
        (by norm_num : (0:ℚ) ≤ 4) (sq_nonneg q)
      _ ≤ d := hd
  have hDlo : 4*q^3/5 ≤ d := by
    apply le_trans _ hd
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q/5-1 by linarith)]
  have hDs := mul_le_mul hDlo hDlo (show 0 ≤ 4*q^3/5 by positivity) (show 0 ≤ d by linarith)
  have hDprod := mul_le_mul_of_nonneg_left (show (9/10:ℚ)*d ≤ d-1 by linarith)
    (show 0 ≤ d by linarith)
  have hQ6 : (100:ℚ) ≤ q^6 :=
    (by norm_num : (100:ℚ) ≤ 5^6).trans (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 5) hq 6)
  nlinarith

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual moment-three representation over good odd defining
characteristic excludes a (G_2(p^f)) socle for every (fge2). -/
theorem no_g2_good_odd_extension_of_general_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι)
    (B : Mat ι) (hB₀ : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hp₅ : 5 ≤ p) (hf₂ : 2 ≤ f)
    (hM : LieModel A.simpleSubgroup .G2 0 p f) : False := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hM.admissible.1
  have hf : 1 ≤ f := by omega
  have hq₅ : 5 ≤ p^f := hp₅.trans (Nat.le_self_pow (by omega) p)
  have hLow := degree_lower_actual_g2 ρ hρ A (by omega) hq₅ hM
  have hd₃ : 3 ≤ Fintype.card ι := by
    have hqSq : 1 ≤ (p^f)^2 := Nat.one_le_pow _ _ (by omega)
    have hFour : 4 ≤ (p^f)^2*(p^f-1) := by
      simpa only [one_mul] using Nat.mul_le_mul hqSq (show 4 ≤ p^f-1 by omega)
    exact (by decide : 3 ≤ 4).trans (hFour.trans hLow)
  obtain ⟨K,_,_,hK,e,C,hC⟩ := g2_actual_lift_model A hq₅ hM
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hK
  let i : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hiNat (r : ZMod p) : i r=(r.val:K) := by
    calc
      i r = i (r.val : ZMod p) := congrArg i (ZMod.natCast_zmod_val r).symm
      _ = (r.val : K) := map_natCast i _
  let β := (socleLift A).subtype.comp C.toMonoidHom
  let u := matrixUnitHom ρ
  let σ := (MultiplicityBellForms.representation ρ).comp β
  have hσ_apply (x : adjointGroup .G2 K) :
      σ x = Matrix.toLin' (ρ (β x)).val := rfl
  have hσ : Function.Injective σ := by
    intro x y he
    apply C.injective
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective he
  have hn : σ (g2Root 7 (1:K)) ≠ 1 := by
    intro he
    have h1 := hσ (he.trans σ.map_one.symm)
    rw [← g2Root_zero 7] at h1
    exact one_ne_zero (g2Root_injective (by decide) h1)
  have hlt : p < Nat.card K := by
    rw [hK]
    calc
      p = p^1 := (pow_one p).symm
      _ < p^f := Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨⟨b,rfl⟩,hsign⟩ := moment_three_actual_form_unit_and_sign ρ hd B hB₀ hB hm
  obtain ⟨s,hs,hsb⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      (b : Mat ι).transpose = (s:ℂ) • (b : Mat ι) := by
    rcases hsign with hs | hs
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hs⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hs⟩
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep u b hB
  letI : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd₃ b hsC hsb hB hm
  let d := Fintype.card ι
  have hDim : (finrank ℂ W.toSubmodule:ℚ) = (d:ℚ)*((d:ℚ)+(s:ℚ))/2-1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact finrank_formFixedTraceless b hsC₂ hsb
  have hMin : (d:ℚ)*((d:ℚ)-1)/2-1 ≤ (finrank ℂ W.toSubmodule:ℚ) := by
    rw [hDim]
    have hsQ : (-1:ℚ) ≤ s := by rcases hs with rfl | rfl <;> norm_num
    nlinarith [mul_nonneg (show (0:ℚ) ≤ d by positivity) (show (0:ℚ) ≤ (s:ℚ)+1 by linarith)]
  let M (t : K) : Mat ι := ∑ r : ZMod p, (ρ (β (g2Root 7 (i r*t)))).val
  have hAdj (t : K) : formAdjoint b (M t) = M t := by
    have he (r : ZMod p) : formAdjoint b (ρ (β (g2Root 7 (i r*t)))).val =
        (ρ (β (g2Root 7 (i (-r)*t)))).val := by
      change formAdjoint b (u (β (g2Root 7 (i r*t))) : Mat ι) = _
      rw [formAdjoint_representation u b hB,← map_inv β,g2Root_inv,map_neg,neg_mul] <;> rfl
    simp only [M,map_sum,he]
    exact (Equiv.neg (ZMod p)).bijective.sum_comp
      (fun r => (ρ (β (g2Root 7 (i r*t)))).val)
  have haW (t : K) : (traceFree (M t)).val ∈ W.toSubmodule := by
    apply (mem_formFixedTraceless b _).mpr
    refine ⟨(traceFree _).property,?_⟩
    change formAdjoint b (M t-(Matrix.trace (M t)/(d:ℂ)) • 1) =
      M t-(Matrix.trace (M t)/(d:ℂ)) • 1
    rw [map_sub,map_smul,formAdjoint_one,hAdj]
  let a (t : K) : W.toSubmodule := ⟨(traceFree (M t)).val,haW t⟩
  have ha : a 1 ≠ 0 := by
    intro he
    have hSc : M 1 = (Matrix.trace (M 1)/(d:ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val he)
    have hx := congrArg Matrix.toLin' hSc
    have hLin : (∑ r : ZMod p, σ (g2Root 7 (i r))) =
        (Matrix.trace (M 1)/(d:ℂ)) • (1 : Module.End ℂ (ι → ℂ)) := by
      simpa only [hσ_apply,M,mul_one,map_sum,map_smul,Matrix.toLin'_one,
        Module.End.one_eq_id] using hx
    exact g2_prime_line_nonscalar hlt σ hn (Matrix.trace (M 1)/(d:ℂ)) hLin
  have hStep (g : G) (x y : K) (he : g*β (g2Root 7 x)*g⁻¹ = β (g2Root 7 y)) :
      conjugationRepresentation u g (ρ (β (g2Root 7 x))).val = (ρ (β (g2Root 7 y))).val := by
    change (u g : Mat ι)*(u (β (g2Root 7 x)) : Mat ι)*(↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,he] <;>
      exact matrixUnitHom_val ρ _
  have hEach (g g' : G) (x : K)
      (he : g*β (g2Root 7 x)*g⁻¹ = g'*β (g2Root 7 x)*g'⁻¹) :
      conjugationRepresentation u g (ρ (β (g2Root 7 x))).val =
        conjugationRepresentation u g' (ρ (β (g2Root 7 x))).val := by
    change (u g : Mat ι)*(u (β (g2Root 7 x)) : Mat ι)*(↑(u g)⁻¹ : Mat ι) =
      (u g' : Mat ι)*(u (β (g2Root 7 x)) : Mat ι)*(↑(u g')⁻¹ : Mat ι)
    simp only [← Units.val_mul,← map_inv,← map_mul,he]
  have hInner (g : G) : ∃ x : adjointGroup .G2 K,
      W.toRepresentation g (a 1) = W.toRepresentation (β x) (a 1) := by
    obtain ⟨x,hx⟩ := g2_root_actual_conjugates_of_field_fixed A hp hp₅ hf hK e C hC g
    have hF (r : ZMod p) (η : K ≃+* K) : η (i r)=i r := by rw [hiNat,map_natCast]
    have he (r : ZMod p) : g*β (g2Root 7 (i r))*g⁻¹ =
        β x * β (g2Root 7 (i r)) * (β x)⁻¹ := by
      rw [← map_inv,← map_mul,← map_mul]
      exact hx (i r) (hF r)
    have hAverage : conjugationRepresentation u g (M 1) =
        conjugationRepresentation u (β x) (M 1) := by
      simp only [M,mul_one,map_sum]
      exact Finset.sum_congr rfl fun r _ => hEach g (β x) (i r) (he r)
    refine ⟨x,Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (M 1)).val =
      conjugationRepresentation (matrixUnitHom ρ) (β x) (traceFree (M 1)).val
    rw [traceFree_conjugation ρ g (M 1),traceFree_conjugation ρ (β x) (M 1)]
    exact congrArg (fun X : Mat ι => (traceFree X).val) hAverage
  have hPar (r : g2HighestParabolic K) :
      ∃ t : Kˣ, W.toRepresentation (β r.val) (a 1) = a (t:K) := by
    obtain ⟨t,ht⟩ := g2HighestParabolic_moves_root r
    have he (j : ZMod p) :
        β r.val * β (g2Root 7 (i j)) * (β r.val)⁻¹ = β (g2Root 7 (i j*(t:K))) := by
      rw [← map_inv,← map_mul,← map_mul,ht,mul_comm (t:K)]
    have hAverage : conjugationRepresentation u (β r.val) (M 1) = M (t:K) := by
      simp only [M,mul_one,map_sum]
      exact Finset.sum_congr rfl fun j _ => hStep (β r.val) (i j) (i j*(t:K)) (he j)
    refine ⟨t,Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) (β r.val) (traceFree (M 1)).val =
      (traceFree (M (t:K))).val
    rw [traceFree_conjugation ρ (β r.val) (M 1)]
    exact congrArg (fun X : Mat ι => (traceFree X).val) hAverage
  let iU : (ZMod p)ˣ →* Kˣ := Units.map i.toMonoidHom
  let J := iU.range
  have hJ : Nat.card J = p-1 := by
    have hI : Function.Injective iU := fun x y he =>
      Units.ext (i.injective (congrArg Units.val he))
    rw [Nat.card_congr (MonoidHom.ofInjective hI).toEquiv.symm,Nat.card_units,
      Nat.card_eq_fintype_card,ZMod.card]
  have hFix (s t : Kˣ) (ht : t∈J) : a (↑(s*t):K) = a (s:K) := by
    obtain ⟨v,rfl⟩ := ht
    let F := Equiv.mulLeft₀ (v : ZMod p) v.ne_zero
    have hM : M (↑(s*iU v):K) = M (s:K) := by
      unfold M
      have h' (j : ZMod p) : i j * (↑(s*iU v):K) = i (F j) * (s:K) := by
        change i j * ((s:K)*i (v:ZMod p)) = i ((v:ZMod p)*j)*(s:K)
        rw [map_mul]
        ring
      simp only [h']
      exact F.bijective.sum_comp (fun j => (ρ (β (g2Root 7 (i j*(s:K))))).val)
    simp only [a,hM]
  have hUpper := g2_component_root_orbit_bound W.toRepresentation β J a ha hInner hPar hFix
  rw [hJ] at hUpper
  let q := Nat.card K
  have hP : 4 * finrank ℂ W.toSubmodule ≤ q^6-1 :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ p-1)).trans hUpper
  rw [← hK] at hLow hq₅
  have hq₁ : 1 ≤ q := by omega
  have hq₆ : 1 ≤ q^6 := Nat.one_le_pow _ _ hq₁
  have hq' : (5:ℚ) ≤ q := by exact_mod_cast hq₅
  have hLow' : (q:ℚ)^2*((q:ℚ)-1) ≤ d := by exact_mod_cast hLow
  have hP' : 4*(finrank ℂ W.toSubmodule:ℚ) ≤ (q:ℚ)^6-1 := by exact_mod_cast hP
  exact g2_form_dimension_incompatible hq' hLow' hMin hP'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
