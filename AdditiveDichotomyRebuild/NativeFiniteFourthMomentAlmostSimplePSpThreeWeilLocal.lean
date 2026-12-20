import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpThreeOuter
import CFSG.FeitThompson.Representations.ExtraspecialCentralCharacterUniqueness

/-! An actual Schrödinger basis on the nonlinear constituent of the
prime-three line radical. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.FeitThompson CFSG.FeitThompson.ExtraspecialWeight
open CFSG.RankThree.PartOne.KCSpFull CFSG.LocalAnalysis.ComponentInitial
open NativeResidualAlmostSimple Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false

/-- The coset coordinates of induction from an abelian polarization,
with the actual coefficient of every represented group element. -/
structure SchrodingerCosetBasis {P V : Type*} [Group P] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ P V) (d : ℕ) where
  polarization : Subgroup P
  normal : polarization.Normal
  abelian : IsMulCommutative polarization
  center_le : Subgroup.center P ≤ polarization
  index_eq : polarization.index = d
  weight : polarization →* ℂˣ
  center_weight_ne_one : centerChar center_le weight ≠ 1
  basis : Module.Basis (P ⧸ polarization) ℂ V
  action : ∀ (g : P) (q : P ⧸ polarization),
    let q' : P ⧸ polarization := QuotientGroup.mk (g * Quotient.out q)
    ∃ y : polarization, y.val = (Quotient.out q')⁻¹ * (g * Quotient.out q) ∧
      σ g (basis q) = (weight y : ℂ) • basis q'

private theorem schrodingerCosetBasis_of_nontrivial_center
    {P V : Type*} [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (hP : CFSG.IsExtraspecialPGroup 3 P) (hCard : Nat.card P = 3^(1+2*r))
    (σ : Representation ℂ P V) (hσ : σ.IsIrreducible)
    (z : Subgroup.center P) (hz : σ z.val ≠ 1) :
    Nonempty (SchrodingerCosetBasis σ (3^r)) := by
  classical
  have : FiniteDimensional ℂ V := finiteDimensional_of_isIrreducible hσ
  have hp : Nat.Prime 3 := by decide
  have hE : CFSG.FeitThompson.IsExtraspecial 3 P :=
    ⟨hp, inferInstance, hP.1, hP.2.1.symm,
      hP.2.1.trans hP.2.2.1.symm, hP.2.2.2⟩
  let ζ := (centralLinearChar (character_mem_Irr_of_isIrreducible σ hσ)
    (Z := Subgroup.center P) le_rfl).toHomUnits
  have hzeta (u : Subgroup.center P) : σ u.val = (ζ u : ℂ) • 1 :=
    CFSG.FeitThompson.Representation.apply_eq_smul_one_of_mem_center σ u.property
  have hzeta_ne : ζ ≠ 1 := by
    intro h
    apply hz
    simpa only [h, MonoidHom.one_apply, Units.val_one, one_smul] using hzeta z
  obtain ⟨n,B,_,hBab,hBn,hZB,hPcard,hInd,_,hCB⟩ := hE.exists_abelian_normal_polarization
  have hnr : n=r := by
    have he := Nat.pow_right_injective hp.one_lt (hPcard.symm.trans hCard)
    omega
  obtain ⟨lam,v,hv0,hv,hlam⟩ := exists_weightVector_centerChar_eq hE hZB hBab
    (by norm_num : (3 : ℂ) ≠ 0) hσ ζ (fun u x => by rw [hzeta]; rfl)
  have hlam0 : centerChar hZB lam ≠ 1 := hlam.symm ▸ hzeta_ne
  let T : P ⧸ B → P := Quotient.out
  have hT : Function.Bijective fun q : P ⧸ B => (QuotientGroup.mk (T q) : P ⧸ B) := by
    have hid : (fun q : P ⧸ B => (QuotientGroup.mk (T q) : P ⧸ B)) = id := by
      funext q
      simp [QuotientGroup.mk,T]
    rw [hid]
    exact Function.bijective_id
  let b := cosetBasis hE hCB hlam0 hσ hv0 hv T hT
  refine ⟨⟨B,hBn,hBab,hZB,hnr ▸ hInd,lam,hlam0,b,?_⟩⟩
  intro g q
  let q' : P ⧸ B := QuotientGroup.mk (g * T q)
  have hb : (T q')⁻¹ * (g * T q) ∈ B := by
    refine QuotientGroup.eq.1 ?_
    simp [q',T,QuotientGroup.mk]
  refine ⟨⟨_,hb⟩,rfl,?_⟩
  change σ g (b q) = (lam ⟨_,hb⟩ : ℂ) • b q'
  simp only [b, cosetBasis_apply]
  exact apply_mul_apply_eq_smul hv hb

private theorem unique_nonlinear_summand_schrodinger {P V : Type*}
    [Group P] [Finite P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {r : ℕ}
    (hP : CFSG.IsExtraspecialPGroup 3 P) (hCard : Nat.card P = 3^(1+2*r))
    (σ : Representation ℂ P V) (z : Subgroup.center P) (hz : σ z.val ≠ 1)
    (hd : finrank ℂ V < 2*3^r) :
    ∃ (m : ℕ) (S : Fin m → Subrepresentation σ),
      Function.Bijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) ∧
      ∃ i : Fin m, (S i).toRepresentation.IsIrreducible ∧ (S i).toRepresentation z.val ≠ 1 ∧
        finrank ℂ (S i).toSubmodule = 3^r ∧
        (∀ j : Fin m, j ≠ i → (S j).toRepresentation z.val = 1) ∧
        Nonempty (SchrodingerCosetBasis (S i).toRepresentation (3^r)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨m,S,hbij,hS⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hex : ∃ i, (S i).toRepresentation z.val ≠ 1 := by
    by_contra! h
    let j := DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
    have hj : (σ z.val).comp j = j := by
      refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
      change σ z.val (j (DirectSum.lof ℂ _ _ i x)) = j (DirectSum.lof ℂ _ _ i x)
      simp only [j, DirectSum.coeLinearMap_lof]
      exact congrArg Subtype.val (LinearMap.congr_fun (h i) x)
    apply hz
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := hbij.surjective x
    exact LinearMap.congr_fun hj y
  obtain ⟨i,hi⟩ := hex
  have hdim (j : Fin m) (hj : (S j).toRepresentation z.val ≠ 1) :
      finrank ℂ (S j).toSubmodule = 3^r :=
    extraspecial_irreducible_degree_of_nontrivial_center hP hCard
      (S j).toRepresentation (hS j) hj
  refine ⟨m,S,hbij,i,hS i,hi,hdim i hi,?_,?_⟩
  · intro j hji
    by_contra hj
    have hs : (∑ k : Fin m, finrank ℂ (S k).toSubmodule) = finrank ℂ V := by
      have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun k => (S k).toSubmodule)
        hbij).finrank_eq
      rwa [Module.finrank_directSum] at he
    have hle : ∑ k ∈ ({j,i} : Finset (Fin m)), finrank ℂ (S k).toSubmodule ≤
        ∑ k : Fin m, finrank ℂ (S k).toSubmodule :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
    rw [Finset.sum_pair hji,hdim j hj,hdim i hi,hs] at hle
    omega
  · exact schrodingerCosetBasis_of_nontrivial_center hP hCard (S i).toRepresentation (hS i) z hi

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The exact prime-three degree makes the original nonlinear central
component unique, and the Axiom polarization supplies its Schrödinger
basis on the actual represented point radical. -/
theorem psp_three_moment_two_point_radical_schrodinger
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a : ℕ} (ha : 3 ≤ a)
    (hK : LieModel K .PSp a 3 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 3 ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F)) (b : StatedSp a F →* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
          ∃ (v : LongRootSpace a F), v ≠ 0 ∧
            ∃ (P : Type) (_ : Group P) (_ : Finite P),
              CFSG.IsExtraspecialPGroup 3 P ∧ Nat.card P = 3^(1+2*(a-1)) ∧
                ∃ (f : P →* StatedSp a F) (c : F → Subgroup.center P),
                  Function.Injective f ∧ Function.Bijective c ∧
                    (∀ t : F, f (c t).val = spTransvection v t) ∧
                    let σ := (MultiplicityBellForms.representation ρ).comp
                      (((socleLift A).subtype.comp b).comp f)
                    ∃ (m : ℕ) (S : Fin m → Subrepresentation σ),
                      Function.Bijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) ∧
                      ∃ i : Fin m, (S i).toRepresentation.IsIrreducible ∧
                        (S i).toRepresentation (c 1).val ≠ 1 ∧
                        finrank ℂ (S i).toSubmodule = 3^(a-1) ∧
                        (∀ j : Fin m, j ≠ i → (S j).toRepresentation (c 1).val = 1) ∧
                        Nonempty (SchrodingerCosetBasis (S i).toRepresentation (3^(a-1))) := by
  classical
  have hdeg := psp_three_moment_two_exact_degree ρ hρ hd hm A e ha hK
  have hq : (1 : ℤ) < (3 : ℤ)^(a-1) := by
    exact_mod_cast (show 1 < (3 : ℕ)^(a-1) from Nat.one_lt_pow (by omega) (by decide))
  have hp : (3 : ℤ)^a = 3*(3 : ℤ)^(a-1) := by
    conv_lhs => rw [show a = (a-1)+1 by omega]
    rw [pow_succ']
  have hd' : (Fintype.card ι : ℤ) < 2*(3 : ℤ)^(a-1) := by
    rcases hdeg with h|h <;> rw [hp] at h <;> omega
  have hsmall : Fintype.card ι < 2*3^(a-1) := by exact_mod_cast hd'
  obtain ⟨F,_,_,hF,u,b,_,hb,_,_⟩ :=
    psp_higher_actual_perfect_lift A e ha (Or.inl rfl) hK
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0,by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  obtain ⟨P,_,_,hP,hPcard,f,c,hf,hc,hvc⟩ :=
    statedSp_point_radical_center_parameter (by omega : 2 ≤ a)
      (by decide : Nat.Prime 3) (by decide) hF hv
  have : CharP F 3 := finite_field_prime_power_characteristic (by decide : Nat.Prime 3)
    (k := 1) le_rfl (by simpa using hF)
  refine ⟨F,inferInstance,inferInstance,hF,u,b,hb,v,hv,P,inferInstance,inferInstance,
    hP,hPcard,f,c,hf,hc,hvc,?_⟩
  let β := (socleLift A).subtype.comp b
  let R := MultiplicityBellForms.representation ρ
  let σ := R.comp (β.comp f)
  let x := β (spTransvection v 1)
  have hx : σ (c 1).val = R x := by
    change R (β (f (c 1).val)) = _
    rw [hvc]
  have hσ : σ (c 1).val ≠ 1 := by
    rw [hx]
    intro he
    have hm' : (ρ x).val = 1 := by
      apply Matrix.toLin'.injective
      change R x = Matrix.toLin' (1 : Matrix ι ι ℂ)
      rw [Matrix.toLin'_one, ← Module.End.one_eq_id]
      exact he
    have hx1 : x=1 := hρ (Subtype.ext (by rw [map_one]; exact hm'))
    have hnon := odd_long_root_noncentral (by decide : Nat.Prime 3) (by decide)
      (by omega : 1 ≤ a) A u b hb hv
    apply hnon
    change x ∈ Subgroup.center G
    rw [hx1]
    exact Subgroup.one_mem _
  exact unique_nonlinear_summand_schrodinger hP hPcard σ (c 1) hσ
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hsmall)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
