import AdditiveDichotomyRebuild.NativeIndexTwoInvariantSpan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenReciprocalCharacters
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible

/-! The actual outer index bounds the number of independent weighted
point families that can fit in one globally irreducible constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open Module Representation
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private theorem finrank_le_index_mul_of_point_lines {G X V : Type*}
    [Group G] [Finite G] [Fintype X] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (H : Subgroup G) [H.Normal] (L : X → V) (x₀ : X) (hne : L x₀ ≠ 0)
    (hL : ∀ g ∈ H, ∀ x, ∃ c : ℂ, ∃ y : X, σ g (L x)=c • L y) :
    finrank ℂ V ≤ H.index * Fintype.card X := by
  classical
  let Q := G ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let π := QuotientGroup.mk' H
  let sec (q : Q) : G := Classical.choose (QuotientGroup.mk'_surjective H q)
  have hsec (q : Q) : π (sec q)=q := Classical.choose_spec (QuotientGroup.mk'_surjective H q)
  let M (z : Q×X) := σ (sec z.1) (L z.2)
  let Y := Submodule.span ℂ (Set.range M)
  have hCov (g : G) (z : Q×X) : σ g (M z) ∈ Y := by
    let q := π (g*sec z.1)
    let h := (sec q)⁻¹*(g*sec z.1)
    have hq : h ∈ H := (QuotientGroup.eq_one_iff _).mp (by
      change π ((sec q)⁻¹*(g*sec z.1))=1
      rw [map_mul,map_inv,hsec,show π (g*sec z.1)=q from rfl,inv_mul_cancel])
    have he : g*sec z.1=sec q*h := by dsimp [h]; group
    obtain ⟨c,y,hy⟩ := hL h hq z.2
    have hj : σ g (M z)=c • M (q,y) := by
      change (σ g * σ (sec z.1)) (L z.2) = _
      rw [←map_mul,he,map_mul]
      change σ (sec q) (σ h (L z.2))=_
      rw [hy,map_smul]
    rw [hj]
    exact Y.smul_mem c (Submodule.subset_span ⟨_,rfl⟩)
  let T : Subrepresentation σ := ⟨Y,by
    intro g v hv
    refine Submodule.span_induction (p:=fun v _ => σ g v ∈ Y) ?_ (by simp)
      (fun _ _ _ _ ha hb => by simpa only [map_add] using Y.add_mem ha hb)
      (fun c _ _ ha => by simpa only [map_smul] using Y.smul_mem c ha) hv
    rintro _ ⟨z,rfl⟩
    exact hCov g z⟩
  have hT : T ≠ ⊥ := by
    intro h
    let q := π 1
    have hx : M (q,x₀) ∈ T := Submodule.subset_span ⟨_,rfl⟩
    rw [h] at hx
    change M (q,x₀) ∈ (⊥ : Submodule ℂ V) at hx
    have hx0 : σ (sec q) (L x₀)=0 := (Submodule.mem_bot ℂ).mp hx
    apply hne
    have h₀ := congrArg (σ (sec q)⁻¹) hx0
    change (σ (sec q)⁻¹ * σ (sec q)) (L x₀) = _ at h₀
    rwa [←map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at h₀
  have hY : Submodule.span ℂ (Set.range M)=⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top T).resolve_left hT)
  have h := finrank_le_of_span_eq_top hY
  change finrank ℂ V ≤ Nat.card Q * Fintype.card X
  simpa only [Fintype.card_prod,←Nat.card_eq_fintype_card (α:=Q)] using h

private theorem many_even_weights (f : ℕ) (hf : 4 ≤ f) :
    f < ((2:ℕ)^f-2)/2 := by
  have haux (k : ℕ) : 6+k ≤ (2:ℕ)^(3+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 3+(k+1)=3+k+1 by omega,pow_succ]
      omega
  have h₁ := haux (f-4)
  have he : (2:ℕ)^f=2^(3+(f-4))*2 := by
    conv_lhs => rw [show f=3+(f-4)+1 by omega,pow_succ]
  omega

private theorem many_even_weights_with_graph (f : ℕ) (hf : 5 ≤ f) :
    2*f < ((2:ℕ)^f-2)/2 := by
  have haux (k : ℕ) : 12+2*k ≤ (2:ℕ)^(4+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4+(k+1)=4+k+1 by omega,pow_succ]
      omega
  have h₁ := haux (f-5)
  have he : (2:ℕ)^f=2^(4+(f-5))*2 := by
    conv_lhs => rw [show f=4+(f-5)+1 by omega,pow_succ]
  omega

/-- The actual weighted roots bound the dimension from below and
above. At outer index dividing two, one weight already has its full
point dimension, so the original constituent is one or two translates. -/
theorem even_psp_weighted_component_bounds
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hmem : ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}
      (β : StatedSp a F →* G) (η : MulChar F ℂ), η ≠ 1 →
      ∀ v : LongRootSpace a F, v ≠ 0 → primitiveWeightedRoot η ρ β v ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 2 ≤ a)
    (hf : 2 ≤ f) (hK : LieModel K .PSp a 2 f) :
    let q := (2:ℕ)^f
    let D := finrank ℂ W.toSubmodule
    ∃ N : ℕ, 0 < N ∧ (q-1)*N=(q^a)^2-1 ∧
      ((q-2)/2)*N ≤ D ∧ D ≤ A.simpleSubgroup.index*N ∧
      (A.simpleSubgroup.index ∣ 2 → D=N ∨ D=2*N) := by
  classical
  obtain ⟨F,_,_,hF,u,b,hb,-⟩ :=
    psp_even_actual_perfect_lift A e ha (by omega) (by omega) hK
  let : Fintype F := Fintype.ofFinite F
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two (by omega) hF
  let β := (socleLift A).subtype.comp b.toMonoidHom
  have hβ : Function.Injective β := Subtype.val_injective.comp b.injective
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let q := (2:ℕ)^f
  have hFc : Fintype.card F=q := Fintype.card_eq_nat_card.trans hF
  have hq4 : 4 ≤ q := (by decide : 4≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have heven : Even q := Nat.even_pow.2 ⟨even_two,by omega⟩
  obtain ⟨η,hη,hη₂,hηinj,hηInv⟩ := exists_even_reciprocal_free_root_weights F q hFc hq4 heven
  let I := Fin ((q-2)/2)
  let η₀ : I := ⟨0,by omega⟩
  have hLow : ((q-2)/2)*Fintype.card X ≤ finrank ℂ W.toSubmodule := by
    simpa only [I,Fintype.card_fin] using
      even_weighted_points_finrank_lower ha ρ hρ β hβ W.toSubmodule η hη hη₂ hηinj hηInv
        (fun i x => hmem β (η i) (hη i) (pointRep x) (pointRep_ne_zero x))
  let π := QuotientGroup.mk' (Subgroup.center G)
  let H := A.simpleSubgroup.comap π
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : H.Normal := Subgroup.Normal.comap (A.minimalNormal.1) π
  have hindex : H.index=A.simpleSubgroup.index :=
    Subgroup.index_comap_of_surjective A.simpleSubgroup (QuotientGroup.mk'_surjective _)
  let L (x : X) : W.toSubmodule := ⟨evenWeightedPoint (η η₀) ρ β x,
    hmem β (η η₀) (hη η₀) (pointRep x) (pointRep_ne_zero x)⟩
  obtain ⟨⟨x₀,_,_,_⟩,_⟩ := (symplectic_projective_orbits (r:=a) (K:=F)).2.2.2 ha
  have hL0 : L x₀ ≠ 0 := by
    intro h
    exact (even_root_weight_traceless_ne_zero (η η₀) (hη η₀) ρ hρ β hβ (pointRep_ne_zero x₀)).2
      (congrArg Subtype.val h)
  have hL (g : G) (hg : g ∈ H) (x : X) :
      ∃ c : ℂ, ∃ y : X, W.toRepresentation g (L x)=c • L y := by
    let gg : A.simpleSubgroup := ⟨π g,hg⟩
    obtain ⟨z,hz⟩ := socleLiftProjection_surjective A gg
    obtain ⟨s,rfl⟩ := b.surjective z
    have hproj : π (β s)=π g := congrArg Subtype.val hz
    let z := (β s)⁻¹*g
    have hz : z ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp (by
      change π ((β s)⁻¹*g)=1
      rw [map_mul,map_inv,hproj,inv_mul_cancel])
    have he : g=β s*z := by dsimp [z]; group
    have hcov := evenWeightedPoint_covariant (η η₀) ρ β s x
    let c := Units.mk0 (spPointScale s x) (spPointScale_ne_zero s x)
    refine ⟨(evenPointCharacter (η η₀) c:ℂ)⁻¹,s • x,Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) g (evenWeightedPoint (η η₀) ρ β x)=_
    rw [he,map_mul,Module.End.mul_apply]
    have hfix : conjugationRepresentation (matrixUnitHom ρ) z (evenWeightedPoint (η η₀) ρ β x)=
        evenWeightedPoint (η η₀) ρ β x := by
      change conjugationRepresentation (matrixUnitHom ρ) z
        (∑ t : F, (η η₀) t • (ρ (β (spTransvection (pointRep x) t))).val)=_
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      let m := matrixUnitHom ρ
      change (m z:Mat ι)*(m (β (spTransvection (pointRep x) t)):Mat ι)*(↑(m z)⁻¹:Mat ι)=_
      rw [←Units.val_mul,←Units.val_mul,←map_inv,←map_mul,←map_mul,
        ←Subgroup.mem_center_iff.mp hz (β (spTransvection (pointRep x) t)),mul_assoc,mul_inv_cancel,mul_one]
      rfl
    rw [hfix]
    exact hcov
  have hUp := finrank_le_index_mul_of_point_lines W.toRepresentation H L x₀ hL0 hL
  rw [hindex] at hUp

  have hxpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hN : (q-1)*Fintype.card X=(q^a)^2-1 := by
    have hc : (Fintype.card X:ℂ)=((q:ℂ)^(2*a)-1)/((q:ℂ)-1) := by
      rw [Fintype.card_eq_nat_card,pointCount_all,pointCount,hF]
    have hq0 : ((q:ℂ)-1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
    have hr : ((q:ℂ)-1)*(Fintype.card X:ℂ)=((q:ℂ)^a)^2-1 := by
      rw [hc,show 2*a=a*2 by omega,pow_mul]
      field_simp [hq0]
    have hx1 : 1 ≤ (q^a)^2 :=
      Nat.succ_le_of_lt (pow_pos (pow_pos (by omega : 0<q) a) 2)
    exact_mod_cast (show ((q-1:ℕ):ℂ)*(Fintype.card X:ℂ)=(((q^a)^2-1:ℕ):ℂ) by
      rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub hx1]
      push_cast
      exact hr)
  refine ⟨Fintype.card X,hxpos,hN,hLow,hUp,?_⟩
  intro hI
  let S := Submodule.span ℂ (Set.range L)
  have hS0 : S ≠ ⊥ := by
    intro h
    apply hL0
    have hx : L x₀ ∈ S := Submodule.subset_span ⟨x₀,rfl⟩
    rwa [h,Submodule.mem_bot] at hx
  have hSg : ∀ g ∈ H, ∀ v ∈ S, W.toRepresentation g v ∈ S := by
    intro g hg v hv
    refine Submodule.span_induction (p:=fun v _ => W.toRepresentation g v ∈ S) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by simpa only [map_add] using S.add_mem h₁ h₂)
      (fun t _ _ h => by simpa only [map_smul] using S.smul_mem t h) hv
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,y,hy⟩ := hL g hg x
    rw [hy]
    exact S.smul_mem c (Submodule.subset_span ⟨y,rfl⟩)
  have hSdim : finrank ℂ S=Fintype.card X := by
    apply le_antisymm
    · let L' (x : X) : S := ⟨L x,Submodule.subset_span ⟨x,rfl⟩⟩
      apply finrank_le_of_span_eq_top (v:=L')
      exact (Submodule.span_range_subtype_eq_top_iff S
        (fun x => show L x ∈ S from Submodule.subset_span ⟨x,rfl⟩)).mpr rfl
    · let V₀ := S.map W.toSubmodule.subtype
      have hV : finrank ℂ V₀=finrank ℂ S :=
        (Submodule.equivMapOfInjective W.toSubmodule.subtype W.toSubmodule.injective_subtype S).finrank_eq.symm
      rw [←hV]
      have hsub (x : X) : evenWeightedPoint (η η₀) ρ β x ∈ V₀ :=
        ⟨L x,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
      have hdim := even_weighted_points_finrank_lower (I:=PUnit) ha ρ hρ β hβ V₀
        (fun _ => η η₀) (fun _ => hη η₀) (fun _ => hη₂ η₀)
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
        (fun _ x => hsub x)
      simpa only [Fintype.card_punit,one_mul] using hdim
  have h := finrank_eq_one_or_two_mul_invariant_at_index_two W.toRepresentation H
    (by rwa [hindex]) S hS0 hSg
  simpa only [hSdim] using h

/-- A globally irreducible constituent containing the actual nontrivial
even-field weighted roots is impossible for q≥16 in rank≥3 and for
q≥32 in rank two. -/
theorem no_large_even_psp_weighted_component
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hmem : ∀ {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}
      (β : StatedSp a F →* G) (η : MulChar F ℂ), η ≠ 1 →
      ∀ v : LongRootSpace a F, v ≠ 0 → primitiveWeightedRoot η ρ β v ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a f : ℕ} (ha : 2 ≤ a)
    (hlarge : (3 ≤ a ∧ 4 ≤ f) ∨ 5 ≤ f) (hK : LieModel K .PSp a 2 f) :
    False := by
  let q := (2:ℕ)^f
  have hf : 4 ≤ f := hlarge.elim And.right (by omega)
  obtain ⟨N,hNpos,-,hLow,hUp,-⟩ :=
    even_psp_weighted_component_bounds ρ hρ W hmem A e ha (by omega) hK
  have heven : Even q := Nat.even_pow.2 ⟨even_two,by omega⟩
  have hq4 : 4 ≤ q := (by decide : 4≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨-,hOut, -, -, hOutHigh⟩ :=
    symplectic_model_outer_two_part_bound K a 2 f
      (hK.statedClassicalModel_of_ne_zero (by omega))
  have hgcd : Nat.gcd 2 (q-1)=1 :=
    Nat.coprime_two_left.mpr (Nat.Even.sub_odd (by omega) heven odd_one)
  have hIdiv := index_dvd_card_outer A
  change A.simpleSubgroup.index ∣
    Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) at hIdiv
  rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv] at hIdiv
  have hsmall : A.simpleSubgroup.index < (q-2)/2 := by
    rcases hlarge with ⟨ha₃,hf₄⟩|hf₅
    · have hh := hOutHigh ha₃
      change _ ∣ f*Nat.gcd 2 (q-1) at hh
      rw [hgcd,mul_one] at hh
      exact (Nat.le_of_dvd (by omega : 0<f) (hIdiv.trans hh)).trans_lt (many_even_weights f hf₄)
    · change _ ∣ 2*f*Nat.gcd 2 (q-1) at hOut
      rw [hgcd,mul_one] at hOut
      exact (Nat.le_of_dvd (by omega : 0<2*f) (hIdiv.trans hOut)).trans_lt (many_even_weights_with_graph f hf₅)
  exact (not_lt_of_ge (hLow.trans hUp)) (Nat.mul_lt_mul_of_pos_right hsmall hNpos)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
