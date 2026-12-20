import AdditiveDichotomyRebuild.NativePSUThreeWeightedRootSpan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeOrder
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeDefiningCover
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeEvenCover

/-! The actual PSU(3) socle is excluded in both low fourth moments
at arbitrary sufficiently large complex degrees. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.ClassicalGroups.UnitaryFlag
open NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeClassTwoOperatorSystemRepresentatives NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open Module Representation
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency false

private theorem psu_three_finrank_le_index_mul_of_point_lines {G X V : Type*}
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

private theorem field_exponential_many_weights {p f : ℕ} (hp : p.Prime) (hq : 512≤p^f) :
    6*f < (p^f-2)/4 := by
  by_cases hf : f≤9
  · omega
  have haux (k : ℕ) : 24*(9+k)+6 ≤ (2:ℕ)^(9+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 9+(k+1)=9+k+1 by omega,pow_succ]
      omega
  have hf' := haux (f-9)
  rw [show 9+(f-9)=f by omega] at hf'
  have hp' := Nat.pow_le_pow_left hp.two_le f
  omega

private theorem outer_index_le_six_f {G : Type} [Group G] [Finite G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hM : LieModel A.simpleSubgroup .PSU 3 p f) :
    A.simpleSubgroup.index ≤ 6*f := by
  have hq : p^f ≠ 2 := fun he => hM.admissible.2.2.2 (Prod.ext rfl he)
  have hout := hM.card_outer_psu (by decide : 3≤3) (by simp [hq])
  have hi := index_dvd_card_outer A
  change A.simpleSubgroup.index ∣ Nat.card
    (CFSG.ComponentClassification.OuterAutomorphisms.Outer A.simpleSubgroup) at hi
  rw [hout] at hi
  have hf := hM.admissible.2.1
  have hg0 : 0<Nat.gcd 3 (p^f+1) := Nat.gcd_pos_of_pos_left _ (by decide)
  have hle := Nat.le_of_dvd (by positivity : 0<2*f*Nat.gcd 3 (p^f+1)) hi
  have hg3 : Nat.gcd 3 (p^f+1)≤3 := Nat.gcd_le_left _ (by decide)
  exact hle.trans (by rw [show 6*f=2*f*3 by ring]; exact Nat.mul_le_mul_left _ hg3)

private theorem no_bounded_field_large_dimension
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4)
    (hd : 2^24≤Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hq : p^f≤512) (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let Q := G ⧸ Subgroup.center G
  have hh := (Nat.pow_le_pow_left hM.admissible.1.two_le f).trans hq
  have hf : f≤9 := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 10≤f by omega)
    omega
  have hcard : Nat.card Q ≤ 2*9*(512^3*((512:ℕ)^2-1)*(512^3+1)) :=
    (projective_order_le_psu_three A hM).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hq _)
        (Nat.sub_le_sub_right (Nat.pow_le_pow_left hq _) _)) (Nat.add_le_add_right
          (Nat.pow_le_pow_left hq _) _)))
  have hn : 0 < (Nat.card Q : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hlt : (Fintype.card ι)^4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm hn)
  have hmin : (2^24:ℕ)^4 ≤ (Fintype.card ι)^4 := Nat.pow_le_pow_left hd 4
  exact (by decide : ¬ (2^24:ℕ)^4 < 4*(2*9*(512^3*(512^2-1)*(512^3+1))))
    ((hmin.trans_lt hlt).trans_le (Nat.mul_le_mul_left _ hcard))

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

private theorem no_psu_three_socle_of_weight_compatible_component
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)<4)
    (hd : 2^24≤Fintype.card ι)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [W.toRepresentation.IsIrreducible]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {p f : ℕ}
    (hM : LieModel A.simpleSubgroup .PSU 3 p f)
    (hmem : ∀ {K : Type} [Field K] [CharP K p] (h : UnitaryFieldData p f K)
      (e : A.simpleSubgroup ≃* hypPSU h 1 1)
      (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
      [Fintype h.fixedField] (v : h.traceZero) (η : MulChar h.fixedField ℂ),
      η ≠ 1 → η (-1)=1 → ∀ x : UnitaryThreePoint h,
      psuThreeWeightedRoot A h e hc v ρ η x ∈ W.toSubmodule) : False := by
  classical
  by_cases hq : p^f≤512
  · exact no_bounded_field_large_dimension ρ hm hd A hq hM
  have hq' : 512≤p^f := by omega
  obtain ⟨K,hK,h,⟨e⟩⟩ := nonempty_psu_three_hyp_model A hM
  let : Field K := hK
  let : Finite K := h.finite
  let : Fintype K := Fintype.ofFinite K
  let : Fact p.Prime := ⟨h.prime⟩
  let : CharP K p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [←Nat.card_eq_fintype_card,h.card_eq_sq,←pow_mul])
  let : Fintype h.fixedField := Fintype.ofFinite h.fixedField
  let : Finite (UnitaryThreePoint h) := finite_hypIsotropicLines_one h
  let : Fintype (UnitaryThreePoint h) := Fintype.ofFinite _
  have hRoot : 1<Nat.card h.traceZero := by rw [h.card_traceZero]; omega
  let : Nontrivial h.traceZero := Finite.one_lt_card_iff_nontrivial.mp hRoot
  obtain ⟨v,hv⟩ := exists_ne (0:h.traceZero)
  have hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker) := by
    by_cases hp : p=2
    · subst p
      exact psu_three_socleLift_kernel_coprime_two A hM
    · exact psu_three_socleLift_kernel_coprime A hp hM
  let q := p^f
  have hFc : Fintype.card h.fixedField=q := Fintype.card_eq_nat_card.trans h.card_fixedField
  obtain ⟨η,hη,hneg,hηinj,hηinv⟩ :=
    exists_psu_three_reciprocal_free_even_weights h.fixedField q hFc (by omega)
  let I := Fin ((q-2)/4)
  let X := UnitaryThreePoint h
  have hN : 0<Fintype.card X := Fintype.card_pos_iff.mpr ⟨infL h⟩
  have hMany : 6*f < (q-2)/4 := field_exponential_many_weights h.prime hq'
  let i₀ : I := ⟨0,by omega⟩
  have hLow : ((q-2)/4)*Fintype.card X ≤ finrank ℂ W.toSubmodule := by
    simpa only [I,Fintype.card_fin] using
      psuThree_weighted_point_finrank_lower A h e hc v ρ hρ hv η hη hηinj hηinv W.toSubmodule
        (fun i x => hmem h e hc v (η i) (hη i) (hneg i) x)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let H := A.simpleSubgroup.comap π
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : H.Normal := Subgroup.Normal.comap (A.minimalNormal.1) π
  have hindex : H.index=A.simpleSubgroup.index :=
    Subgroup.index_comap_of_surjective A.simpleSubgroup (QuotientGroup.mk'_surjective _)
  let L (x : X) : W.toSubmodule := ⟨psuThreeWeightedRoot A h e hc v ρ (η i₀) x,
    hmem h e hc v (η i₀) (hη i₀) (hneg i₀) x⟩
  have hL0 : L (infL h) ≠ 0 := fun he =>
    psuThreeWeightedRoot_ne_zero A h e hc v ρ hρ hv (η i₀) (hη i₀) (infL h) (congrArg Subtype.val he)
  have hH (g : G) (hg : g ∈ H) (x : X) :
      ∃ c : ℂ, ∃ y : X, W.toRepresentation g (L x)=c • L y := by
    obtain ⟨z,hz⟩ := socleLiftProjection_surjective A ⟨π g,hg⟩
    have hzd : π z.val=π g := congrArg Subtype.val hz
    let s := z.val⁻¹*g
    have hs : s∈Subgroup.center G := (QuotientGroup.eq_one_iff _).mp (by
      change π (z.val⁻¹*g)=1
      rw [map_mul,map_inv,hzd,inv_mul_cancel])
    have hgE : g=z.val*s := by dsimp [s]; group
    let P := unitaryThreeSocleProjection A h e
    let y := (P z).val x
    obtain ⟨c,hcCov⟩ := psuThreeFixedRoot_covariant h v (P z) x
    have hzR := psuThreeFixedRootRepresented_conj A h e hc v z x y c hcCov
    refine ⟨((η i₀) c)⁻¹,y,Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) g (L x).val=((η i₀) c)⁻¹ • (L y).val
    apply psuThreeWeightedRoot_covariant
    intro a
    let b := psuThreeFixedRootRepresented A h e hc v x
      (Multiplicative.ofAdd a)
    have hcomm : s*b=b*s := (Subgroup.mem_center_iff.mp hs b).symm
    have hG : g*b*g⁻¹=z.val*b*z.val⁻¹ := by
      rw [hgE,mul_inv_rev,mul_assoc z.val s b,hcomm]
      group
    change g*b*g⁻¹=_
    rw [hG]
    exact hzR a
  have hUp := psu_three_finrank_le_index_mul_of_point_lines W.toRepresentation H L (infL h) hL0 hH
  rw [hindex] at hUp
  have hUpper := hUp.trans (Nat.mul_le_mul_right _ (outer_index_le_six_f A hM))
  exact (not_lt_of_ge (hLow.trans hUpper)) (Nat.mul_lt_mul_of_pos_right hMany hN)

/-- Every rank-one unitary simple socle is excluded at arbitrary large
complex degree in the ordinary fourth-moment-two case. -/
theorem no_psu_three_socle_of_general_moment_two
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^24≤Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : W.toRepresentation.IsIrreducible := traceZero_irreducible ρ (by omega) hm
  refine no_psu_three_socle_of_weight_compatible_component ρ hρ (by rw [hm]; norm_num) hd W A hM ?_
  intro K _ _ h e hc _ v η hη _ x
  exact psuThreeWeightedRoot_traceless A h e hc v ρ η hη x

/-- Every rank-one unitary simple socle is excluded at arbitrary large
complex degree in the actual form-preserving fourth-moment-three
case, for both signs of the given form. -/
theorem no_psu_three_socle_of_general_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^24≤Fintype.card ι)
    (T : Mat ι) (hT : T ≠ 0)
    (hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose=T)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {p f : ℕ} (hM : LieModel A.simpleSubgroup .PSU 3 p f) : False := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨B,rfl⟩,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) T hT hPres hm
  obtain ⟨s,hs,hTranspose⟩ : ∃ s : ℂ, (s=1 ∨ s= -1) ∧
      (B:Mat ι).transpose=s • (B:Mat ι) := by
    rcases hs with h|h
    · exact ⟨1,Or.inl rfl,by rwa [one_smul]⟩
    · exact ⟨-1,Or.inr rfl,by rwa [neg_one_smul]⟩
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hPres
  have : W.toRepresentation.IsIrreducible :=
    formFixedTraceless_irreducible_of_moment_three ρ (by omega) B hs hTranspose hPres hm
  refine no_psu_three_socle_of_weight_compatible_component ρ hρ (by rw [hm]; norm_num) hd W A hM ?_
  intro K _ _ h e hc _ v η hη hneg x
  exact (mem_formFixedTraceless B _).mpr ⟨psuThreeWeightedRoot_traceless A h e hc v ρ η hη x,
    psuThreeWeightedRoot_form_fixed A h e hc v ρ η hneg B hPres x⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
