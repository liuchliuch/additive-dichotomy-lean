import AdditiveDichotomyRebuild.NativePauliRankThreeCoreLowerOmega
import AdditiveDichotomyRebuild.NativeResidualAlmostSimple

/-! A centralizer of order dividing three preserves the two large orbit
primes of the actual dyadic rank-three binary action. The orthogonal
model then has the same rank and sign as the original quadratic form. -/

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap NativePauliTransitiveCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration CFSG.ClassicalGroups.Orthogonal
open NativeBinaryQuadraticLevels

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem conjNormal_ker_le_centralizer {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] : (MulAut.conjNormal : G →* MulAut N).ker ≤
      Subgroup.centralizer (N : Set G) := by
  intro g hg n hn
  have h := congrArg (fun a : MulAut N => (a ⟨n,hn⟩).val) hg
  change g * n * g⁻¹ = n at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

private theorem large_primitive_dvd_aut_of_small_centralizer {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hKer : Nat.card (MulAut.conjNormal : G →* MulAut N).ker ∣ 3)
    {r p : ℕ} (hp : 2 < p) (hr : IsPrimitivePrimeDivisor r p) (hrG : r ∣ Nat.card G) :
    r ∣ Nat.card (MulAut N) := by
  let π : G →* MulAut N := MulAut.conjNormal
  have h : ¬ r ∣ Nat.card π.ker := fun hD => by
    have := hr.eq_two_of_dvd_three (by omega) (hD.trans hKer)
    omega
  rw [← Subgroup.card_ker_mul_card_range π] at hrG
  exact ((hr.prime.dvd_mul.mp hrG).resolve_left h).trans
    (Subgroup.card_dvd_of_injective π.range.subtype π.range.subtype_injective)

/-- A split or nonsplit dyadic orthogonal candidate with centralizer order
dividing three is the elementary orthogonal group on the original labels. -/
theorem dyadic_rank_three_even_orthogonal_of_small_centralizer
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {k : ℕ} (hd : 16 ≤ k+1) {e : ℕ} (hPow : k+1 = 2^(e+1)) {ε : Bool}
    {A : QuadraticForm (ZMod 2) V} (hA : IsStdSpace ε A (k+1))
    {Q : Subgroup (V ≃ₗ[ZMod 2] V)} (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hC : Nat.card (Subgroup.centralizer (N : Set Q)) ∣ 3) {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    a = k+1 ∧ f = 1 ∧ split = ε ∧ N.map Q.subtype = elementaryGroup A := by
  classical
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  have hKer := (Subgroup.card_dvd_of_le (conjNormal_ker_le_centralizer N)).trans hC
  have hSp := card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N
  have hpres (g : Q) (x : V) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hns (x y : V) (hx : A x ≠ 0) (hy : A y ≠ 0) : ∃ g : Q, g.val x = y :=
    hT x y (fun hz => hx (hz ▸ map_zero A)) (fun hz => hy (hz ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have h₀ := sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres hns
  have h₁ := preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hA Q.subtype hpres
    (fun x y hx hy hAx hAy => hT x y hx hy (hAx.trans hAy.symm))
  have hAut {r p : ℕ} (hp : 2 < p) (hr : IsPrimitivePrimeDivisor r p) (hrQ : r ∣ Nat.card Q) :
      r ∣ Nat.card (MulAut N) := large_primitive_dvd_aut_of_small_centralizer N hKer hp hr hrQ
  cases ε with
  | true =>
      have hAut₀ (r : ℕ) (hr : IsPrimitivePrimeDivisor r (k+1)) : r ∣ Nat.card (MulAut N) :=
        hAut (by omega) hr (hr.dvd.trans h₀)
      have hAut₁ (r : ℕ) (hr : IsPrimitivePrimeDivisor r (2*((k+1)-1))) :
          r ∣ Nat.card (MulAut N) := by
        have hrPlus := (hr.dvd_add_one_iff (by omega) ((k+1)-1)).mpr
          ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
        exact hAut (by omega) hr (hrPlus.trans (by simpa only [Nat.add_sub_cancel, ite_true] using h₁))
      obtain ⟨hf,hRank⟩ := even_orthogonal_dyadic_parameters_of_split_primitives hPow hd
        hmodel hSp hAut₀ hAut₁
      subst f
      rcases hRank with ha | ⟨ha,hs⟩
      · subst a
        have hc := card_even_projective_orthogonal_of_model (hmodel.statedClassicalModel_of_ne_zero (by omega))
        have hs : split = true := by
          cases split
          · let O := TauCeti.QuadraticMap.orthogonalGroup A
            let j := (Q.subtype.comp N.subtype).codRestrict O (fun g => hO g.val.property)
            have hj : Function.Injective j := fun x y h =>
              Subtype.ext (Subtype.ext (congrArg (fun g : O => g.val) h))
            have hdvd := (Subgroup.card_dvd_of_injective j hj).trans
              (card_ambient_split_orthogonal_dvd_twice (by omega) hA)
            exact (nonsplit_binary_orthogonal_order_not_dvd_split (by omega) (hc ▸ hdvd)).elim
          · rfl
        subst split
        exact ⟨rfl,rfl,rfl,rank_three_orthogonal_eq_of_same_order (by omega) hA hO N hNA hc⟩
      · subst a
        subst split
        exact (no_lower_binary_minus_socle_of_split_rank_three_of_conj_kernel_dvd_three
          (by omega) hA hO hT N hKer hmodel).elim
  | false =>
      have hEven : Even (k+1) := ⟨2^e, by rw [hPow,pow_succ]; ring⟩
      have hAut₀ (r : ℕ) (hr : IsPrimitivePrimeDivisor r (2*(k+1))) :
          r ∣ Nat.card (MulAut N) := by
        have hrPlus := (hr.dvd_add_one_iff (by omega) (k+1)).mpr
          ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
        exact hAut (by omega) hr (hrPlus.trans h₀)
      have hAut₁ (r : ℕ) (hr : IsPrimitivePrimeDivisor r ((k+1)-1)) :
          r ∣ Nat.card (MulAut N) :=
        hAut (by omega) hr (hr.dvd.trans (by
          simpa only [Nat.add_sub_cancel, Bool.false_eq_true, ite_false] using h₁))
      obtain ⟨ha,hf,hs⟩ := even_orthogonal_parameters_of_nonsplit_even_rank_primitives
        hd hEven hmodel hSp hAut₀ hAut₁
      subst a
      subst f
      subst split
      have hc := card_even_projective_orthogonal_of_model (hmodel.statedClassicalModel_of_ne_zero (by omega))
      exact ⟨rfl,rfl,rfl,rank_three_orthogonal_eq_of_same_order (by omega) hA hO N hNA hc⟩

open GateSemantics NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- Recognition of either dyadic form sign gives the literal orthogonal
core, its faithful conjugation action, and the original rank-three alternative. -/
theorem canonical_rank_three_dyadic_orthogonal_of_small_centralizer
    {k : ℕ} (hd : 16 ≤ k+1) {e : ℕ} (hPow : k+1 = 2^(e+1)) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N) (hC : Nat.card (Subgroup.centralizer
      (N : Set (canonicalLabelQuotient s u hn))) ∣ 3) {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    let Q := canonicalLabelQuotient s u hn
    a = k+1 ∧ f = 1 ∧ split = ε ∧ N.map Q.subtype = elementaryGroup A ∧
      HasSimpleCore Q ∧ N.index ∣ 2 ∧
      Function.Injective (MulAut.conjNormal : Q →* MulAut N) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 2], RankThreeAlternatives K A (k+1) Q := by
  classical
  let Q := canonicalLabelQuotient s u hn
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  obtain ⟨ha,hf,hs,hMap⟩ := dyadic_rank_three_even_orthogonal_of_small_centralizer
    hd hPow hA hO hT N hNA hC hmodel
  have hE : elementaryGroup A ≤ Q := hMap ▸ Subgroup.map_subtype_le N
  have hN : N = (elementaryGroup A).subgroupOf Q := by
    change N = (elementaryGroup A).comap Q.subtype
    rw [← hMap, Subgroup.comap_map_eq_self_of_injective Q.subtype_injective]
  have hdim : 6 ≤ finrank (ZMod 2) (HyperbolicSpace (k+1)) := by
    rw [Module.finrank_prod]
    simp [BinarySpace]
    omega
  have hI := orthogonal_core_index_dvd_two (standard_quadratic_nondegenerate (by omega) hA) hdim hO hE
  have hCBot := orthogonal_core_centralizer_eq_bot (by omega) hA hO hE hT
  have hFaith : Function.Injective (MulAut.conjNormal : Q →* MulAut N) := by
    apply NativeResidualAlmostSimple.conjugation_injective_of_centralizer_eq_bot N
    rw [hN]
    exact hCBot
  exact ⟨ha,hf,hs,hMap,rank_three_hasSimpleCore_of_elementary (by omega) hA hE hO,
    hN.symm ▸ hI,hFaith,fun _ _ _ _ => Or.inl hE⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
