import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicOrthogonalAutomatic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicSUAutomatic
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreLargePeriodRestriction

/-! The actual orbit periods give the small-centralizer hypothesis for
orthogonal candidates of both dyadic signs. -/

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap Representation NativePauliTransitiveCore
open NativeBinaryGLCocycle NativeParitySubdirect NativeBinaryQuadraticLevels
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration CFSG.ClassicalGroups.Orthogonal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem primitive_of_dyadic_plus_factor {q d e : ℕ} (hq : q.Prime)
    (hPow : d = 2^(e+1)) (hqD : q ∣ 2^d+1) : IsPrimitivePrimeDivisor q (2*d) := by
  have hd : 0 < d := by rw [hPow]; positivity
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one (by simpa using Nat.dvd_sub hqD (dvd_pow_self 2 hd.ne'))
  have hDiv : orderOf (2 : ZMod q) ∣ 2*d := by
    apply orderOf_dvd_of_pow_eq_one ((dvd_two_pow_sub_one_iff _).mp ?_)
    rw [IsPrimitivePrimeDivisor.two_pow_two_mul_sub_one]
    exact dvd_mul_of_dvd_right hqD _
  have hNon : ¬ orderOf (2 : ZMod q) ∣ d := by
    intro h
    have hdvd := (dvd_two_pow_sub_one_iff d).mpr (orderOf_dvd_iff_pow_eq_one.mp h)
    have hsub := Nat.dvd_sub hqD hdvd
    rw [show 2^d+1-(2^d-1) = 2 by have := Nat.one_le_two_pow (n := d); omega] at hsub
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hsub)
  have hs : 2*d = 2^(e+2) := by rw [show e+2=e+1+1 by omega, pow_succ', ← hPow]
  obtain ⟨u,hu,hOrd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hs ▸ hDiv)
  have hu' : u = e+2 := by
    by_contra h
    have hle : u ≤ e+1 := by omega
    exact hNon (by rw [hOrd,hPow]; exact Nat.pow_dvd_pow 2 hle)
  exact ⟨hq, Bang.primitive_of_orderOf (by rw [hOrd,hu',← hs])⟩

/-- For a dyadic split or nonsplit binary rank-three action, the actual
centralizer of an even orthogonal simple normal subgroup has order dividing three. -/
theorem dyadic_rank_three_orthogonal_centralizer_card_dvd_three
    {d : ℕ} (hd : 16 ≤ d) {e : ℕ} (hPow : d = 2^(e+1)) {ε : Bool}
    {A : QuadraticForm (ZMod 2) (HyperbolicSpace d)} (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [IsSimpleGroup N] {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    Nat.card (Subgroup.centralizer (N : Set Q)) ∣ 3 := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  let : Nontrivial N := IsSimpleGroup.toNontrivial
  let φ := Q.subtype.comp N.subtype
  have hφ : Function.Injective φ := Q.subtype_injective.comp N.subtype_injective
  let C := (MulAut.conjNormal : Q →* MulAut N).ker
  let ψ := Q.subtype.comp C.subtype
  have hψ : Function.Injective ψ := Q.subtype_injective.comp C.subtype_injective
  have hComm (c : C) (n : N) : Commute (ψ c) (φ n) := (commute_conjNormal_ker c n).map Q.subtype
  have hC : C = Subgroup.centralizer (N : Set Q) := by
    apply le_antisymm
    · intro c hc n hn
      exact (commute_conjNormal_ker (N := N) ⟨c,hc⟩ ⟨n,hn⟩).eq.symm
    · intro c hc
      change MulAut.conjNormal c = 1
      apply MulEquiv.ext
      intro n
      apply Subtype.ext
      change c*n.val*c⁻¹ = n.val
      exact mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_centralizer_iff.mp hc n.val n.property).symm)
  rw [← hC]
  have hStd : IsStdSpace ε A (d-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hSp := card_normal_subgroup_dvd_ambient_sp (by omega) hStd hO N
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hSp
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hmodel.admissible.2
  have hstd := hmodel.statedClassicalModel_of_ne_zero (by omega)
  have h₂ : 2 ∣ Nat.card N := by
    rw [card_even_projective_orthogonal_of_model hstd,orthogonalOrder,← pow_mul]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self 2 (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega)))) _) _)
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hnd : (polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hA
      exact (isometry_minus_facts (by omega) e he).2.2
    · obtain ⟨e,he⟩ := hA
      exact (isometry_plus_facts e he).2.2
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  let : IsIrreducible (labelRepresentation Q) :=
    irreducible_of_level_transitive hPolar (by omega) (labelRepresentation Q) hT
  have hpres (g : Q) (x : HyperbolicSpace d) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  cases ε with
  | true =>
      have hS := preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hStd Q.subtype hpres
        (fun x y hx hy hax hay => hT x y hx hy (hax.trans hay.symm))
      obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(d-1)) (by omega) (by omega)
      have hrPlus := (hr.dvd_add_one_iff (by omega) (d-1)).mpr
        ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      let : Fact r.Prime := ⟨hr.prime⟩
      have hRC : ¬ r ∣ Nat.card C := by
        intro h
        obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := C) r h
        exact no_normal_simple_commutes_nearSinger (by omega) hr (by omega)
          ((orderOf_injective ψ hψ x).trans hx) φ hφ h₂ (fixed_of_actual_normal_core N) (hComm x)
      have hrAut := prime_dvd_aut_of_not_dvd_ker hr.prime (hrPlus.trans (show 2^(d-1)+1 ∣ Nat.card Q from hS)) hRC
      have hrN := rank_three_orthogonal_primitive_dvd_card hd hmodel hSp (by omega) hr hrAut
      let : IsIrreducible ((labelRepresentation Q).comp N.subtype) :=
        rank_three_normal_restriction_irreducible_of_large_period (by omega) A hA Q hT N (by omega) hr hrN
      obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := N) r hrN
      apply card_dvd_three_of_centralizing_irreducible_with_nearSinger (by omega) hr (by omega)
        φ ψ hψ _ hComm g ((orderOf_injective φ hφ g).trans hg)
      intro W hW
      let S : Subrepresentation ((labelRepresentation Q).comp N.subtype) := ⟨W, fun n _ hv => hW n _ hv⟩
      exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
        (congrArg Subrepresentation.toSubmodule)
  | false =>
      let E := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (HyperbolicSpace d)).symm
      have hPresB (g : Q) (x y : HyperbolicSpace d) :
          polarBilin A (g.val x) (g.val y) = polarBilin A x y := by
        simp only [polarBilin_apply_apply,polar,← map_add g.val,hpres]
      have hSinger {r : ℕ} (hr : IsPrimitivePrimeDivisor r (2*d)) {g c : Q}
          (hg : orderOf g.val = r) (hgc : Commute g.val c.val) : orderOf c.val ∣ 2^d+1 := by
        let : Fact r.Prime := ⟨hr.prime⟩
        have hh := order_dvd_norm_one_of_commutes_primitive (g := E g.val) (c := E c.val) (by omega) hr hV
          ((MulEquiv.orderOf_eq _ _).trans hg) (hgc.map E.toMonoidHom)
          (polarBilin A) hnd (hPresB g) (hPresB c)
        rwa [MulEquiv.orderOf_eq] at hh
      have hRC {r : ℕ} (hr : IsPrimitivePrimeDivisor r (2*d)) : ¬ r ∣ Nat.card C := by
        intro h
        let : Fact r.Prime := ⟨hr.prime⟩
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G := C) r h
        obtain ⟨n,hn⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 h₂
        have hh := hSinger hr (g := c.val) (c := n.val)
          ((orderOf_injective ψ hψ c).trans hc) (hComm c n)
        change orderOf (φ n) ∣ _ at hh
        rw [(orderOf_injective φ hφ n).trans hn] at hh
        exact Nat.prime_two.not_dvd_one (by simpa using Nat.dvd_sub hh (dvd_pow_self 2 (by omega : d ≠ 0)))
      have hNS := sign_factor_dvd_card_of_nonsingular_transitive hStd Q.subtype hpres
        (fun x y hx hy => hT x y (fun hz => hx (hz ▸ map_zero A)) (fun hz => hy (hz ▸ map_zero A))
          (((zero_or_one_zmod (A x)).resolve_left hx).trans ((zero_or_one_zmod (A y)).resolve_left hy).symm))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hNS
      obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
      have hrPlus := (hr.dvd_add_one_iff (by omega) d).mpr
        ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
      have hrAut := prime_dvd_aut_of_not_dvd_ker hr.prime (hrPlus.trans (show 2^d+1 ∣ Nat.card Q from hNS)) (hRC hr)
      have hrN := rank_three_orthogonal_primitive_dvd_card hd hmodel hSp (by omega) hr hrAut
      let : Fact r.Prime := ⟨hr.prime⟩
      obtain ⟨n,hn⟩ := exists_prime_orderOf_dvd_card' (G := N) r hrN
      have hOne : Nat.card C = 1 := by
        by_contra h
        obtain ⟨q,hq,hqC⟩ := Nat.exists_prime_and_dvd h
        let : Fact q.Prime := ⟨hq⟩
        obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G := C) q hqC
        have hqD := hSinger hr (g := n.val) (c := c.val)
          ((orderOf_injective φ hφ n).trans hn) (hComm c n).symm
        change orderOf (ψ c) ∣ _ at hqD
        rw [(orderOf_injective ψ hψ c).trans hc] at hqD
        exact hRC (primitive_of_dyadic_plus_factor hq hPow hqD) hqC
      rw [hOne]
      decide

open GateSemantics NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- The actual dyadic rank-three orthogonal branch recognizes either
sign directly from its even orthogonal normal-subgroup model. -/
theorem canonical_rank_three_dyadic_orthogonal_of_model
    {k : ℕ} (hd : 16 ≤ k+1) {e : ℕ} (hPow : k+1 = 2^(e+1)) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    let Q := canonicalLabelQuotient s u hn
    a = k+1 ∧ f = 1 ∧ split = ε ∧ N.map Q.subtype = elementaryGroup A ∧
      HasSimpleCore Q ∧ N.index ∣ 2 ∧
      Function.Injective (MulAut.conjNormal : Q →* MulAut N) ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 2], RankThreeAlternatives K A (k+1) Q := by
  let : IsSimpleGroup N := hmodel.isSimpleGroup_of_mem_classicalTags (by cases split <;> decide)
  have ⟨hf,ha⟩ : 1 ≤ f ∧ 4 ≤ a := by cases split <;> exact hmodel.admissible.2
  have h4 : 4 ∣ Nat.card N := by
    have hExp : 2 ≤ f*(a*(a-1)) := by
      exact (show 2 ≤ 1*(4*3) by decide).trans (Nat.mul_le_mul hf (Nat.mul_le_mul ha (by omega)))
    rw [card_even_projective_orthogonal_of_model (hmodel.statedClassicalModel_of_ne_zero (by omega)),
      orthogonalOrder, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hExp) _) _
  have hNA : ¬ IsMulCommutative N := by
    intro h
    let : IsMulCommutative N := h
    have hp := Group.is_simple_iff_prime_card.mp (show IsSimpleGroup N from inferInstance)
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ((by decide : 2 ∣ 4).trans h4)
    rw [← he] at h4
    exact (by decide : ¬ (4 : ℕ) ∣ 2) h4
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have hC := dyadic_rank_three_orthogonal_centralizer_card_dvd_three
    hd hPow hA (canonicalLabelQuotient s u hn) hO hT N hmodel
  exact canonical_rank_three_dyadic_orthogonal_of_small_centralizer
    hd hPow A hA s u hn hO hU hm N hNA hC hmodel

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
