import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSingularDivisor
import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenOrthogonal
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer

/-! An even orthogonal candidate at prime rank is the derived orthogonal
group on the original quadratic labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap NativePauliTransitiveCore
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration CFSG.ClassicalGroups.Orthogonal
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private def binaryOmegaToProjective {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → ZMod 2) → ZMod 2) : StatedOmega F ≃* StatedProj (StatedOmega F) := by
  have h : StatedScalars ι (ZMod 2) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x,rfl⟩
    have hx : x = 1 := (show ∀ y : (ZMod 2)ˣ, y = 1 by decide) x
    simp [hx]
  have h' : (StatedScalars ι (ZMod 2)).subgroupOf (StatedOmega F) = ⊥ := by
    rw [h,Subgroup.bot_subgroupOf]
  exact QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq h'.symm)

theorem card_standard_binary_omega {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {k : ℕ} (hk : 4 ≤ k) {ε : Bool} {A : QuadraticForm (ZMod 2) V}
    (hA : IsStdSpace ε A (k+1)) : Nat.card (elementaryGroup A) = orthogonalOrder ε (k+1) 1 := by
  let O := TauCeti.QuadraticMap.orthogonalGroup A
  have hO (g : O) (x : V) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp g.property x
  obtain ⟨_,he,_,_⟩ := orthogonal_core_of_containment (by omega) A hA O hO
    (elementaryGroup_le_orthogonalGroup A)
  apply card_even_projective_orthogonal_of_model
  cases ε
  · obtain ⟨e⟩ := he
    exact ⟨⟨Nat.prime_two,le_rfl,show 4 ≤ k+1 by omega⟩,ZMod 2,inferInstance,inferInstance,
      by rw [Nat.card_zmod,pow_one],1,1,by decide,⟨e.trans (binaryOmegaToProjective _)⟩⟩
  · obtain ⟨e⟩ := he
    exact ⟨⟨Nat.prime_two,le_rfl,show 4 ≤ k+1 by omega⟩,ZMod 2,inferInstance,inferInstance,
      by rw [Nat.card_zmod,pow_one],⟨e.trans (binaryOmegaToProjective _)⟩⟩

section ActualLinearAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {k : ℕ} {ε : Bool} {A : QuadraticForm (ZMod 2) V} {Q : Subgroup (V ≃ₗ[ZMod 2] V)}

omit [Fintype V] in
theorem card_normal_subgroup_dvd_ambient_sp (hk : 1 ≤ k) (hA : IsStdSpace ε A (k+1))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (N : Subgroup Q) :
    Nat.card N ∣ Nat.card (StatedSp (k+1) (ZMod 2)) := by
  obtain ⟨hfd,hdim,hnd⟩ : FiniteDimensional (ZMod 2) V ∧
      Module.finrank (ZMod 2) V = 2*(k+1) ∧ (polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hA
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hA
      exact isometry_plus_facts e he
  let : FiniteDimensional (ZMod 2) V := hfd
  let B := polarBilin A
  have hB : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hJ : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  obtain ⟨E⟩ := nonempty_isometryGroup_mulEquiv_statedSp hB hnd hdim
  let j := (Q.subtype.comp N.subtype).codRestrict J (fun g => hJ g.val.property)
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : J => z.val) h))
  have hdvd := Subgroup.card_dvd_of_injective j hj
  rw [Nat.card_congr E.toEquiv] at hdvd
  exact hdvd

theorem rank_three_orthogonal_eq_of_same_order
    (hk : 4 ≤ k) (hA : IsStdSpace ε A (k+1))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup Q) [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hcardN : Nat.card N = orthogonalOrder ε (k+1) 1) :
    N.map Q.subtype = elementaryGroup A := by
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  have hperf : commutator N = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator N)).resolve_left
      fun h => hNA ((commutator_eq_bot_iff N).mp h)
  let j := Q.subtype.comp N.subtype
  have hj : Function.Injective j := Q.subtype_injective.comp N.subtype_injective
  have hJ : j.range ≤ TauCeti.QuadraticMap.orthogonalGroup A := by
    rintro _ ⟨x,rfl⟩
    exact hO x.val.property
  have hdim : FiniteDimensional (ZMod 2) V ∧
      Module.finrank (ZMod 2) V = 2*(k+1) ∧ (polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hA
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hA
      exact isometry_plus_facts e he
  let : FiniteDimensional (ZMod 2) V := hdim.1
  have hΩ := commutator_orthogonalGroup_eq_elementaryGroup_f2 hdim.2.2 (by omega) (Or.inl (by omega))
  have hm := map_commutator_eq j
  rw [hperf, Subgroup.map_top] at hm
  have hle : j.range ≤ elementaryGroup A := by
    rw [hm,hΩ.symm]
    exact Subgroup.commutator_mono hJ hJ
  have hcard : Nat.card N = Nat.card (elementaryGroup A) :=
    hcardN.trans (card_standard_binary_omega hk hA).symm
  have hcard' : Nat.card j.range = Nat.card (elementaryGroup A) :=
    (Nat.card_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hcard
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard'.ge
  change (Q.subtype.comp N.subtype).range = elementaryGroup A at heq
  rw [MonoidHom.range_comp,Subgroup.range_subtype] at heq
  exact heq

/-- Nonsingular level transitivity and a faithful simple normal socle
identify the actual ambient orthogonal subgroup and its form sign. -/
theorem rank_three_even_orthogonal_identifies_actual_core
    (hk : 4 ≤ k) (hp : (k+1).Prime) (hA : IsStdSpace ε A (k+1))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (htrans : ∀ x y, A x ≠ 0 → A y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal : Q →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    a = k+1 ∧ f = 1 ∧ split = ε ∧ N.map Q.subtype = elementaryGroup A := by
  classical
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  have hpres (g : Q) (x : V) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hAut := (sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres htrans).trans
    (Subgroup.card_dvd_of_injective MulAut.conjNormal hfaith)
  obtain ⟨ha,hf,hs⟩ := even_orthogonal_parameters_of_rank_three_orbit hp (by omega)
    hmodel (card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N) hAut
  subst a f split
  refine ⟨rfl,rfl,rfl,?_⟩
  exact rank_three_orthogonal_eq_of_same_order hk hA hO N hNA
    (card_even_projective_orthogonal_of_model (hmodel.statedClassicalModel_of_ne_zero (by omega)))

theorem card_ambient_split_orthogonal_dvd_twice {A : QuadraticForm (ZMod 2) V}
    (hk : 4 ≤ k) (hA : IsStdSpace true A (k+1)) :
    Nat.card (TauCeti.QuadraticMap.orthogonalGroup A) ∣ orthogonalOrder true (k+1) 1 * 2 := by
  let O := TauCeti.QuadraticMap.orthogonalGroup A
  have hE := elementaryGroup_le_orthogonalGroup A
  let S : Subgroup O := (elementaryGroup A).subgroupOf O
  obtain ⟨e,he⟩ := hA
  obtain ⟨hFD,hdim,hnd⟩ := isometry_plus_facts e he
  let : FiniteDimensional (ZMod 2) V := hFD
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  have hi : S.index ∣ 2 := orthogonal_core_index_dvd_two hnd (by omega) le_rfl hE
  have hc := S.card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE).toEquiv,
    card_standard_binary_omega (ε := true) hk ⟨e,he⟩] at hc
  exact hc ▸ Nat.mul_dvd_mul_left _ hi

/-- In the dyadic split action the full-rank candidate is literally the
derived group. The only other surviving orthogonal model has nonsplit
sign and rank one smaller. -/
theorem rank_three_dyadic_even_orthogonal_identifies_candidate
    (hk : 4 ≤ k) (hd16 : 16 ≤ k+1) {e : ℕ} (hpow : k+1 = 2^(e+1))
    {A : QuadraticForm (ZMod 2) V} (hA : IsStdSpace true A (k+1))
    (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [IsSimpleGroup N] (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal : Q →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    f = 1 ∧ ((a = k+1 ∧ split = true ∧ N.map Q.subtype = elementaryGroup A) ∨
      (a = k ∧ split = false)) := by
  classical
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  let : Fintype Q := Fintype.ofFinite Q
  let : Finite N := Subtype.finite
  have hpres (g : Q) (x : V) : A (g.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x
  have hns (x y : V) (hx : A x ≠ 0) (hy : A y ≠ 0) : ∃ g : Q, g.val x = y :=
    hT x y (fun hz => hx (hz ▸ map_zero A)) (fun hz => hy (hz ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have hD := Subgroup.card_dvd_of_injective MulAut.conjNormal hfaith
  have hA₀ := (sign_factor_dvd_card_of_nonsingular_transitive hA Q.subtype hpres hns).trans hD
  have hA₁ := (preceding_rank_factor_dvd_card_of_singular_transitive (by omega) hA Q.subtype hpres
    (fun x y hx hy hAx hAy => hT x y hx hy (hAx.trans hAy.symm))).trans hD
  have hS : 2^((k+1)-1)+1 ∣ Nat.card (MulAut N) := by
    simpa only [Nat.add_sub_cancel,ite_true] using hA₁
  obtain ⟨rfl,hRank⟩ := even_orthogonal_dyadic_parameters_of_split_orbits hpow hd16 hmodel
    (card_normal_subgroup_dvd_ambient_sp (by omega) hA hO N) (by simpa only [ite_true] using hA₀) hS
  refine ⟨rfl,?_⟩
  rcases hRank with rfl | ⟨ha,hs⟩
  · let O := TauCeti.QuadraticMap.orthogonalGroup A
    let j := (Q.subtype.comp N.subtype).codRestrict O (fun g => hO g.val.property)
    have hj : Function.Injective j := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun g : O => g.val) h))
    have hdvd := (Subgroup.card_dvd_of_injective j hj).trans (card_ambient_split_orthogonal_dvd_twice hk hA)
    have hc := card_even_projective_orthogonal_of_model (hmodel.statedClassicalModel_of_ne_zero (by omega))
    have hs : split = true := by
      cases split
      · exact (nonsplit_binary_orthogonal_order_not_dvd_split (by omega) (hc ▸ hdvd)).elim
      · rfl
    subst split
    exact Or.inl ⟨rfl,rfl, rank_three_orthogonal_eq_of_same_order hk hA hO N hNA hc⟩
  · exact Or.inr ⟨by omega,hs⟩

end ActualLinearAction

open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- The even orthogonal candidate in the literal fourth-moment-three
Pauli action is the derived orthogonal group of the preserved form. -/
theorem canonical_rank_three_even_orthogonal_is_literal_omega
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    a = k+1 ∧ f = 1 ∧ split = ε ∧
      N.map (canonicalLabelQuotient s u hn).subtype = elementaryGroup A := by
  classical
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have htrans (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : canonicalLabelQuotient s u hn, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  exact rank_three_even_orthogonal_identifies_actual_core hk hp hA hO htrans N hNA hfaith hmodel

/-- The recognized orthogonal socle supplies the actual simple core and
the orthogonal branch of the original rank-three alternatives. -/
theorem canonical_rank_three_omega_hasSimpleCore_and_alternatives
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    let Q := canonicalLabelQuotient s u hn
    HasSimpleCore Q ∧ N.index ∣ 2 ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 2], RankThreeAlternatives K A (k+1) Q := by
  let Q := canonicalLabelQuotient s u hn
  have hM := (canonical_rank_three_even_orthogonal_is_literal_omega
    hk hp A hA s u hn hO hU hm N hNA hfaith hmodel).2.2.2
  have hE : elementaryGroup A ≤ Q := hM ▸ Subgroup.map_subtype_le N
  have hN : N = (elementaryGroup A).subgroupOf Q := by
    change N = (elementaryGroup A).comap Q.subtype
    rw [← hM,Subgroup.comap_map_eq_self_of_injective Q.subtype_injective]
  have hdim : 6 ≤ Module.finrank (ZMod 2) (HyperbolicSpace (k+1)) := by
    rw [Module.finrank_prod]
    simp [BinarySpace]
    omega
  have hI : (elementaryGroup A).relIndex Q ∣ 2 :=
    orthogonal_core_index_dvd_two (standard_quadratic_nondegenerate (by omega) hA) hdim hO hE
  exact ⟨rank_three_hasSimpleCore_of_elementary (by omega) hA hE hO,
    hN.symm ▸ hI,fun _ _ _ _ => Or.inl hE⟩

/-- The binary split action at dyadic rank supplies the original
orthogonal alternative when its candidate has full rank. -/
theorem canonical_rank_three_dyadic_orthogonal_alternatives
    {k : ℕ} (hk : 4 ≤ k) (hd16 : 16 ≤ k+1) {e : ℕ} (hpow : k+1 = 2^(e+1))
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    let Q := canonicalLabelQuotient s u hn
    f = 1 ∧ ((a = k+1 ∧ split = true ∧ HasSimpleCore Q ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 2], RankThreeAlternatives K A (k+1) Q) ∨
      (a = k ∧ split = false)) := by
  classical
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  obtain ⟨hf,hRank⟩ := rank_three_dyadic_even_orthogonal_identifies_candidate
    hk hd16 hpow hA hO hT N hNA hfaith hmodel
  refine ⟨hf,hRank.imp ?_ id⟩
  rintro ⟨ha,hs,hM⟩
  have hE := hM ▸ Subgroup.map_subtype_le N
  exact ⟨ha,hs,rank_three_hasSimpleCore_of_elementary (by omega) hA hE hO,
    fun _ _ _ _ => Or.inl hE⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
