import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOrbitDivisor
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenSymplectic
import CFSG.ClassicalGroups.Alternating.Generation
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag
open CFSG.ComponentClassification.OuterAutomorphisms CFSG.Timmesfeld
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.ClassicalGroups.Alternating CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open NativePauliTransitiveCore
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance rankThreeSymplecticPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem two_not_dvd_binary_factor {n : ℕ} (hn : 0 < n) : ¬ 2 ∣ 2^n-1 := by
  intro h
  have he := Nat.dvd_sub (dvd_pow_self 2 hn.ne') h
  rw [Nat.sub_sub_self Nat.one_le_two_pow] at he
  exact (by decide : ¬ 2 ∣ (1:ℕ)) he

/-- The odd binary field factor is coprime to two. -/
theorem two_gcd_binary_factor {f : ℕ} (hf : 0 < f) :
    Nat.gcd 2 (2^f-1) = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (2^f-1)) with h | h
  · exact h
  · have ht := Nat.gcd_dvd_right 2 (2^f-1)
    rw [h] at ht
    exact (two_not_dvd_binary_factor hf ht).elim

/-- In characteristic two the stated symplectic group has no scalar projective kernel. -/
def statedSpEquivProjectiveOfCharTwo {K : Type} [Field K] [CharP K 2] (a : ℕ) :
    StatedSp a K ≃* StatedProj (StatedSp a K) := by
  let Q := (StatedScalars (Fin a ⊕ Fin a) K).subgroupOf (StatedSp a K)
  let π := QuotientGroup.mk' Q
  refine MulEquiv.ofBijective π ⟨?_,QuotientGroup.mk'_surjective _⟩
  apply (MonoidHom.ker_eq_bot_iff π).mp
  rw [QuotientGroup.ker_mk']
  exact CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot

/-- One primitive prime from a quadratic orbit forces the rank-d
symplectic group over the binary field. -/
theorem even_symplectic_parameters_of_one_rank_three_prime {N K V : Type} [Group N] [Finite N]
    [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {a f d q : ℕ}
    (ha : 2 ≤ a) (hf : 1 ≤ f) (hK : Nat.card K = 2^f)
    (hp : d.Prime) (hd : 3 < d) (hq : q.Prime) (hq2 : q ≠ 2)
    (hord : d ∣ orderOf (2 : ZMod q))
    (e : N ≃* StatedProj (StatedSp a K))
    (hAut : q ∣ Nat.card (MulAut N))
    (ρ : N →* (V ≃ₗ[ZMod 2] V)) (hρ : Function.Injective ρ)
    (hV : Module.finrank (ZMod 2) V = 2*d) :
    a = d ∧ f = 1 := by
  let pi := statedSpEquivProjectiveOfCharTwo (K := K) a
  let E := e.trans pi.symm
  let σ := ρ.comp E.symm.toMonoidHom
  have hσ : Function.Injective σ := hρ.comp E.symm.injective
  have haf : a*f ≤ d := by
    by_cases hlarge : 4 ≤ a*f
    · obtain ⟨r,hr,hr2,hord,hrdiv⟩ :=
        NativeCFSGSymplecticModularDegrees.exists_dimension_prime hK hlarge
      let : Fact r.Prime := ⟨hr⟩
      have hle := orderOf_two_le_finrank_of_dvd_card σ.range hr2 (by
        rw [← Nat.card_congr (MonoidHom.ofInjective hσ).toEquiv]
        exact hrdiv)
      rw [hord,Nat.mul_assoc,hV] at hle
      omega
    · omega
  have hfd : f < d := by
    have h₂ := Nat.mul_le_mul_right f ha
    omega
  have h2f := (Nat.mul_le_mul_right f ha).trans haf
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
  have hdq := hord.trans (ZMod.orderOf_dvd_card_sub_one hne)
  have hdq' := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hdq
  have hout : Nat.card (Outer N) ∣ 2*f := by
    rw [Nat.card_congr (equivalence e).toEquiv]
    have h := (SymplecticHigher.outer_card_dvd Nat.prime_two hf hK ha).1
    rw [two_gcd_binary_factor hf,mul_one] at h
    exact h
  have hout' : ¬ q ∣ Nat.card (Outer N) := by
    intro hqout
    have hle := Nat.le_of_dvd (by omega : 0 < 2*f) (hqout.trans hout)
    omega
  have hqN := outer_prime_in_group hq hout' hAut
  rw [Nat.card_congr E.toEquiv,card_statedSp,hK,← pow_mul] at hqN
  have hqProd := (hq.dvd_mul.mp hqN).resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  obtain ⟨j,hj,hqd⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).mp hqProd
  rw [← pow_mul] at hqd
  have hpow : (2 : ZMod q) ^ (f*(2*j)) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub Nat.one_le_two_pow] at hqd
    push_cast at hqd
    exact sub_eq_zero.mp hqd
  have hmul : d ∣ 2*(f*j) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm f 2 j] using
      hord.trans (orderOf_dvd_of_pow_eq_one hpow)
  have hdiv := (hp.dvd_mul.mp hmul).resolve_left
    (fun h => (by omega : d ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hjpos := (Finset.mem_Icc.mp hj).1
  have hjrank := (Finset.mem_Icc.mp hj).2
  have hda := (Nat.le_of_dvd (by omega : 0 < j)
    ((hp.dvd_mul.mp hdiv).resolve_left (Nat.not_dvd_of_pos_of_lt hf hfd))).trans hjrank
  have had : a ≤ d :=
    (show a ≤ a*f by simpa only [mul_one] using Nat.mul_le_mul_left a hf).trans haf
  have haeq := le_antisymm had hda
  subst a
  have hfone : f ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using haf) (by omega)
  exact ⟨rfl,by omega⟩

/-- An orthogonal label action cannot contain a subgroup of the
order of the full symplectic group. -/
theorem no_full_symplectic_subgroup_of_quadratic_level
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {d : ℕ} (hdim : finrank (ZMod 2) V = 2*d) (A : QuadraticForm (ZMod 2) V)
    (hnd : (polarBilin A).Nondegenerate) (x : V) (hx : x ≠ 0) (hAx : A x = 0)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V)) (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (N : Subgroup Q) (hcard : Nat.card N = Nat.card (StatedSp d (ZMod 2))) : False := by
  let B := polarBilin A
  have hB : B.IsAlt := by
    intro v
    change polarBilin A v v = 0
    rw [polarBilin_apply_apply,polar_self]
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A v)
  let J := TauCeti.BilinForm.isometryGroup B
  have hle : Q ≤ J := by
    intro g hg
    apply TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    intro v w
    have he := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hQ hg)
    simp only [B,polarBilin_apply_apply,polar,← map_add g,he]
  obtain ⟨E⟩ := BinaryStabilizer.nonempty_isometryGroup_mulEquiv_statedSp hB hnd hdim
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite (V ≃ₗ[ZMod 2] V) :=
    Finite.of_injective (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  have hJcard : Nat.card J = Nat.card N := (Nat.card_congr E.toEquiv).trans hcard.symm
  have hEq : Q = J := Subgroup.eq_of_le_of_card_ge hle
    (hJcard.trans_le (Nat.card_le_card_of_injective N.subtype Subtype.val_injective))
  obtain ⟨y,hy⟩ : ∃ y, B y x = 1 := by
    by_contra! h
    exact hx (hnd.2 x fun v => (zero_or_one_zmod (B v x)).resolve_right (h v))
  let T := symplecticTransvection B hB x 1
  have hT : T.toLinearEquiv ∈ J := TauCeti.BilinForm.mem_isometryGroup_iff.mpr
    (mem_bilinIsometryGroup.mp (symplecticTransvection_mem_bilinIsometryGroup hB x 1))
  have hTv : T.toLinearEquiv y = y + x := by
    change (T : V →ₗ[ZMod 2] V) y = _
    rw [symplecticTransvection_apply,hy,one_mul,one_smul]
  have hpol : polar A y x = 1 := by simpa only [B,polarBilin_apply_apply] using hy
  have hb := TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hQ (hEq.symm ▸ hT)) y
  rw [hTv,QuadraticMap.map_add A y x,hAx,add_zero,hpol] at hb
  exact one_ne_zero (add_left_cancel (hb.trans (add_zero _).symm))

open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- The actual canonical rank-three action at prime width has no
even-characteristic symplectic socle with faithful ambient conjugation. -/
theorem canonical_rank_three_no_even_symplectic_socle
    {k : ℕ} (hk : 4 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {a f : ℕ} (hmodel : LieModel N .PSp a 2 f) : False := by
  classical
  let Q := canonicalLabelQuotient s u hn
  let : Fintype Q := Fintype.ofSurjective (canonicalLabelProjection s u hn)
    (canonicalLabelProjection_surjective s u hn)
  let : Finite N := Subtype.finite
  have hpres (g : Q) (v : HyperbolicSpace (k+1)) : A (g.val v) = A v :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) v
  have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
  have htrans (x y : HyperbolicSpace (k+1)) (hx : A x ≠ 0) (hy : A y ≠ 0) :
      ∃ g : Q, g.val x = y :=
    hT x y (fun h => hx (h ▸ map_zero A)) (fun h => hy (h ▸ map_zero A))
      (((zero_or_one_zmod (A x)).resolve_left hx).trans
        ((zero_or_one_zmod (A y)).resolve_left hy).symm)
  have h6 : k+1 ≠ 6 := by
    intro hh
    rw [hh] at hp
    exact (by decide : ¬ Nat.Prime 6) hp
  obtain ⟨q,hq,hq2,hord,hAut⟩ := exists_prime_binary_order_dvd_of_nonsingular_transitive
    hk h6 hA Q.subtype hpres htrans MulAut.conjNormal hfaith
  obtain ⟨-,hf,ha,-⟩ := hmodel.admissible
  obtain ⟨-,K,hKfield,hKfin,hK,⟨E⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two hf hK
  let ρ := Q.subtype.comp N.subtype
  have hρ : Function.Injective ρ := Q.subtype_injective.comp N.subtype_injective
  have hdim : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  obtain ⟨rfl,rfl⟩ := even_symplectic_parameters_of_one_rank_three_prime ha hf hK hp
    (by omega) hq hq2 hord E hAut ρ hρ hdim
  let : Fintype K := Fintype.ofFinite K
  let φ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod,hK]
    decide)
  have eN := E.trans ((statedSpEquivProjectiveOfCharTwo (K := K) (k+1)).symm.trans
    (BinarySymplecticSix.statedSpCongr φ (k+1)))
  obtain ⟨⟨x,hx,hAx⟩,_⟩ := exists_quadratic_level_witnesses (by omega : 1 ≤ k) hA
  exact no_full_symplectic_subgroup_of_quadratic_level hdim A
    (standard_quadratic_nondegenerate (by omega) hA) x hx hAx Q hO N (Nat.card_congr eN.toEquiv)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
