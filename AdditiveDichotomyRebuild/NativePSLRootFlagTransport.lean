import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherGeometry
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLinearSinger
import AdditiveDichotomyRebuild.NativePSLRootFlagGeometry
import CFSG.LieType.SemisimpleCentralizers.HeldLangCoverLift
import CFSG.LieType.Steinberg.CentralExt.SLMilnor

/-! Pass the rank-one action through the actual perfect central lift;
a lift of a defining-characteristic root is unique by its order. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.LargeExtraspecial.A2Mod
open CFSG.LieType.SpecialLinear
open CFSG.LieType.SemisimpleCentralizers.HeldLang CFSG.LieType.Steinberg.CentralExt.SLClosed
open NativeResidualAlmostSimple NativeResidualTensorFactors NativePSLRootFlagGeometry
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The standard coordinate root is literally the coordinate subspace of
the first-row radical used in the existing Fourier calculation. -/
def standardLineRoot {K : Type} [Field K] {m : ℕ} (i : Fin (m+1)) : RootPair K (m+2) :=
  ⟨Pi.single 0 1,Pi.single i.succ 1,Pi.single_ne_zero_iff.mpr one_ne_zero,
    Pi.single_ne_zero_iff.mpr one_ne_zero,by
      rw [_root_.single_dotProduct,Pi.single_eq_of_ne (Fin.succ_ne_zero i),mul_zero]⟩

theorem standardLineRoot_root {K : Type} [Field K] {m : ℕ} (i : Fin (m+1)) (t : K) :
    (standardLineRoot i).root t = slRowTranslation (Pi.single i t) := by
  apply Subtype.ext
  rw [RootPair.root,coe_tv ((standardLineRoot i).root_dot t)]
  change 1 + vecMulVec (Pi.single (0:Fin (m+2)) (1:K)) (t • Pi.single i.succ 1) =
    fromBlocksFirst m K 1 _ 0 1
  ext a b
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · rw [fromBlocksFirst_apply_zero_zero]
      simp [Matrix.add_apply,Matrix.vecMulVec_apply,Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    · rw [fromBlocksFirst_apply_zero_succ]
      change (1 : Matrix (Fin (m+2)) (Fin (m+2)) K) 0 b.succ +
        (Pi.single (0:Fin (m+2)) (1:K) : Fin (m+2) → K) 0 *
          (t • (Pi.single i.succ (1:K) : Fin (m+2) → K)) b.succ =
          (Pi.single i t : Fin (m+1) → K) b
      by_cases h : b=i
      · subst b
        simp [Matrix.one_apply,Ne.symm (Fin.succ_ne_zero i)]
      · simp [Matrix.one_apply,Ne.symm (Fin.succ_ne_zero b),h]
  · refine Fin.cases ?_ (fun b => ?_) b
    · rw [fromBlocksFirst_apply_succ_zero]
      simp [Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.one_apply,Fin.succ_ne_zero a]
    · rw [fromBlocksFirst_apply_succ_succ]
      have h : a.succ = b.succ ↔ a = b :=
        ⟨fun hab => Fin.succ_injective _ hab,congrArg Fin.succ⟩
      simp [Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.one_apply,Fin.succ_ne_zero a,h]

private theorem eq_of_central_projection_of_pow
    {E H : Type} [Group E] [Group H] (π : E →* H) (hc : π.ker ≤ Subgroup.center E)
    {p c : ℕ} (hcop : Nat.Coprime c p) (hker : ∀ z ∈ π.ker, z^c = 1)
    {x y : E} (hx : x^p=1) (hy : y^p=1) (he : π x = π y) : x=y := by
  let z := x⁻¹*y
  have hz : z ∈ π.ker := by
    change π (x⁻¹*y) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hxy : y = x*z := by dsimp [z]; group
  have hcom : Commute x z := Subgroup.mem_center_iff.mp (hc hz) x
  have hzp : z^p=1 := by rwa [hxy,hcom.mul_pow,hx,one_mul] at hy
  have hz1 := pow_gcd_eq_one.mpr ⟨hker z hz,hzp⟩
  rw [hcop.gcd_eq_one,pow_one] at hz1
  rw [hxy,hz1,mul_one]

private theorem prime_coprime_prime_pow_sub_one {p f : ℕ} (hp : p.Prime) (hf : 0 < f) :
    Nat.Coprime (p^f-1) p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hd := Nat.dvd_sub (dvd_pow_self p hf.ne') h
  have hpos : 1 ≤ p^f := Nat.one_le_pow _ _ hp.pos
  rw [show p^f-(p^f-1) = 1 by omega] at hd
  exact hp.not_dvd_one hd

/-- Take the actual SL cover and transport the represented root through
its original projective automorphism and its prime-to-defining-characteristic
central kernel. This applies to both ordinary and form-normalized images. -/
theorem psl_actual_root_transport_including_binary
    {G : Type} [Group G] [Finite G] (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 3 ≤ n) (h2 : p^f=2 → 5 ≤ n)
    (h4 : ¬ (n=3 ∧ p^f=4)) (h3 : ¬ (n=4 ∧ p^f=3))
    (hM : LieModel A.simpleSubgroup .PSL n p f) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Nat.card F = p^f ∧
      ∃ (u : A.simpleSubgroup ≃* projectiveSL n F) (b : SL(n,F) →* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = proj n F ∧
        ∀ (g : G) (X : RootPair F n),
          ∃ (Y : RootPair F n) (e : Equiv.Perm F), ∀ t,
            g*(b (X.root t)).val*g⁻¹ = (b (Y.root (e t))).val := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨F,_,_,hF,⟨u⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hM
  let : Fintype F := Fintype.ofFinite F
  have hp := hM.admissible.1
  have hf := hM.admissible.2.1
  let : CharP F p := finite_field_prime_power_characteristic hp hf hF
  let π := socleLiftProjection A
  let φ := u.toMonoidHom.comp π
  let q := proj (k+1) F
  have hφ : Function.Surjective φ := u.surjective.comp (socleLiftProjection_surjective A)
  have hφker : φ.ker = π.ker := by
    ext x
    exact u.map_eq_one_iff
  have hφc : φ.ker ≤ Subgroup.center (socleLift A) := by
    rw [hφker]
    exact socleLiftProjection_ker_central A
  obtain ⟨b,hb,hbs⟩ := exists_surjective_lift q φ (proj_surjective _ _) hφ hφc (socleLift_perfect A)
    (fun _ _ _ ξ hξ hξc => by
      by_cases hF₂ : Nat.card F = 2
      · have hn₅ := h2 (hF.symm.trans hF₂)
        exact sl_exists_section_of_four_le (by omega) hξ hξc
      have hF₄ : ¬ (k=2 ∧ Nat.card F=4) := by
        rintro ⟨hk,hK⟩
        exact h4 ⟨by omega,by omega⟩
      have hF₃ : ¬ (k=3 ∧ Nat.card F=3) := by
        rintro ⟨hk,hK⟩
        exact h3 ⟨by omega,by omega⟩
      exact sl_exists_section_of_separating (by omega)
        (separating_of_card (by omega) hF₂ hF₄ hF₃) hξ hξc)
  have hKer (z : socleLift A) (hz : z ∈ π.ker) : z^(p^f-1) = 1 := by
    obtain ⟨x,rfl⟩ := hbs z
    have hx : q x = 1 := by
      rw [← hb]
      change u (π (b x)) = 1
      rw [MonoidHom.mem_ker.mp hz,map_one]
    let a : scalars (k+1) F := ⟨x,proj_eq_one_iff.mp hx⟩
    have ha : orderOf a ∣ p^f-1 := by
      apply (orderOf_dvd_natCard a).trans
      rw [card_scalars_eq_gcd F (by omega),hF]
      exact Nat.gcd_dvd_right _ _
    have hxPow : x^(p^f-1) = 1 :=
      congrArg Subtype.val ((orderOf_dvd_iff_pow_eq_one).mp ha)
    rw [← map_pow,hxPow,map_one]
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  let : (socleLift A).Normal := inferInstance
  let qG := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨F,inferInstance,inferInstance,hF,u,b,MonoidHom.ext hb,?_⟩
  intro g X
  let α := u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup) (qG g)).trans u)
  obtain ⟨Y,e,hXY⟩ := automorphism_transports_root hn α X
  refine ⟨Y,e,fun t => ?_⟩
  let x := MulAut.conjNormal (H := socleLift A) g (b (X.root t))
  let y := b (Y.root (e t))
  have hx : x^p=1 := by
    dsimp only [x]
    rw [← map_pow,← map_pow,RootPair.root_pow_prime,map_one,map_one]
  have hy : y^p=1 := by
    dsimp only [y]
    rw [← map_pow,RootPair.root_pow_prime,map_one]
  have hAct (z : socleLift A) : u (π (MulAut.conjNormal (H := socleLift A) g z)) =
      α (u (π z)) := by
    simp only [α,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    congr 1
  have he : π x = π y := u.injective (by
    change u (π (MulAut.conjNormal (H := socleLift A) g (b (X.root t)))) = _
    rw [hAct,show u (π (b (X.root t))) = q (X.root t) from hb _,
      show u (π y) = q (Y.root (e t)) from hb _]
    exact hXY t)
  exact congrArg Subtype.val
    (eq_of_central_projection_of_pow π (socleLiftProjection_ker_central A)
      (prime_coprime_prime_pow_sub_one hp hf) hKer hx hy he)


/-- The nonbinary form of the actual root transport. -/
theorem psl_actual_root_transport
    {G : Type} [Group G] [Finite G] (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n p f : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ p^f)
    (h4 : ¬ (n=3 ∧ p^f=4)) (h3 : ¬ (n=4 ∧ p^f=3))
    (hM : LieModel A.simpleSubgroup .PSL n p f) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Nat.card F = p^f ∧
      ∃ (u : A.simpleSubgroup ≃* projectiveSL n F) (b : SL(n,F) →* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = proj n F ∧
        ∀ (g : G) (X : RootPair F n),
          ∃ (Y : RootPair F n) (e : Equiv.Perm F), ∀ t,
            g*(b (X.root t)).val*g⁻¹ = (b (Y.root (e t))).val :=
  psl_actual_root_transport_including_binary A hn (by omega) h4 h3 hM

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
