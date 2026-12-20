import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryJointWeights

/-! Realization of the adjacent point radicals, their shear, and their
diagonal orthogonal tail in an odd-kernel lift of the elementary group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap Module NativeCoprimeCentralRootLift NativeFiniteFourthMomentEvenOrthogonalWeights
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {K V E M : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group E] [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  {Q : QuadraticForm K V}

private theorem eq_zero_or_one (hK : Nat.card K = 2) (c : K) : c = 0 ∨ c = 1 := by
  by_cases h : c = 0
  · exact Or.inl h
  · obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hK
    exact Or.inr ((hu c h).trans (hu 1 one_ne_zero).symm)

private theorem binary_primitiveCharacter_one (hK : Nat.card K = 2) :
    AddChar.FiniteField.primitiveChar_to_Complex K (1 : K) = -1 := by
  let χ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hv : χ 1 * χ 1 = 1 := by
    rw [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one]
  have hne : χ 1 ≠ 1 := by
    intro h
    have he : χ.mulShift 1 = χ.mulShift 0 := by
      ext t
      change χ (1*t) = χ (0*t)
      rw [one_mul,zero_mul]
      rcases eq_zero_or_one hK t with rfl | rfl
      · rfl
      · rw [h,AddChar.map_zero_eq_one]
    exact one_ne_zero (AddChar.to_mulShift_inj_of_isPrimitive
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K) he)
  change χ 1 = -1
  have hh : (χ 1-1)*(χ 1+1) = 0 := by linear_combination hv
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne))

private theorem conjugate_involutive_lifts {H : Type} [Group H]
    {π : E →* H} (hCent : π.ker ≤ Subgroup.center E) (hC : Nat.Coprime 2 (Nat.card π.ker))
    {g u v : E} (hu : u^2 = 1) (hv : v^2 = 1)
    (h : π g*π u*(π g)⁻¹ = π v) : g*u*g⁻¹ = v := by
  apply unique_pow_lift hCent hC
  · simpa only [map_mul,map_inv] using h
  · calc
      _ = g*u^2*g⁻¹ := conj_pow
      _ = _ := by rw [hu,mul_one,mul_inv_cancel]
  · exact hv

/-- Actual binary point-radical weight multiplicity one is incompatible
with small degree as soon as two orthogonal hyperbolic pairs remain in
the common tail. -/
theorem no_binary_evenOrthogonal_of_point_radical_multiplicity_one
    (hK : Nat.card K = 2) (hQ : (polarBilin Q).Nondegenerate)
    {P R : HypPair Q} (hPR : P.Orth R)
    (hRe : R.e ∈ P.perp) (hRf : R.f ∈ P.perp)
    {L L' : HypPair ((Q.restrict P.perp).restrict (R.restrict hRe hRf).perp)} (hLL' : L.Orth L')
    (hn : 5 ≤ finrank K (R.restrict hRe hRf).perp)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hCent : π.ker ≤ Subgroup.center E)
    (hC : Nat.Coprime 2 (Nat.card π.ker)) (σ : Representation ℂ E M) (hσ : Function.Injective σ)
    (hFix : ∀ v : M, (∀ a : R.perp,
      σ (evenOrthogonalPointLift R π hπ hCent hC (Multiplicative.ofAdd a)) v = v) → v = 0)
    (hMult : ∀ a : R.perp, a ≠ 0 →
      finrank ℂ (polarWeightSpace (σ.comp (evenOrthogonalPointLift R π hπ hCent hC))
        (Q.restrict R.perp) a) ≤ 1)
    (hDim : finrank ℂ M < 2^(2*finrank K (R.restrict hRe hRf).perp-5)) : False := by
  classical
  let S := Q.restrict P.perp
  let R₀ := R.restrict hRe hRf
  let T := R₀.perp
  let Q₀ := S.restrict T
  have hS : (polarBilin S).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hQ₀ : (polarBilin Q₀).Nondegenerate :=
    nondegenerate_polarBilin_restrict (R₀.polarNondegOn_perp hS)
  let i (u : T) : V := u.val.val
  have hiP (u : T) : polar Q P.e (i u) = 0 ∧ polar Q P.f (i u) = 0 :=
    HypPair.mem_perp.mp u.val.property
  have hiR (u : T) : polar Q R.e (i u) = 0 ∧ polar Q R.f (i u) = 0 := by
    obtain ⟨he,hf⟩ := HypPair.mem_perp.mp u.property
    exact ⟨he,hf⟩
  let j : T →ₗ[K] R.perp := (P.perp.subtype.comp T.subtype).codRestrict R.perp
    (fun u => HypPair.mem_perp.mpr (hiR u))
  let U := evenOrthogonalPointLift P π hπ hCent hC
  let W := evenOrthogonalPointLift R π hπ hCent hC
  let A := U.comp T.subtype.toAddMonoidHom.toMultiplicative
  let B := W.comp j.toAddMonoidHom.toMultiplicative
  let eR : P.perp := ⟨R.e,hRe⟩
  let fR : P.perp := ⟨R.f,hRf⟩
  let eP : R.perp := ⟨P.e,HypPair.mem_perp.mpr
    ⟨by rw [polar_comm,hPR.ee],by rw [polar_comm,hPR.ef]⟩⟩
  let fP : R.perp := ⟨P.f,HypPair.mem_perp.mpr
    ⟨by rw [polar_comm,hPR.fe],by rw [polar_comm,hPR.ff]⟩⟩
  let z := U (Multiplicative.ofAdd eR)
  let s := U (Multiplicative.ofAdd fR)
  let s' := W (Multiplicative.ofAdd fP)
  let zc (c : K) := if c = 0 then (1 : E) else z
  have hU (u : P.perp) :
      π (U (Multiplicative.ofAdd u)) = Eom Q P.e (u : V) ∧
      U (Multiplicative.ofAdd u)^2 = 1 := evenOrthogonalPointLift_spec P π hπ hCent hC u
  have hW (u : R.perp) :
      π (W (Multiplicative.ofAdd u)) = Eom Q R.e (u : V) ∧
      W (Multiplicative.ofAdd u)^2 = 1 := evenOrthogonalPointLift_spec R π hπ hCent hC u
  have hA (u : T) : π (A (Multiplicative.ofAdd u)) = Eom Q P.e (i u) ∧
      A (Multiplicative.ofAdd u)^2 = 1 := hU u.val
  have hB (u : T) : π (B (Multiplicative.ofAdd u)) = Eom Q R.e (i u) ∧
      B (Multiplicative.ofAdd u)^2 = 1 := hW (j u)
  have hz : π z = Eom Q P.e R.e ∧ z^2 = 1 := hU eR
  have hs : π s = Eom Q P.e R.f ∧ s^2 = 1 := hU fR
  have hcz (c : K) : π (zc c) = Eom Q P.e (c • R.e) ∧ (zc c)^2 = 1 := by
    rcases eq_zero_or_one hK c with rfl | rfl
    · simp only [zc,ite_true,map_one,zero_smul,one_pow,and_true]
      exact Subtype.ext (eichler_zero_right Q P.e).symm
    · simpa only [zc,one_ne_zero,ite_false,one_smul] using hz
  have hz' : z = W (Multiplicative.ofAdd eP) := by
    apply unique_pow_lift hCent hC
    · rw [hz.1,(hW eP).1]
      exact Subtype.ext (eichler_comm_of_singular P.Q_e R.Q_e hPR.ee)
    · exact hz.2
    · exact (hW eP).2
  have hAZ (u : T) : Commute z (A (Multiplicative.ofAdd u)) :=
    (Commute.all (Multiplicative.ofAdd eR) (Multiplicative.ofAdd u.val)).map U
  have hBZ (u : T) : Commute z (B (Multiplicative.ofAdd u)) := by
    rw [hz']
    exact (Commute.all (Multiplicative.ofAdd eP) (Multiplicative.ofAdd (j u))).map W
  have hZcB (c : K) (u : T) : Commute (zc c) (B (Multiplicative.ofAdd u)) := by
    by_cases hc : c = 0 <;> simp [zc,hc,hBZ u]
  have hZcA (c : K) (u : T) : Commute (zc c) (A (Multiplicative.ofAdd u)) := by
    by_cases hc : c = 0 <;> simp [zc,hc,hAZ u]
  have hAB (u w : T) :
      ⁅A (Multiplicative.ofAdd u),B (Multiplicative.ofAdd w)⁆ = zc (polar Q (i w) (i u)) := by
    apply commutator_eq_of_involutive_lifts hCent hC (hB w).2 (hcz _).2
    · rw [(hA u).1,(hB w).1,(hcz _).1]
      exact adjacent_eichler_commutator hPR (hiP u).1 (hiR u).1 (hiP w).1 (hiR w).1
    · exact (hZcB _ _).map π
  have hABact (u w : T) (v : M) (hv : v ∈ positiveRootSpace σ z) :
      σ (A (Multiplicative.ofAdd u)) (σ (B (Multiplicative.ofAdd w)) v) =
        σ (B (Multiplicative.ofAdd w)) (σ (A (Multiplicative.ofAdd u)) v) := by
    let a := A (Multiplicative.ofAdd u)
    let b := B (Multiplicative.ofAdd w)
    let c := zc (polar Q (i w) (i u))
    have hc : a*b = b*a*c := by
      have he : a*b = ⁅a,b⁆*b*a := by rw [commutatorElement_def]; group
      rw [hAB u w] at he
      calc
        _ = c*b*a := he
        _ = b*c*a := congrArg (fun k : E => k*a) (hZcB _ _).eq
        _ = b*(c*a) := mul_assoc _ _ _
        _ = b*(a*c) := congrArg (fun k : E => b*k) (hZcA _ _).eq
        _ = _ := (mul_assoc _ _ _).symm
    have hc' : σ c v = v := by
      dsimp [c,zc]
      split
      · rw [map_one,Module.End.one_apply]
      · exact mem_positiveRootSpace.mp hv
    change σ a (σ b v) = σ b (σ a v)
    rw [← Module.End.mul_apply,← map_mul,hc,map_mul,Module.End.mul_apply,hc',map_mul,
      Module.End.mul_apply]
  have hTail (g : Gom Q₀) : ∃ t : E, Commute z t ∧
      (∀ u : T, t*A (Multiplicative.ofAdd u)*t⁻¹ = A (Multiplicative.ofAdd (g.app u))) ∧
      (∀ u : T, t*B (Multiplicative.ofAdd u)*t⁻¹ = B (Multiplicative.ofAdd (g.app u))) := by
    obtain ⟨k₀,hk₀,hkT,hk₀Fix⟩ := exists_extend_of_mem_elementaryGroup_restrict g.property
    obtain ⟨k,hk,hkP,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict hk₀
    obtain ⟨t,ht⟩ := hπ ⟨k,hk⟩
    have hp : (π t).app P.e = P.e := by
      rw [ht]
      exact hkFix P.e (fun v hv => (HypPair.mem_perp.mp hv).1)
    have hr : (π t).app R.e = R.e := by
      rw [ht]
      change k (eR : V) = R.e
      rw [hkP eR]
      exact congrArg Subtype.val (hk₀Fix eR (fun v hv => (HypPair.mem_perp.mp hv).1))
    have hw (u : T) : (π t).app (i u) = i (g.app u) := by
      rw [ht]
      change k (u.val : V) = (g.app u).val.val
      rw [hkP u.val]
      exact congrArg Subtype.val (hkT u)
    have hgO := elementaryGroup_le_orthogonalGroup Q (π t).property
    have htz : t*z*t⁻¹ = z := conjugate_involutive_lifts hCent hC hz.2 hz.2 (by
      rw [hz.1]
      apply Subtype.ext
      change (π t).val*eichler Q P.e R.e*(π t).val⁻¹ = eichler Q P.e R.e
      rw [eichler_conj hgO]
      exact congrArg₂ (eichler Q) hp hr)
    refine ⟨t,(mul_inv_eq_iff_eq_mul.mp htz).symm,?_,?_⟩
    · intro u
      apply conjugate_involutive_lifts hCent hC (hA u).2 (hA (g.app u)).2
      rw [(hA u).1,(hA (g.app u)).1]
      apply Subtype.ext
      change (π t).val*eichler Q P.e (i u)*(π t).val⁻¹ = eichler Q P.e (i (g.app u))
      rw [eichler_conj hgO]
      exact congrArg₂ (eichler Q) hp (hw u)
    · intro u
      apply conjugate_involutive_lifts hCent hC (hB u).2 (hB (g.app u)).2
      rw [(hB u).1,(hB (g.app u)).1]
      apply Subtype.ext
      change (π t).val*eichler Q R.e (i u)*(π t).val⁻¹ = eichler Q R.e (i (g.app u))
      rw [eichler_conj hgO]
      exact congrArg₂ (eichler Q) hr (hw u)
  have hsZ : Commute z s := (Commute.all (Multiplicative.ofAdd eR) (Multiplicative.ofAdd fR)).map U
  have hsA (u : T) : Commute s (A (Multiplicative.ofAdd u)) :=
    (Commute.all (Multiplicative.ofAdd fR) (Multiplicative.ofAdd u.val)).map U
  have hsB (u : T) : s*B (Multiplicative.ofAdd u)*s⁻¹ =
      A (Multiplicative.ofAdd u)*B (Multiplicative.ofAdd u)*zc (Q₀ u) := by
    let a := A (Multiplicative.ofAdd u)
    let b := B (Multiplicative.ofAdd u)
    let c := zc (Q₀ u)
    have hab : Commute a b := by
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have he := hAB u u
      rw [polar_self_eq_two_mul,CharTwo.two_eq_zero,zero_mul,
        show zc 0 = 1 from if_pos rfl] at he
      exact he
    have habc : Commute (a*b) c := (hZcA _ _).symm.mul_left (hZcB _ _).symm
    have hpc : (a*b*c)^2 = 1 := by
      rw [habc.mul_pow,hab.mul_pow,(hA u).2,(hB u).2,(hcz _).2,mul_one,mul_one]
    apply conjugate_involutive_lifts hCent hC (hB u).2 hpc
    have hsE : (π s).app R.e = P.e+R.e := by
      rw [hs.1,Eom_app P.Q_e hPR.ef]
      simp only [polar_comm Q R.e P.e,hPR.ee,R.polar_ef,R.Q_f,zero_smul,add_zero,
        zero_mul,one_smul,sub_eq_add_neg]
      rw [show -P.e = P.e from (eq_neg_of_add_eq_zero_left
        (by rw [← two_smul K P.e,CharTwo.two_eq_zero,zero_smul])).symm]
      exact add_comm _ _
    have hsW : (π s).app (i u) = i u := by
      rw [hs.1]
      exact eichler_apply_of_polar_eq_zero
        ((polar_comm Q (i u) P.e).trans (hiP u).1)
        ((polar_comm Q (i u) R.f).trans (hiR u).2)
    change π s*π b*(π s)⁻¹ = π (a*b*c)
    rw [map_mul,map_mul,(hA u).1,(hB u).1,(hcz (Q₀ u)).1,
      adjacent_eichler_diagonal hPR (hiP u).1 (hiR u).1]
    have hcc : (Eom Q P.e (Q₀ u • R.e))^2 = 1 := by
      rw [← (hcz (Q₀ u)).1,← map_pow,(hcz (Q₀ u)).2,map_one]
    conv_rhs =>
      rw [show Q (i u) = Q₀ u from rfl,mul_assoc,← pow_two,hcc,mul_one]
    apply Subtype.ext
    change (π s).val*eichler Q R.e (i u)*(π s).val⁻¹ = eichler Q (P.e+R.e) (i u)
    rw [eichler_conj (elementaryGroup_le_orthogonalGroup Q (π s).property)]
    exact congrArg₂ (eichler Q) hsE hsW
  have hDecomp (v : R.perp) : ∃ t : T, v =
      (polar Q (v : V) P.e • fP + polar Q (v : V) P.f • eP)+j t := by
    let w : P.perp := ⟨P.proj (v : V),P.proj_mem_perp _⟩
    obtain ⟨hv₁,hv₂⟩ := HypPair.mem_perp.mp v.property
    have hT : w ∈ T := by
      apply HypPair.mem_perp.mpr
      change polar Q R.e (P.proj (v : V)) = 0 ∧ polar Q R.f (P.proj (v : V)) = 0
      constructor
      · rw [HypPair.proj,polar_sub_right,polar_sub_right,polar_smul_right_eq,polar_smul_right_eq,
          polar_comm Q R.e P.e,polar_comm Q R.e P.f,hPR.ee,hPR.fe,hv₁]
        ring
      · rw [HypPair.proj,polar_sub_right,polar_sub_right,polar_smul_right_eq,polar_smul_right_eq,
          polar_comm Q R.f P.e,polar_comm Q R.f P.f,hPR.ef,hPR.ff,hv₂]
        ring
    refine ⟨⟨w,hT⟩,Subtype.ext ?_⟩
    change (v : V) =
      (polar Q (v : V) P.e • P.f + polar Q (v : V) P.f • P.e)+P.proj (v : V)
    rw [add_comm (polar Q (v : V) P.e • P.f)]
    exact P.eq_add_proj _
  have hCalc {v : M} (hvZ : σ z v = v)
      (hvB : ∀ t : T, σ (B (Multiplicative.ofAdd t)) v = v) (a : R.perp) :
      σ (W (Multiplicative.ofAdd a)) v =
        if polar Q (a : V) P.e = 0 then v else σ s' v := by
    obtain ⟨t,ht⟩ := hDecomp a
    let α := polar Q (a : V) P.f
    let β := polar Q (a : V) P.e
    have hα : W (Multiplicative.ofAdd (α • eP)) = if α = 0 then 1 else z := by
      rcases eq_zero_or_one hK α with h0 | h1
      · rw [h0,zero_smul,show Multiplicative.ofAdd (0:R.perp) = 1 from rfl,map_one,if_pos rfl]
      · rw [h1,one_smul,if_neg one_ne_zero,← hz']
    have hβ : W (Multiplicative.ofAdd (β • fP)) = if β = 0 then 1 else s' := by
      rcases eq_zero_or_one hK β with h0 | h1
      · rw [h0,zero_smul,show Multiplicative.ofAdd (0:R.perp) = 1 from rfl,map_one,if_pos rfl]
      · rw [h1,one_smul,if_neg one_ne_zero]
    have heval : σ (W (Multiplicative.ofAdd a)) v =
        σ (W (Multiplicative.ofAdd (β • fP))) (σ (W (Multiplicative.ofAdd (α • eP)))
          (σ (B (Multiplicative.ofAdd t)) v)) := by
      conv_lhs => rw [ht]
      exact congrArg (fun f : Module.End ℂ M => f v)
        (by
          change (σ.comp W) (Multiplicative.ofAdd (β • fP + α • eP + j t)) =
            ((σ.comp W) (Multiplicative.ofAdd (β • fP)) *
              (σ.comp W) (Multiplicative.ofAdd (α • eP))) * (σ.comp W) (Multiplicative.ofAdd (j t))
          rw [show Multiplicative.ofAdd (β • fP + α • eP + j t) =
            Multiplicative.ofAdd (β • fP)*Multiplicative.ofAdd (α • eP)*Multiplicative.ofAdd (j t) from rfl,
            map_mul,map_mul])
    rw [heval,hvB,hα,hβ]
    have hEval : σ (if α = 0 then 1 else z) v = v := by
      split
      · rw [map_one,Module.End.one_apply]
      · exact hvZ
    rw [hEval]
    change σ (if β = 0 then (1:E) else s') v = if β = 0 then v else σ s' v
    split
    · rw [map_one,Module.End.one_apply]
    · rfl
  have hRare : finrank ℂ
      ↥(positiveRootSpace σ z ⊓ polarWeightSpace (σ.comp B) Q₀ 0 : Submodule ℂ M) ≤ 1 := by
    have he0 : eP ≠ 0 := fun h => P.e_ne_zero (congrArg Subtype.val h)
    refine (Submodule.finrank_mono (t := polarWeightSpace (σ.comp W) (Q.restrict R.perp) eP)
      ?_).trans (hMult eP he0)
    rintro v ⟨hvZ,hvB⟩
    have hvZ' := mem_positiveRootSpace.mp hvZ
    have hvB' (u : T) : σ (B (Multiplicative.ofAdd u)) v = v := by
      have he := mem_polarWeightSpace.mp hvB u
      rwa [polarCharacter_zero_left,one_smul] at he
    let w := σ s' v + v
    have hInv (a : R.perp) (ha : σ (W (Multiplicative.ofAdd a)) v = v) :
        σ (W (Multiplicative.ofAdd a)) w = w := by
      have hc := (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd fP)).map (σ.comp W)
      dsimp [w]
      rw [map_add,ha,← Module.End.mul_apply,show
        σ (W (Multiplicative.ofAdd a))*σ s' = σ s'*σ (W (Multiplicative.ofAdd a)) from hc.eq,
        Module.End.mul_apply,ha]
    have hwZ : σ z w = w := by
      rw [hz']
      apply hInv
      rw [← hz']
      exact hvZ'
    have hwB (u : T) : σ (B (Multiplicative.ofAdd u)) w = w := hInv (j u) (hvB' u)
    have hwS : σ s' w = w := by
      dsimp [w]
      rw [map_add,← Module.End.mul_apply,← map_mul,← pow_two,(hW fP).2,map_one,
        Module.End.one_apply,add_comm]
    have hw0 : w = 0 := hFix w (fun a => by rw [hCalc hwZ hwB a,hwS,ite_self])
    have hvNeg : σ s' v = -v := eq_neg_of_add_eq_zero_left hw0
    apply mem_polarWeightSpace.mpr
    intro a
    have he : polar (Q.restrict R.perp) eP a = polar Q (a : V) P.e := polar_comm Q _ _
    change σ (W (Multiplicative.ofAdd a)) v =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar (Q.restrict R.perp) eP a) • v
    rw [hCalc hvZ' hvB' a,he]
    rcases eq_zero_or_one hK (polar Q (a : V) P.e) with ha | ha
    · rw [ha,if_pos rfl,AddChar.map_zero_eq_one,one_smul]
    · rw [ha,if_neg one_ne_zero,binary_primitiveCharacter_one hK,neg_one_smul,hvNeg]
  let L₀ : HypPair S := ⟨L.e.val,L.f.val,L.Q_e,L.Q_f,L.polar_ef⟩
  have hR₀L₀ : R₀.Orth L₀ :=
    ⟨(HypPair.mem_perp.mp L.e.property).1,(HypPair.mem_perp.mp L.f.property).1,
      (HypPair.mem_perp.mp L.e.property).2,(HypPair.mem_perp.mp L.f.property).2⟩
  obtain ⟨r,hr⟩ := exists_evenOrthogonalPointLift_weight_level hQ P hR₀L₀ π hπ hCent hC σ hσ
  let x : T := L.e+r • L.f
  have hx : x ≠ 0 := by
    intro he
    have hc := congrArg (polar Q₀ L.f) he
    rw [show x = L.e+r • L.f from rfl,polar_add_right,polar_smul_right_eq,L.polar_fe,
      L.polar_ff,mul_zero,add_zero,polar_zero_right] at hc
    exact one_ne_zero hc
  have hxQ : Q₀ x = r := by
    dsimp [x]
    rw [QuadraticMap.map_add Q₀,QuadraticMap.map_smul,L.Q_e,L.Q_f,polar_smul_right_eq,
      L.polar_ef,smul_zero,mul_one,zero_add,zero_add]
  obtain ⟨v,hv,hvA⟩ := hr x.val (fun h => hx (Subtype.ext h)) hxQ
  have hvZ : v ∈ positiveRootSpace σ z := by
    apply mem_positiveRootSpace.mpr
    have he : polar S x.val eR = 0 :=
      (polar_comm S _ _).trans (HypPair.mem_perp.mp x.property).1
    have hvAe : σ z v = polarCharacter S x.val eR • v := hvA eR
    rwa [polarCharacter_eq_one_of_polar_eq_zero he,one_smul] at hvAe
  have hvA' : v ∈ polarWeightSpace (σ.comp A) Q₀ x :=
    mem_polarWeightSpace.mpr (fun u => hvA u.val)
  exact no_binary_adjacent_polar_weights hK hQ₀ hn hLL' σ A B z s
    (fun u => (hB u).2) hBZ hABact hTail hsZ hsA hsB hRare hDim hx hv hvZ hvA'

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
