import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryPoint

/-! Two adjacent singular point radicals commute on the fixed space of
their common long root. Their third point direction is the diagonal there. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap NativeCoprimeCentralRootLift
open NativeFiniteFourthMomentEvenOrthogonalWeights
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V : Type} [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  {P R : HypPair Q}

/-- Two Eichler point radicals on adjacent directions have just the
singular-plane root as their commutator defect. -/
theorem adjacent_eichler_commutator (h : P.Orth R) {u v : V}
    (hPu : polar Q P.e u = 0) (hRu : polar Q R.e u = 0)
    (hPv : polar Q P.e v = 0) (hRv : polar Q R.e v = 0) :
    ⁅Eom Q P.e u,Eom Q R.e v⁆ = Eom Q P.e (polar Q v u • R.e) := by
  apply Subtype.ext
  change eichler Q P.e u * eichler Q R.e v * (eichler Q P.e u)⁻¹ *
    (eichler Q R.e v)⁻¹ = eichler Q P.e (polar Q v u • R.e)
  have hRP : polar Q R.e P.e = 0 := by rw [polar_comm,h.ee]
  have hS : polar Q R.e ((-polar Q v u) • P.e) = 0 := by
    rw [polar_smul_right_eq,hRP,mul_zero]
  have hFix : eichler Q P.e u R.e = R.e := by
    rw [eichler_apply P.Q_e hPu]
    simp [hRP,hRu]
  have hMap : eichler Q P.e u v = v - (polar Q v u) • P.e := by
    rw [eichler_apply P.Q_e hPu]
    simp only [polar_comm Q v P.e,hPv,mul_zero,add_zero,zero_smul]
  have hConj := eichler_conj (eichler_mem_orthogonalGroup Q P.e u) R.e v
  rw [hFix,hMap] at hConj
  have hAdd : v - (polar Q v u) • P.e = v + (-polar Q v u) • P.e := by
    rw [sub_eq_add_neg,neg_smul]
  have hComm : Commute (eichler Q R.e v) (eichler Q R.e ((-polar Q v u) • P.e)) := by
    change eichler Q R.e v * eichler Q R.e ((-polar Q v u) • P.e) =
      eichler Q R.e ((-polar Q v u) • P.e) * eichler Q R.e v
    rw [eichler_mul hRv hS,eichler_mul hS hRv,add_comm]
  rw [hConj,hAdd,← eichler_mul hRv hS,hComm.eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [CharTwo.neg_eq,← eichler_smul_left (polar Q v u) R.e P.e]
  exact eichler_comm_of_singular
    (by rw [QuadraticMap.map_smul,R.Q_e,smul_zero]) P.Q_e
    (by rw [polar_smul_left_eq,hRP,mul_zero])

/-- On the common tail, the two point operators with the same parameter
multiply to the diagonal point operator and a long-root element. -/
theorem adjacent_eichler_diagonal (h : P.Orth R) {w : V}
    (hPw : polar Q P.e w = 0) (hRw : polar Q R.e w = 0) :
    Eom Q P.e w * Eom Q R.e w =
      Eom Q (P.e+R.e) w * Eom Q P.e (Q w • R.e) := by
  apply Subtype.ext
  change eichler Q P.e w * eichler Q R.e w =
    eichler Q (P.e+R.e) w * eichler Q P.e (Q w • R.e)
  have hQsum : Q (P.e+R.e) = 0 := by
    rw [QuadraticMap.map_add Q,P.Q_e,R.Q_e,h.ee]
    simp
  have hS : polar Q (P.e+R.e) w = 0 := by rw [polar_add_left,hPw,hRw,add_zero]
  have hS' : polar Q P.e (Q w • R.e) = 0 := by rw [polar_smul_right_eq,h.ee,mul_zero]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.mul_apply]
  rw [eichler_apply P.Q_e hPw,eichler_apply R.Q_e hRw,
    eichler_apply hQsum hS,eichler_apply P.Q_e hS']
  simp only [polar_add_left,polar_sub_left,polar_smul_left,polar_add_right,polar_smul_right,
    smul_eq_mul,QuadraticMap.map_smul,R.Q_e,P.polar_ee,R.polar_ee,polar_comm Q w P.e,
    polar_comm Q w R.e,polar_comm Q R.e P.e,polar_self,CharTwo.two_nsmul,
    h.ee,hPw,hRw,mul_zero,zero_mul,add_zero]
  match_scalars <;> ring_nf
  all_goals simp [CharTwo.two_eq_zero]

/-- In a central cover of odd kernel, an involutive lift of the long-root
commutator controls the actual commutator of the two point operators. -/
theorem commutator_eq_of_involutive_lifts
    {E H : Type} [Group E] [Group H] {π : E →* H}
    (hCent : π.ker ≤ Subgroup.center E) (hC : Nat.Coprime 2 (Nat.card π.ker))
    {a b z : E} (hb : b^2 = 1) (hz : z^2 = 1)
    (h : ⁅π a,π b⁆ = π z) (hzb : Commute (π z) (π b)) :
    ⁅a,b⁆ = z := by
  have hh := commute_of_pow_lifts hCent hC hzb hz
  have hProj : π (a*b*a⁻¹) = π (z*b) := by
    rw [map_mul,map_mul,map_inv,map_mul,← h,commutatorElement_def]
    group
  have hPow : (a*b*a⁻¹)^2 = 1 := by
    calc
      _ = a*b^2*a⁻¹ := by
        simp only [pow_two]
        group
      _ = _ := by rw [hb,mul_one,mul_inv_cancel]
  have hPow' : (z*b)^2 = 1 := by rw [hh.mul_pow,hz,hb,mul_one]
  have heq := unique_pow_lift hCent hC hProj hPow hPow'
  rw [commutatorElement_def,heq,mul_assoc,mul_inv_cancel,mul_one]

/-- The two axes and the diagonal detect the two nonzero distinct polar
weights in the fixed space of the common long root. -/
theorem exists_distinct_adjacent_polar_weights
    [Finite K] {T M : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup M] [Module ℂ M]
    {R : QuadraticForm K T} (hR : (polarBilin R).Nondegenerate)
    (U : Multiplicative (T × T) →* Module.End ℂ M)
    {v₀ : M} (hv₀ : v₀ ≠ 0)
    (h₁ : ∀ v : M, (∀ t, U (Multiplicative.ofAdd (t,0)) v = v) → v = 0)
    (h₂ : ∀ v : M, (∀ t, U (Multiplicative.ofAdd (0,t)) v = v) → v = 0)
    (h₃ : ∀ v : M, (∀ t, U (Multiplicative.ofAdd (t,t)) v = v) → v = 0) :
    ∃ x y : T, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      ∃ v : M, v ≠ 0 ∧ ∀ p : T × T,
        U (Multiplicative.ofAdd p) v =
          (polarCharacter R x p.1 * polarCharacter R y p.2) • v := by
  classical
  letI : Finite T := Module.finite_of_finite K
  letI : Fintype (T × T) := Fintype.ofFinite _
  let L (p : T × T) := U (Multiplicative.ofAdd p)
  have hMul (p q : T × T) : L (p+q) = L p * L q := U.map_mul _ _
  have hZero : L 0 = 1 := U.map_one
  have hAdd₀ (t : T) : t+t = 0 := by rw [← two_smul K t,CharTwo.two_eq_zero,zero_smul]
  have hS (p : T × T) : L p * L p = 1 := by
    rw [← hMul,show p+p = 0 from Prod.ext (hAdd₀ p.1) (hAdd₀ p.2),hZero]
  have hComm (p q : T × T) : Commute (L p) (L q) :=
    (Commute.all (Multiplicative.ofAdd p) (Multiplicative.ofAdd q)).map U
  obtain ⟨v,_,hv,c,hc⟩ := exists_common_eigenvector L hComm hS ⊤
    (fun _ _ _ => Submodule.mem_top) (Submodule.mem_top : v₀ ∈ (⊤ : Submodule ℂ M)) hv₀ Finset.univ
  have hE (p : T × T) : L p v = c p • v := hc p (Finset.mem_univ _)
  have hc₁ : c 0 = 1 := smul_left_injective ℂ hv (by
    change c 0 • v = (1 : ℂ) • v
    rw [← hE 0,hZero,Module.End.one_apply,one_smul])
  have hcMul (p q : T × T) : c (p+q) = c p * c q := smul_left_injective ℂ hv (by
    change c (p+q) • v = (c p * c q) • v
    rw [← hE (p+q),hMul,Module.End.mul_apply,hE q,map_smul,hE p,smul_smul,mul_comm])
  let χ₁ : AddChar T ℂ := ⟨fun t => c (t,0),hc₁,fun s t => by
    simpa only [Prod.mk_add_mk,add_zero] using hcMul (s,0) (t,0)⟩
  let χ₂ : AddChar T ℂ := ⟨fun t => c (0,t),hc₁,fun s t => by
    simpa only [Prod.mk_add_mk,add_zero] using hcMul (0,s) (0,t)⟩
  have hn₁ : χ₁ ≠ 1 := by
    intro h
    apply hv (h₁ v fun t => ?_)
    have he := DFunLike.congr_fun h t
    change c (t,0) = 1 at he
    rw [hE,he,one_smul]
  have hn₂ : χ₂ ≠ 1 := by
    intro h
    apply hv (h₂ v fun t => ?_)
    have he := DFunLike.congr_fun h t
    change c (0,t) = 1 at he
    rw [hE,he,one_smul]
  obtain ⟨x,hx,hxχ⟩ := exists_polarCharacter hR χ₁ hn₁
  obtain ⟨y,hy,hyχ⟩ := exists_polarCharacter hR χ₂ hn₂
  have hp (p : T × T) : L p v = (polarCharacter R x p.1 * polarCharacter R y p.2) • v := by
    rw [hE,hxχ,hyχ]
    change c p • v = (c (p.1,0) * c (0,p.2)) • v
    rw [← hcMul,show (p.1,0)+(0,p.2) = p from Prod.ext (add_zero _) (zero_add _)]
  refine ⟨x,y,hx,hy,?_,v,hv,hp⟩
  rintro rfl
  apply hv (h₃ v fun t => ?_)
  rw [hp]
  have hc₀ : polarCharacter R x t * polarCharacter R x t = 1 := by
    rw [← AddChar.map_add_eq_mul,hAdd₀,AddChar.map_zero_eq_one]
  rw [hc₀,one_smul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
