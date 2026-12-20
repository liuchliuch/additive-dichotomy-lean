import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

/-! Geometric long roots have both fixed and moved vectors in the
actual complex representation of the even orthogonal socle lift. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open NativeCoprimeCentralRootLift

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {E M : Type} [Group E] [AddCommGroup M] [Module ℂ M]

theorem point_parameter_add_self {Q : QuadraticForm K V} (P : HypPair Q) (z : P.perp) :
    z+z = 0 := by rw [← two_smul K z,CharTwo.two_eq_zero,zero_smul]

private theorem point_parameter_pow_two {Q : QuadraticForm K V} (P : HypPair Q)
    (z : Multiplicative P.perp) : z^2 = 1 := by
  rw [pow_two]
  exact congrArg Multiplicative.ofAdd (point_parameter_add_self P z.toAdd)

/-- Nilpotent exponent two in the quotient determines the lift on
the entire literal point radical. -/
def evenOrthogonalPointLift {Q : QuadraticForm K V} (P : HypPair Q)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hOdd : Nat.Coprime 2 (Nat.card π.ker)) : Multiplicative P.perp →* E :=
  liftRootHom hπ hC Nat.prime_two hOdd (pointRoot P)
    (point_parameter_pow_two P)

theorem evenOrthogonalPointLift_spec {Q : QuadraticForm K V} (P : HypPair Q)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hOdd : Nat.Coprime 2 (Nat.card π.ker)) (z : P.perp) :
    π (evenOrthogonalPointLift P π hπ hC hOdd (Multiplicative.ofAdd z)) =
      pointRoot P (Multiplicative.ofAdd z) ∧
    evenOrthogonalPointLift P π hπ hC hOdd (Multiplicative.ofAdd z)^2 = 1 :=
  liftRootHom_spec hπ hC Nat.prime_two hOdd (pointRoot P)
    (point_parameter_pow_two P) _

/-- Multiplication by a vector identifies a line in the point-radical
parameter space. -/
def scalarLine {W : Type} [AddCommGroup W] [Module K W] (v : W) :
    Multiplicative K →* Multiplicative W where
  toFun z := Multiplicative.ofAdd (z.toAdd • v)
  map_one' := congrArg Multiplicative.ofAdd (zero_smul K v)
  map_mul' a b := congrArg Multiplicative.ofAdd (add_smul a.toAdd b.toAdd v)

/-- A full quadratic level on the tail parameter space occurs as
weights of the actual lifted point radical. -/
theorem exists_evenOrthogonalPointLift_weight_level
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hOdd : Nat.Coprime 2 (Nat.card π.ker))
    (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    ∃ r : K, ∀ y : P.perp, y ≠ 0 → Q.restrict P.perp y = r → ∃ v : M, v ≠ 0 ∧
      ∀ z : P.perp, σ (evenOrthogonalPointLift P π hπ hC hOdd (Multiplicative.ofAdd z)) v =
        polarCharacter (Q.restrict P.perp) y z • v := by
  classical
  let W := P.perp
  let R := Q.restrict W
  let U := evenOrthogonalPointLift P π hπ hC hOdd
  letI : Finite W := Module.finite_of_finite K
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hU (z : W) : π (U (Multiplicative.ofAdd z)) = pointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^2 = 1 := evenOrthogonalPointLift_spec P π hπ hC hOdd z
  have hFirst : σ (U (Multiplicative.ofAdd L.e)) ≠ 1 := by
    intro h
    have ht : U (Multiplicative.ofAdd L.e) = 1 := hσ (h.trans σ.map_one.symm)
    have hc := (hU L.e).1
    rw [ht,π.map_one,← (pointRoot P).map_one] at hc
    exact L.e_ne_zero (congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) hc).symm)
  obtain ⟨χ,hχ,v,hv,hEig⟩ := nontrivial_weight (point_parameter_add_self P) U σ L.e hFirst
  obtain ⟨x,hx,hxχ⟩ := exists_polarCharacter hR χ hχ
  refine ⟨R x,fun y hy hRy => ?_⟩
  obtain ⟨g,hg,hgx⟩ := exists_mem_elementaryGroup_apply_eq hR hLL' hx hy hRy.symm
  obtain ⟨k,hk,hkW,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict hg
  obtain ⟨t,ht⟩ := hπ ⟨k,hk⟩
  have hkP : k P.e = P.e := hkFix P.e fun z hz => (HypPair.mem_perp.mp hz).1
  have hConj (z : W) : t * U (Multiplicative.ofAdd z) * t⁻¹ =
      U (Multiplicative.ofAdd (g z)) := by
    apply unique_pow_lift hC hOdd
    · rw [map_mul,map_mul,map_inv,ht,(hU z).1,(hU (g z)).1]
      apply Subtype.ext
      change k * eichler Q P.e z * k⁻¹ = eichler Q P.e (g z : W)
      rw [eichler_conj (elementaryGroup_le_orthogonalGroup Q hk),hkP,hkW]
    · calc
        (t*U (Multiplicative.ofAdd z)*t⁻¹)^2 =
          t*(U (Multiplicative.ofAdd z))^2*t⁻¹ := conj_pow
        _ = 1 := by rw [(hU z).2,mul_one,mul_inv_cancel]
    · exact (hU (g z)).2
  let w := σ t v
  have hw : w ≠ 0 := by
    intro h
    have he : σ t⁻¹ w = v := by
      change σ t⁻¹ (σ t v) = _
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    exact hv (by simpa only [h,map_zero] using he.symm)
  refine ⟨w,hw,fun z => ?_⟩
  let z' := g.symm z
  have hz' : g z' = z := g.apply_symm_apply z
  have h := hConj z'
  rw [hz'] at h
  have hs : U (Multiplicative.ofAdd z)*t = t*U (Multiplicative.ofAdd z') := by
    rw [← h]
    group
  have hpol : polar R x z' = polar R y z := by
    have he := polar_map_of_mem (elementaryGroup_le_orthogonalGroup R hg) x z'
    rw [hgx,hz'] at he
    exact he.symm
  change σ (U (Multiplicative.ofAdd z)) (σ t v) = _
  rw [← Module.End.mul_apply,← map_mul,hs,map_mul,Module.End.mul_apply,hEig,map_smul,← hxχ]
  change (AddChar.FiniteField.primitiveChar_to_Complex K (polar R x z')) • w =
    (AddChar.FiniteField.primitiveChar_to_Complex K (polar R y z)) • w
  rw [hpol]

/-- A line lying in the second singular direction has nonzero fixed
space and nontrivial action in every faithful complex lift. -/
theorem evenOrthogonalRootLine_has_fixed_and_moved
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hOdd : Nat.Coprime 2 (Nat.card π.ker))
    (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    let β := (evenOrthogonalPointLift P π hπ hC hOdd).comp (scalarLine (K := K) L.e)
    (∃ v : M, v ≠ 0 ∧ ∀ z, σ (β z) v = v) ∧
      (∃ z, ∃ w : M, σ (β z) w ≠ w) := by
  let R := Q.restrict P.perp
  let U := evenOrthogonalPointLift P π hπ hC hOdd
  obtain ⟨r,hr⟩ := exists_evenOrthogonalPointLift_weight_level hQ P hLL' π hπ hC hOdd σ hσ
  let x := L'.e + r • L'.f
  let y := L.f + r • L.e
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg (polar R L'.f) h
    simp only [x,R,polar_add_right,polar_smul_right_eq,L'.polar_fe,L'.polar_ff,
      mul_zero,add_zero,polar_zero_right] at he
    exact one_ne_zero he
  have hy : y ≠ 0 := by
    intro h
    have he := congrArg (polar R L.e) h
    simp only [y,R,polar_add_right,polar_smul_right_eq,L.polar_ef,L.polar_ee,
      mul_zero,add_zero,polar_zero_right] at he
    exact one_ne_zero he
  have hxr : R x = r := by
    simp only [x,R,QuadraticMap.map_add,QuadraticMap.map_smul,L'.Q_e,L'.Q_f,
      smul_zero,polar_smul_right_eq,L'.polar_ef,mul_one,zero_add]
  have hyr : R y = r := by
    simp only [y,R,QuadraticMap.map_add,QuadraticMap.map_smul,L.Q_e,L.Q_f,
      smul_zero,polar_smul_right_eq,L.polar_fe,mul_one,zero_add]
  obtain ⟨v,hv,hvW⟩ := hr x hx hxr
  obtain ⟨w,hw,hwW⟩ := hr y hy hyr
  refine ⟨⟨v,hv,fun z => ?_⟩,?_⟩
  · change σ (U (Multiplicative.ofAdd (z.toAdd • L.e))) v = v
    rw [hvW]
    change (AddChar.FiniteField.primitiveChar_to_Complex K (polar R x (z.toAdd • L.e))) • v = v
    have hPol : polar R x L.e = 0 := by
      rw [polar_comm]
      simp only [x,R,polar_add_right,polar_smul_right_eq,hLL'.ee,hLL'.ef,mul_zero,add_zero]
    rw [polar_smul_right_eq,hPol,mul_zero,AddChar.map_zero_eq_one,one_smul]
  · let χ := AddChar.FiniteField.primitiveChar_to_Complex K
    obtain ⟨c,hc⟩ : ∃ c : K, χ c ≠ 1 := by
      by_contra! h
      have he : χ.mulShift 1 = 1 := by ext u; change χ (1*u) = 1; simp only [one_mul,h]
      exact (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K) one_ne_zero he
    refine ⟨Multiplicative.ofAdd c,w,fun he => hc ?_⟩
    change σ (U (Multiplicative.ofAdd (c • L.e))) w = w at he
    rw [hwW] at he
    change χ (polar R y (c • L.e)) • w = w at he
    have hPol : polar R y L.e = 1 := by
      simp only [y,R,polar_add_left,polar_smul_left_eq,L.polar_fe,L.polar_ee,mul_zero,add_zero]
    rw [polar_smul_right_eq,hPol,mul_one] at he
    exact smul_left_injective ℂ hw (he.trans (one_smul ℂ w).symm)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights
