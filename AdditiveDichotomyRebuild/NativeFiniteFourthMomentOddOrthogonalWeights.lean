import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalWeights
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations
import CFSG.FeitThompson.Representations.AbelianGroupIrreducibleCharacters
import CFSG.FeitThompson.Representations.TensorAndDualCharacters

/-! Literal point radical weights over any defining characteristic.
The lifted parameter is determined by exponent (p) and the actual
coprime central kernel. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalWeights

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeCoprimeCentralRootLift NativeFiniteFourthMomentEvenOrthogonalWeights

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- A nonidentity operator in an abelian action has a nontrivial weight
on a simultaneous eigenvector. -/
theorem exists_detecting_abelian_weight {C V : Type*} [CommGroup C] [Finite C]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ C V) {c : C} (hc : τ c ≠ 1) :
    ∃ (χ : C →* ℂˣ) (v : V), v ≠ 0 ∧ χ c ≠ 1 ∧
      ∀ b : C, τ b v=(χ b:ℂ) • v := by
  classical
  obtain ⟨n,S,hS,hI⟩ := CFSG.FeitThompson.exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α:=C)).ne') τ
  have hdim (i : Fin n) : finrank ℂ (S i).toSubmodule=1 := by
    let : (S i).toRepresentation.IsIrreducible := hI i
    exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (S i).toRepresentation
  choose χ hχ using fun i => CFSG.FeitThompson.Representation.exists_monoidHom_units_of_finrank_eq_one
    (S i).toRepresentation (hdim i)
  have hi : ∃ i, χ i c ≠ 1 := by
    by_contra! h
    apply hc
    let T := DirectSum.coeLinearMap fun i => (S i).toSubmodule
    have he : (τ c).comp T=T := by
      apply DirectSum.linearMap_ext ℂ
      intro i
      ext x
      change (τ c) ((DirectSum.coeLinearMap fun j => (S j).toSubmodule)
        (DirectSum.lof ℂ (Fin n) (fun j => (S j).toSubmodule) i x)) =
        (DirectSum.coeLinearMap fun j => (S j).toSubmodule)
          (DirectSum.lof ℂ (Fin n) (fun j => (S j).toSubmodule) i x)
      rw [DirectSum.lof_eq_of,DirectSum.coeLinearMap_of]
      have hx := congrArg Subtype.val (hχ i c x)
      change τ c x.val = (χ i c : ℂ) • x.val at hx
      simpa only [h i,Units.val_one,one_smul] using hx
    ext x
    obtain ⟨w,rfl⟩ := hS.surjective x
    exact congrArg (fun L => L w) he
  obtain ⟨i,hi⟩ := hi
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdim]; decide :
    0<finrank ℂ (S i).toSubmodule)
  exact ⟨χ i,v.val,fun h => hv (Subtype.ext h),hi,fun b => congrArg Subtype.val (hχ i b v)⟩

private theorem nontrivial_point_weight {E M W : Type} [Group E] [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup W] [Finite W]
    (U : Multiplicative W →* E) (σ : E →* Module.End ℂ M)
    (x : W) (hx : σ (U (Multiplicative.ofAdd x)) ≠ 1) :
    ∃ χ : AddChar W ℂ, χ ≠ 1 ∧ ∃ v : M, v ≠ 0 ∧
      ∀ z : W, σ (U (Multiplicative.ofAdd z)) v=χ z • v := by
  obtain ⟨χ,v,hv,hχ,hEig⟩ := exists_detecting_abelian_weight (σ.comp U) hx
  let η : AddChar W ℂ :=
    { toFun := fun y => (χ (Multiplicative.ofAdd y):ℂ)
      map_zero_eq_one' := congrArg Units.val χ.map_one
      map_add_eq_mul' := fun a b => congrArg Units.val (χ.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) }
  refine ⟨η,fun h => hχ (Units.ext ?_),v,hv,fun y => hEig (Multiplicative.ofAdd y)⟩
  exact DFunLike.congr_fun h x

variable {p : ℕ} {K V : Type} [Field K] [Finite K] [CharP K p]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {E M : Type} [Group E] [AddCommGroup M] [Module ℂ M]

private theorem point_parameter_pow {Q : QuadraticForm K V} (P : HypPair Q)
    (z : Multiplicative P.perp) : z^p=1 := by
  apply Multiplicative.toAdd.injective
  change p • z.toAdd=0
  rw [←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero,zero_smul]

/-- The literal lift of an Eichler point radical to the perfect layer. -/
def orthogonalPointLift {Q : QuadraticForm K V} (P : HypPair Q)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker)) : Multiplicative P.perp →* E :=
  liftRootHom hπ hC hp hpC (pointRoot P) (point_parameter_pow P)

theorem orthogonalPointLift_spec {Q : QuadraticForm K V} (P : HypPair Q)
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker)) (z : P.perp) :
    π (orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd z))=pointRoot P (Multiplicative.ofAdd z) ∧
      orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd z)^p=1 :=
  liftRootHom_spec hπ hC hp hpC (pointRoot P) (point_parameter_pow P) _

/-- Multiplication by a vector identifies a line in the point-radical
parameter space. -/
def scalarParameterLine {W : Type} [AddCommGroup W] [Module K W] (v : W) :
    Multiplicative K →* Multiplicative W where
  toFun z := Multiplicative.ofAdd (z.toAdd • v)
  map_one' := congrArg Multiplicative.ofAdd (zero_smul K v)
  map_mul' a b := congrArg Multiplicative.ofAdd (add_smul a.toAdd b.toAdd v)

/-- A full quadratic level on the tail parameter space occurs as
weights of the actual lifted point radical. -/
theorem exists_orthogonalPointLift_weight_level_of_detected_root
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))
    [FiniteDimensional ℂ M] (σ : E →* Module.End ℂ M)
    (hFirst : σ (orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd L.e)) ≠ 1) :
    ∃ r : K, ∀ y : P.perp, y ≠ 0 → Q.restrict P.perp y = r → ∃ v : M, v ≠ 0 ∧
      ∀ z : P.perp, σ (orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd z)) v =
        polarCharacter (Q.restrict P.perp) y z • v := by
  classical
  let W := P.perp
  let R := Q.restrict W
  let U := orthogonalPointLift P π hπ hC hp hpC
  letI : Finite W := Module.finite_of_finite K
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hU (z : W) : π (U (Multiplicative.ofAdd z)) = pointRoot P (Multiplicative.ofAdd z) ∧
      U (Multiplicative.ofAdd z)^p = 1 := orthogonalPointLift_spec P π hπ hC hp hpC z
  obtain ⟨χ,hχ,v,hv,hEig⟩ := nontrivial_point_weight U σ L.e hFirst
  obtain ⟨x,hx,hxχ⟩ := exists_polarCharacter hR χ hχ
  refine ⟨R x,fun y hy hRy => ?_⟩
  obtain ⟨g,hg,hgx⟩ := exists_mem_elementaryGroup_apply_eq hR hLL' hx hy hRy.symm
  obtain ⟨k,hk,hkW,hkFix⟩ := exists_extend_of_mem_elementaryGroup_restrict hg
  obtain ⟨t,ht⟩ := hπ ⟨k,hk⟩
  have hkP : k P.e = P.e := hkFix P.e fun z hz => (HypPair.mem_perp.mp hz).1
  have hConj (z : W) : t * U (Multiplicative.ofAdd z) * t⁻¹ =
      U (Multiplicative.ofAdd (g z)) := by
    apply unique_pow_lift hC hpC
    · rw [map_mul,map_mul,map_inv,ht,(hU z).1,(hU (g z)).1]
      apply Subtype.ext
      change k * eichler Q P.e z * k⁻¹ = eichler Q P.e (g z : W)
      rw [eichler_conj (elementaryGroup_le_orthogonalGroup Q hk),hkP,hkW]
    · calc
        (t*U (Multiplicative.ofAdd z)*t⁻¹)^p =
          t*(U (Multiplicative.ofAdd z))^p*t⁻¹ := conj_pow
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

/-- Faithfulness detects the nonzero root used to obtain the full point
weight level. -/
theorem exists_orthogonalPointLift_weight_level
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))
    [FiniteDimensional ℂ M] (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    ∃ r : K, ∀ y : P.perp, y ≠ 0 → Q.restrict P.perp y = r → ∃ v : M, v ≠ 0 ∧
      ∀ z : P.perp, σ (orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd z)) v =
        polarCharacter (Q.restrict P.perp) y z • v := by
  apply exists_orthogonalPointLift_weight_level_of_detected_root hQ P hLL' π hπ hC hp hpC σ
  intro h
  have ht : orthogonalPointLift P π hπ hC hp hpC (Multiplicative.ofAdd L.e) = 1 :=
    hσ (h.trans σ.map_one.symm)
  have hc := (orthogonalPointLift_spec P π hπ hC hp hpC L.e).1
  rw [ht,π.map_one,← (pointRoot P).map_one] at hc
  exact L.e_ne_zero (congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) hc).symm)

/-- A line lying in the second singular direction has nonzero fixed
space and nontrivial action in every faithful complex lift. -/
theorem orthogonalRootLine_has_fixed_and_moved
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q)
    {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))
    [FiniteDimensional ℂ M] (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    let β := (orthogonalPointLift P π hπ hC hp hpC).comp (scalarParameterLine L.e)
    (∃ v : M, v ≠ 0 ∧ ∀ z, σ (β z) v = v) ∧
      (∃ (z : Multiplicative K) (w : M), σ (β z) w ≠ w) := by
  let R := Q.restrict P.perp
  let U := orthogonalPointLift P π hπ hC hp hpC
  obtain ⟨r,hr⟩ := exists_orthogonalPointLift_weight_level hQ P hLL' π hπ hC hp hpC σ hσ
  let x := L'.e + r • L'.f
  let y := L.f + r • L.e
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg (polar R L'.f) h
    simp only [R,x,polar_add_right,polar_smul_right_eq,L'.polar_fe,L'.polar_ff,
      mul_zero,add_zero,polar_zero_right] at he
    exact one_ne_zero he
  have hy : y ≠ 0 := by
    intro h
    have he := congrArg (polar R L.e) h
    simp only [R,y,polar_add_right,polar_smul_right_eq,L.polar_ef,L.polar_ee,
      mul_zero,add_zero,polar_zero_right] at he
    exact one_ne_zero he
  have hxr : R x = r := by
    simp only [R,x,QuadraticMap.map_add,QuadraticMap.map_smul,L'.Q_e,L'.Q_f,
      smul_zero,polar_smul_right_eq,L'.polar_ef,mul_one,zero_add]
  have hyr : R y = r := by
    simp only [R,y,QuadraticMap.map_add,QuadraticMap.map_smul,L.Q_e,L.Q_f,
      smul_zero,polar_smul_right_eq,L.polar_fe,mul_one,zero_add]
  obtain ⟨v,hv,hvW⟩ := hr x hx hxr
  obtain ⟨w,hw,hwW⟩ := hr y hy hyr
  refine ⟨⟨v,hv,fun z => ?_⟩,?_⟩
  · change σ (U (Multiplicative.ofAdd (z.toAdd • L.e))) v = v
    rw [hvW]
    change (AddChar.FiniteField.primitiveChar_to_Complex K (polar R x (z.toAdd • L.e))) • v = v
    have hPol : polar R x L.e = 0 := by
      rw [polar_comm]
      simp only [R,x,polar_add_right,polar_smul_right_eq,hLL'.ee,hLL'.ef,mul_zero,add_zero]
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
      simp only [R,y,polar_add_left,polar_smul_left_eq,L.polar_fe,L.polar_ee,mul_zero,add_zero]
    rw [polar_smul_right_eq,hPol,mul_one] at he
    exact smul_left_injective ℂ hw (he.trans (one_smul ℂ w).symm)

/-- A complete patch of one quadratic level supplies independent
weight vectors in every faithful actual representation of the lift. -/
theorem degree_ge_orthogonal_level_patch
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (P : HypPair Q) {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))
    [FiniteDimensional ℂ M] (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    (Nat.card K-1) * Nat.card K^(finrank K V-4) ≤ finrank ℂ M := by
  classical
  let R := Q.restrict P.perp
  let U := orthogonalPointLift P π hπ hC hp hpC
  obtain ⟨r,hr⟩ := exists_orthogonalPointLift_weight_level hQ P hLL' π hπ hC hp hpC σ hσ
  let I := Kˣ × L.perp
  letI : Finite L.perp := Module.finite_of_finite K
  let l : I → P.perp := levelPatch R L r
  have hnonzero (i : I) : l i ≠ 0 := by
    intro h
    have he := polar_levelPatch R L r i
    change polar R L.f (l i) = (i.1:K) at he
    rw [h,polar_zero_right] at he
    exact i.1.ne_zero he.symm
  have hEig (i : I) : ∃ v : M, v ≠ 0 ∧
      ∀ z : P.perp, σ (U (Multiplicative.ofAdd z)) v = polarCharacter R (l i) z • v :=
    hr (l i) (hnonzero i) (levelPatch_value R L r i)
  choose v hv hvi using hEig
  let A (z : P.perp) := σ (U (Multiplicative.ofAdd z))
  have hComm (a b : P.perp) : Commute (A a) (A b) :=
    (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).map (σ.comp U)
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  have hi : Function.Injective (fun i : I => fun z : P.perp => polarCharacter R (l i) z) := by
    intro i j he
    exact levelPatch_injective R L r (polarCharacter_injective hR
      (DFunLike.ext _ _ fun z => congrFun he z))
  have hdeg := natCard_le_finrank (linearIndependent_of_eigen A hComm _ hi v hvi hv)
  have hdimP := P.finrank_perp_add_two_of_polar
  have hdimL := L.finrank_perp_add_two_of_polar
  have hdim : finrank K L.perp = finrank K V-4 := by omega
  have hcard : Nat.card L.perp = Nat.card K^finrank K L.perp := Module.natCard_eq_pow_finrank
  letI : Fintype K := Fintype.ofFinite K
  have hUnits : Nat.card Kˣ=Nat.card K-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,←Nat.card_eq_fintype_card]
  change Nat.card I ≤ finrank ℂ M at hdeg
  rwa [Nat.card_prod,hUnits,hcard,hdim] at hdeg

/-- Two charts in the actual weight orbit supply this strengthened
degree lower bound over a finite defining field. -/
theorem degree_ge_orthogonal_two_level_patches
    {Q : QuadraticForm K V} (hQ : (polarBilin Q).Nondegenerate)
    (P : HypPair Q) {L L' : HypPair (Q.restrict P.perp)} (hLL' : L.Orth L')
    (hDim : 6 ≤ finrank K V)
    [FiniteDimensional ℂ M]
    (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hp : p.Prime) (hpC : Nat.Coprime p (Nat.card π.ker))
    (σ : E →* Module.End ℂ M) (hσ : Function.Injective σ) :
    (Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K V-5) ≤ finrank ℂ M := by
  classical
  let W := P.perp
  let R := Q.restrict W
  let T := R.restrict L.perp
  let N := L'.restrict (HypPair.mem_perp.mpr ⟨hLL'.ee,hLL'.fe⟩)
    (HypPair.mem_perp.mpr ⟨hLL'.ef,hLL'.ff⟩)
  letI : Finite W := Module.finite_of_finite K
  letI : Finite L.perp := Module.finite_of_finite K
  letI : Finite N.perp := Module.finite_of_finite K
  have hR : (polarBilin R).Nondegenerate :=
    nondegenerate_polarBilin_restrict (P.polarNondegOn_perp hQ)
  let U := orthogonalPointLift P π hπ hC hp hpC
  obtain ⟨r,hr⟩ := exists_orthogonalPointLift_weight_level hQ P hLL' π hπ hC hp hpC σ hσ
  let I₁ := Kˣ × L.perp
  let I₂ := K × (Kˣ × N.perp)
  let p₁ : I₁ → W := levelPatch R L r
  let p₂ : I₂ → W := fun z => z.1 • L.f + (levelPatch T N r z.2 : L.perp)
  have h₂e (z : I₂) : polar R L.e (p₂ z) = z.1 := by
    change polar R L.e (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ef,mul_one,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).1,add_zero]
  have h₂f (z : I₂) : polar R L.f (p₂ z) = 0 := by
    change polar R L.f (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [polar_add_right,polar_smul_right_eq,L.polar_ff,mul_zero,
      (HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,add_zero]
  have h₁₀ (z : I₁) : p₁ z ≠ 0 := by
    intro h
    have hp := polar_levelPatch R L r z
    change polar R L.f (p₁ z) = (z.1 : K) at hp
    rw [h,polar_zero_right] at hp
    exact z.1.ne_zero hp.symm
  have h₂₀ (z : I₂) : p₂ z ≠ 0 := by
    intro h
    have hs := h₂e z
    rw [h,polar_zero_right] at hs
    have ht : levelPatch T N r z.2 = 0 := by
      apply Subtype.ext
      change z.1 • L.f + ((levelPatch T N r z.2 : L.perp) : W) = 0 at h
      rwa [← hs,zero_smul,zero_add] at h
    have hp := polar_levelPatch T N r z.2
    rw [ht,polar_zero_right] at hp
    exact z.2.1.ne_zero hp.symm
  have h₂r (z : I₂) : R (p₂ z) = r := by
    change R (z.1 • L.f + (levelPatch T N r z.2 : L.perp)) = _
    rw [QuadraticMap.map_add R,QuadraticMap.map_smul,L.Q_f,smul_zero,zero_add,
      polar_smul_left_eq,(HypPair.mem_perp.mp (levelPatch T N r z.2).property).2,mul_zero,add_zero]
    exact levelPatch_value T N r z.2
  have h₂inj : Function.Injective p₂ := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have hbc := (h₂e ⟨b,x⟩).symm.trans ((congrArg (polar R L.e) h).trans (h₂e ⟨c,y⟩))
    change b = c at hbc
    subst c
    change b • L.f + ((levelPatch T N r x : L.perp) : W) =
      b • L.f + ((levelPatch T N r y : L.perp) : W) at h
    exact Prod.ext rfl (levelPatch_injective T N r (Subtype.ext (add_left_cancel h)))
  let I := I₁ ⊕ I₂
  let p : I → W := Sum.elim p₁ p₂
  have hp : Function.Injective p := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (levelPatch_injective R L r h)
    · exfalso
      exact x.1.ne_zero ((polar_levelPatch R L r x).symm.trans ((congrArg (polar R L.f) h).trans (h₂f y)))
    · exfalso
      exact y.1.ne_zero ((polar_levelPatch R L r y).symm.trans ((congrArg (polar R L.f) h.symm).trans (h₂f x)))
    · exact congrArg Sum.inr (h₂inj h)
  have hWeights (i : I) : ∃ v : M, v ≠ 0 ∧ ∀ z : W,
      σ (U (Multiplicative.ofAdd z)) v = polarCharacter R (p i) z • v := by
    cases i with
    | inl x => exact hr _ (h₁₀ x) (levelPatch_value R L r x)
    | inr x => exact hr _ (h₂₀ x) (h₂r x)
  choose w hw hEig using hWeights
  let B : W → Module.End ℂ M := fun z => σ (U (Multiplicative.ofAdd z))
  have hB (a b : W) : Commute (B a) (B b) :=
    (Commute.all (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)).map (σ.comp U)
  have hc : Function.Injective (fun i : I => fun z : W => polarCharacter R (p i) z) := by
    intro i j h
    exact hp (polarCharacter_injective hR (DFunLike.ext _ _ fun z => congrFun h z))
  have hdeg := natCard_le_finrank (linearIndependent_of_eigen B hB _ hc w hEig hw)
  letI : Fintype K := Fintype.ofFinite K
  have hUnits : Nat.card Kˣ = Nat.card K-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,← Nat.card_eq_fintype_card]
  have hP := P.finrank_perp_add_two_of_polar
  have hL := L.finrank_perp_add_two_of_polar
  have hN := N.finrank_perp_add_two_of_polar
  have hd₁ : finrank K L.perp = finrank K V-4 := by omega
  have hd₂ : finrank K N.perp = finrank K V-6 := by omega
  have hc₁ : Nat.card L.perp = Nat.card K ^ finrank K L.perp := Module.natCard_eq_pow_finrank
  have hc₂ : Nat.card N.perp = Nat.card K ^ finrank K N.perp :=
    Module.natCard_eq_pow_finrank (K := K) (V := ↥N.perp)
  have hI : Nat.card I = (Nat.card K-1)*(Nat.card K+1)*Nat.card K^(finrank K V-5) := by
    change Nat.card (I₁ ⊕ I₂) = _
    rw [Nat.card_sum]
    change Nat.card (Kˣ × L.perp)+Nat.card (K × (Kˣ × N.perp)) = _
    simp only [Nat.card_prod,hUnits,hc₁,hc₂,hd₁,hd₂]
    rw [show finrank K V-4 = (finrank K V-6)+2 by omega,
      show finrank K V-5 = (finrank K V-6)+1 by omega,pow_add,pow_add]
    ring
  exact hI ▸ hdeg

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalWeights
