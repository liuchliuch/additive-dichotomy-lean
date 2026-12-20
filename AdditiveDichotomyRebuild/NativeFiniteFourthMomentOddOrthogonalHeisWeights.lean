import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeisShears
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalRankOneWeightCount
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalRankTwoWeightCount

/-! Count simultaneous tail weights in the fixed space of the actual
long-root center at defining field size three. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeFiniteFourthMomentEvenOrthogonalWeights NativeFiniteFourthMomentOddOrthogonalWeights
open NativeFiniteFourthMomentOddOrthogonalRankOneWeightCount
open NativeFiniteFourthMomentOrthogonalRankTwoWeightCount
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {K V E M : Type} [Field K] [Finite K] [CharP K 3]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group E] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
variable {Q : QuadraticForm K V}
variable (P L : HypPair Q) (hPL : P.Orth L)
variable (π : E →* Gom Q) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
variable (hpC : Nat.Coprime 3 (Nat.card π.ker)) (σ : Representation ℂ E M)

local notation "W" => tail P L
local notation "R" => Q.restrict (tail P L)
local notation "β" => longCenter π hπ hC Nat.prime_three hpC P L hPL
local notation "A" => tailPoint π hπ hC Nat.prime_three hpC P W inf_le_left
local notation "B" => tailPoint π hπ hC Nat.prime_three hpC L W inf_le_right
local notation "Z" => centerFixedSpace β σ

/-- Simultaneous characters of the two literal tail groups. -/
def HasTailWeight (u v : W) : Prop :=
  ∃ x : Z, x ≠ 0 ∧
    (∀ a : W, σ (A (Multiplicative.ofAdd a)) x.val=polarCharacter R u a • x.val) ∧
    ∀ b : W, σ (B (Multiplicative.ofAdd b)) x.val=polarCharacter R v b • x.val

private def operator : W ⊕ W → Module.End ℂ Z :=
  Sum.elim
    (fun a => centerFixedOperator β σ (A (Multiplicative.ofAdd a)) fun s =>
      (longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL s.toAdd a).1)
    (fun b => centerFixedOperator β σ (B (Multiplicative.ofAdd b)) fun s =>
      (longCenter_commutes_tailPoints π hπ hC Nat.prime_three hpC P L hPL s.toAdd b).2)

private theorem operator_commute (i j : W ⊕ W) :
    Commute (operator P L hPL π hπ hC hpC σ i) (operator P L hPL π hπ hC hpC σ j) := by
  let T := operator P L hPL π hπ hC hpC σ
  have hDiag (i j : W) : Commute (T (.inl i)) (T (.inr j)) := by
    change T (.inl i)*T (.inr j)=T (.inr j)*T (.inl i)
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let a := A (Multiplicative.ofAdd i)
    let b := B (Multiplicative.ofAdd j)
    let z := β (Multiplicative.ofAdd (polar Q i.val j.val))
    have hc : ⁅b⁻¹,a⁆=z := tailPoint_commutator π hπ hC Nat.prime_three hpC P L hPL i j
    have he : a*b=b*z*a := calc
      _ = b*⁅b⁻¹,a⁆*a := by simp only [commutatorElement_def]; group
      _ = _ := by rw [hc]
    have hZ : σ z (σ a x.val)=σ a x.val := ((T (.inl i) x).property _)
    change σ a (σ b x.val)=σ b (σ a x.val)
    rw [←Module.End.mul_apply,←map_mul,he,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,hZ]
  rcases i with i | i <;> rcases j with j | j
  · change T (.inl i)*T (.inl j)=T (.inl j)*T (.inl i)
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun ((Commute.all (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)).map
      (σ.comp A)).eq x.val
  · exact hDiag i j
  · exact (hDiag j i).symm
  · change T (.inr i)*T (.inr j)=T (.inr j)*T (.inr i)
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun ((Commute.all (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)).map
      (σ.comp B)).eq x.val

private theorem exists_some_abelian_weight {C X : Type} [CommGroup C] [Finite C]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (τ : Representation ℂ C X) (hX : ∃ x : X, x≠0) :
    ∃ (χ : C →* ℂˣ) (x : X), x ≠ 0 ∧ ∀ g, τ g x=(χ g:ℂ) • x := by
  by_cases h : ∃ g, τ g≠1
  · obtain ⟨c,hc⟩ := h
    obtain ⟨χ,x,hx,_,hχ⟩ := exists_detecting_abelian_weight τ hc
    exact ⟨χ,x,hx,hχ⟩
  · push_neg at h
    obtain ⟨x,hx⟩ := hX
    exact ⟨1,x,hx,fun g => by rw [h g]; simp⟩

private theorem exists_joint_of_first_weight
    (hR : (polarBilin R).Nondegenerate) (u : W)
    (x : Z) (hx : x ≠ 0)
    (hEig : ∀ a : W, σ (A (Multiplicative.ofAdd a)) x.val=polarCharacter R u a • x.val) :
    ∃ v : W, HasTailWeight P L hPL π hπ hC hpC σ u v := by
  let T := operator P L hPL π hπ hC hpC σ
  let Y : Submodule ℂ Z :=
    { carrier := {y | ∀ a : W, T (.inl a) y = polarCharacter R u a • y}
      zero_mem' := fun _ => by rw [map_zero,smul_zero]
      add_mem' := fun hy hz a => by rw [map_add,hy a,hz a,smul_add]
      smul_mem' := fun c y hy a => by rw [map_smul,hy a,smul_comm] }
  have hY (b : W) (y : Z) (hy : y ∈ Y) : T (.inr b) y ∈ Y := by
    intro a
    have h := DFunLike.congr_fun (operator_commute P L hPL π hπ hC hpC σ (.inl a) (.inr b)).eq y
    change T (.inl a) (T (.inr b) y)=T (.inr b) (T (.inl a) y) at h
    rw [h,hy a,map_smul]
  let τ : Representation ℂ (Multiplicative W) Y :=
    { toFun := fun b => ((T (.inr b.toAdd)).comp Y.subtype).codRestrict Y
        (fun y => hY b.toAdd y.val y.property)
      map_one' := by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        apply Subtype.ext
        change σ (B 1) y.val.val=y.val.val
        rw [map_one,map_one,Module.End.one_apply]
      map_mul' := fun a b => by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        apply Subtype.ext
        change σ (B (a*b)) y.val.val=σ (B a) (σ (B b) y.val.val)
        rw [map_mul,map_mul,Module.End.mul_apply] }
  have hxY : x ∈ Y := fun a => Subtype.ext (hEig a)
  letI : Finite W := Module.finite_of_finite K
  obtain ⟨χ,y,hy,hχ⟩ := exists_some_abelian_weight τ ⟨⟨x,hxY⟩,fun h => hx (congrArg Subtype.val h)⟩
  let η : AddChar W ℂ :=
    { toFun := fun b => (χ (Multiplicative.ofAdd b):ℂ)
      map_zero_eq_one' := congrArg Units.val χ.map_one
      map_add_eq_mul' := fun a b => congrArg Units.val (χ.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) }
  have hη : ∃ v, polarCharacter R v=η := by
    by_cases h : η=1
    · refine ⟨0,h.symm ▸ ?_⟩
      ext b
      change AddChar.FiniteField.primitiveChar_to_Complex K (polar R 0 b)=1
      rw [polar_zero_left,AddChar.map_zero_eq_one]
    · obtain ⟨v,_,hv⟩ := exists_polarCharacter hR η h
      exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := hη
  refine ⟨v,y.val,fun h => hy (Subtype.ext h),?_,?_⟩
  · intro a
    exact congrArg Subtype.val (y.property a)
  · intro b
    have h := congrArg (fun z : Y => z.val.val) (hχ (Multiplicative.ofAdd b))
    change σ (B (Multiplicative.ofAdd b)) y.val.val=η b • y.val.val at h
    simpa only [hv] using h

private def secondPairInFirstTail : HypPair (Q.restrict P.perp) :=
  L.restrict (HypPair.mem_perp.mpr ⟨hPL.ee,hPL.fe⟩)
    (HypPair.mem_perp.mpr ⟨hPL.ef,hPL.ff⟩)

private def extendTailPair (J : HypPair R) : HypPair (Q.restrict P.perp) where
  e := Submodule.inclusion inf_le_left J.e
  f := Submodule.inclusion inf_le_left J.f
  Q_e := J.Q_e
  Q_f := J.Q_f
  polar_ef := J.polar_ef

private theorem tailPair_orthogonal_second (J : HypPair R) :
    (secondPairInFirstTail P L hPL).Orth (extendTailPair P L J) :=
  let he := HypPair.mem_perp.mp (Submodule.mem_inf.mp J.e.property).2
  let hf := HypPair.mem_perp.mp (Submodule.mem_inf.mp J.f.property).2
  ⟨he.1,hf.1,he.2,hf.2⟩

private theorem exists_seed_tailWeight
    (hQ : (polarBilin Q).Nondegenerate) (hR : (polarBilin R).Nondegenerate) (J : HypPair R)
    (hDetect : ∀ x : E, x^3=1 → σ x=1 → x=1) :
    ∃ u v : W, u ≠ 0 ∧ HasTailWeight P L hPL π hπ hC hpC σ u v := by
  let L₁ := secondPairInFirstTail P L hPL
  let L₂ := extendTailPair P L J
  let O := orthogonalPointLift P π hπ hC Nat.prime_three hpC
  have hFirst : σ (O (Multiplicative.ofAdd L₁.e)) ≠ 1 := by
    intro hf
    have hp := orthogonalPointLift_spec P π hπ hC Nat.prime_three hpC L₁.e
    have ht := hDetect _ hp.2 hf
    have h := hp.1
    rw [ht,π.map_one,←(pointRoot P).map_one] at h
    exact L₁.e_ne_zero (congrArg Multiplicative.toAdd ((pointRoot_injective hQ P) h).symm)
  obtain ⟨r,hr⟩ := exists_orthogonalPointLift_weight_level_of_detected_root hQ P
    (tailPair_orthogonal_second P L hPL J) π hπ hC Nat.prime_three hpC σ hFirst
  let u := J.e+r • J.f
  have hu : u ≠ 0 := by
    intro h
    have hh := congrArg (polar R J.f) h
    simp only [u,polar_add_right,polar_smul_right_eq,J.polar_fe,J.polar_ff,mul_zero,add_zero,
      polar_zero_right] at hh
    exact one_ne_zero hh
  have huQ : R u=r := by
    simp only [u,QuadraticMap.map_add,QuadraticMap.map_smul,J.Q_e,J.Q_f,smul_zero,zero_add,
      polar_smul_right_eq,J.polar_ef,mul_one]
  let u₁ : P.perp := Submodule.inclusion inf_le_left u
  have hu₁ : u₁ ≠ 0 := by
    intro h
    apply hu
    apply Subtype.ext
    exact congrArg (fun z : P.perp => (z : V)) h
  obtain ⟨x,hx,hxEig⟩ := hr u₁ hu₁ huQ
  have hxZ : x ∈ Z := by
    intro z
    let y : P.perp := z.toAdd • L₁.e
    change σ (O (Multiplicative.ofAdd y)) x=x
    rw [hxEig]
    have hPol : polar (Q.restrict P.perp) u₁ y=0 := by
      change polar Q u.val (z.toAdd • L.e)=0
      rw [polar_smul_right_eq,polar_comm Q u.val L.e,
        (HypPair.mem_perp.mp (Submodule.mem_inf.mp u.property).2).1,mul_zero]
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar (Q.restrict P.perp) u₁ y) • x=x
    rw [hPol,AddChar.map_zero_eq_one,one_smul]
  have hxA (a : W) : σ (A (Multiplicative.ofAdd a)) x=polarCharacter R u a • x :=
    hxEig (Submodule.inclusion inf_le_left a)
  obtain ⟨v,hv⟩ := exists_joint_of_first_weight P L hPL π hπ hC hpC σ hR u ⟨x,hxZ⟩
    (fun h => hx (congrArg Subtype.val h)) hxA
  exact ⟨u,v,hu,hv⟩


private theorem inv_translate_action (t a : E) (x : M) :
    σ a (σ t⁻¹ x)=σ t⁻¹ (σ (t*a*t⁻¹) x) := by
  rw [←Module.End.mul_apply,←map_mul,←Module.End.mul_apply,←map_mul]
  congr 1
  group

private def translateFixed (t : E) (hT : ∀ s : K,
    t*β (Multiplicative.ofAdd s)*t⁻¹=β (Multiplicative.ofAdd s)) (x : Z) : Z :=
  ⟨σ t⁻¹ x.val,fun s => by
    have hs : t*β s*t⁻¹=β s := by
      simpa only [_root_.ofAdd_toAdd] using hT s.toAdd
    rw [inv_translate_action σ t,hs,x.property s]⟩

private theorem translateFixed_ne_zero (t : E) (hT : ∀ s : K,
    t*β (Multiplicative.ofAdd s)*t⁻¹=β (Multiplicative.ofAdd s)) (x : Z) (hx : x ≠ 0) :
    translateFixed P L hPL π hπ hC hpC σ t hT x ≠ 0 := by
  intro h
  have h0 := congrArg (fun y : Z => σ t y.val) h
  change σ t (σ t⁻¹ x.val)=σ t 0 at h0
  rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_zero] at h0
  exact hx (Subtype.ext h0)

private theorem polarCharacter_add_scaled (u v a : W) (c : K) :
    polarCharacter R (u+c • v) a=polarCharacter R u a*polarCharacter R v (c • a) := by
  change (AddChar.FiniteField.primitiveChar_to_Complex K) (polar R (u+c • v) a) =
    (AddChar.FiniteField.primitiveChar_to_Complex K) (polar R u a) *
      (AddChar.FiniteField.primitiveChar_to_Complex K) (polar R v (c • a))
  rw [polar_add_left,polar_smul_left_eq,polar_smul_right_eq,AddChar.map_add_eq_mul]

private theorem action_on_weight_product
    (z a b : E) (x : M) (c d : ℂ)
    (hz : σ z x=x) (ha : σ a x=c • x) (hb : σ b x=d • x) :
    σ (z*(a*b)) x=(c*d) • x := by
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hb,map_smul,ha,map_smul,map_smul,hz,
    smul_smul,mul_comm d c]

theorem HasTailWeight.shearFirst {u v : W} (h : HasTailWeight P L hPL π hπ hC hpC σ u v)
    (c : K) : HasTailWeight P L hPL π hπ hC hpC σ (u+c • v) v := by
  obtain ⟨x,hx,hA,hB⟩ := h
  obtain ⟨t,hZ,htB,htA⟩ := exists_lift_first_direction_shear π hπ hC hpC P L hPL c
  let y := translateFixed P L hPL π hπ hC hpC σ t hZ x
  refine ⟨y,translateFixed_ne_zero P L hPL π hπ hC hpC σ t hZ x hx,?_,?_⟩
  · intro a
    change σ (A (Multiplicative.ofAdd a)) (σ t⁻¹ x.val) =
      polarCharacter R (u+c • v) a • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htA,
      action_on_weight_product σ _ _ _ x.val _ _ (x.property _) (hA a) (hB (c • a)),
      map_smul,polarCharacter_add_scaled]
  · intro b
    change σ (B (Multiplicative.ofAdd b)) (σ t⁻¹ x.val) =
      polarCharacter R v b • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htB,hB,map_smul]

theorem HasTailWeight.shearSecond {u v : W} (h : HasTailWeight P L hPL π hπ hC hpC σ u v)
    (c : K) : HasTailWeight P L hPL π hπ hC hpC σ u (v+c • u) := by
  obtain ⟨x,hx,hA,hB⟩ := h
  obtain ⟨t,hZ,htA,htB⟩ := exists_lift_second_direction_shear π hπ hC hpC P L hPL c
  let y := translateFixed P L hPL π hπ hC hpC σ t hZ x
  refine ⟨y,translateFixed_ne_zero P L hPL π hπ hC hpC σ t hZ x hx,?_,?_⟩
  · intro a
    change σ (A (Multiplicative.ofAdd a)) (σ t⁻¹ x.val) =
      polarCharacter R u a • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htA,hA,map_smul]
  · intro b
    change σ (B (Multiplicative.ofAdd b)) (σ t⁻¹ x.val) =
      polarCharacter R (v+c • u) b • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htB,
      action_on_weight_product σ _ _ _ x.val _ _ (x.property _) (hB b) (hA (c • b)),
      map_smul,polarCharacter_add_scaled]

theorem HasTailWeight.diagonal {u v : W} (h : HasTailWeight P L hPL π hπ hC hpC σ u v)
    (g : Gom R) : HasTailWeight P L hPL π hπ hC hpC σ (g.app u) (g.app v) := by
  obtain ⟨x,hx,hA,hB⟩ := h
  obtain ⟨t,hZ,htA,htB⟩ := exists_lift_diagonal_tail π hπ hC hpC P L hPL g⁻¹
  let y := translateFixed P L hPL π hπ hC hpC σ t hZ x
  have hChar (z a : W) : polarCharacter R z ((g⁻¹ : Gom R).val a) =
      polarCharacter R (g.app z) a := by
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar R z (g.val⁻¹ a)) =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar R (g.val z) a)
    congr 1
    have he := polar_map_of_mem (elementaryGroup_le_orthogonalGroup R g.property) z (g.val⁻¹ a)
    rw [LinearEquiv.apply_inv_apply'] at he
    exact he.symm
  refine ⟨y,translateFixed_ne_zero P L hPL π hπ hC hpC σ t hZ x hx,?_,?_⟩
  · intro a
    change σ (A (Multiplicative.ofAdd a)) (σ t⁻¹ x.val) =
      polarCharacter R (g.app u) a • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htA,hA,map_smul,hChar]
  · intro b
    change σ (B (Multiplicative.ofAdd b)) (σ t⁻¹ x.val) =
      polarCharacter R (g.app v) b • (σ t⁻¹ x.val)
    rw [inv_translate_action σ t,htB,hB,map_smul,hChar]

private theorem count_tailWeights
    (hR : (polarBilin R).Nondegenerate)
    {n : ℕ} (f : Fin n ↪ W×W) (hf : ∀ i,
      HasTailWeight P L hPL π hπ hC hpC σ (f i).1 (f i).2) :
    n ≤ finrank ℂ Z := by
  classical
  choose x hx hA hB using hf
  let χ (i : Fin n) : W ⊕ W → ℂ :=
    Sum.elim (polarCharacter R (f i).1) (polarCharacter R (f i).2)
  have hχ : Function.Injective χ := by
    intro i j he
    apply f.injective
    apply Prod.ext
    · apply polarCharacter_injective hR
      exact DFunLike.ext _ _ fun a => congrFun he (.inl a)
    · apply polarCharacter_injective hR
      exact DFunLike.ext _ _ fun b => congrFun he (.inr b)
  have hE (i : Fin n) (a : W ⊕ W) : operator P L hPL π hπ hC hpC σ a (x i)=χ i a • x i := by
    apply Subtype.ext
    rcases a with a | b
    · exact hA i a
    · exact hB i b
  have hFinrank := natCard_le_finrank (linearIndependent_of_eigen
    (operator P L hPL π hπ hC hpC σ) (operator_commute P L hPL π hπ hC hpC σ) χ hχ x hE hx)
  simpa only [Nat.card_fin] using hFinrank

/-- The fixed long-center sector has at least four complete nonzero
quadratic shell families of independent weights. -/
theorem finrank_centerFixed_ge_of_three_tail_hypPairs
    (hK : Nat.card K=3) (hQ : (polarBilin Q).Nondegenerate)
    {J₁ J₂ J₃ : HypPair R} (h₁₂ : J₁.Orth J₂) (h₁₃ : J₁.Orth J₃) (h₂₃ : J₂.Orth J₃)
    (hDetect : ∀ x : E, x^3=1 → σ x=1 → x=1) :
    32*3^(finrank K W-3) ≤ finrank ℂ Z := by
  have hR := (tail_nonDegenerate_and_finrank hQ P L hPL).1
  obtain ⟨u,v,hu,hSeed⟩ := exists_seed_tailWeight P L hPL π hπ hC hpC σ hQ hR J₁ hDetect
  let S := HasTailWeight P L hPL π hπ hC hpC σ
  have hD (g : Gom R) (x y : W) (hS : S x y) : S (g.app x) (g.app y) :=
    HasTailWeight.diagonal P L hPL π hπ hC hpC σ hS g
  have hR' (x y : W) (hS : S x y) (c : K) : S x (y+c • x) :=
    HasTailWeight.shearSecond P L hPL π hπ hC hpC σ hS c
  have hL' (x y : W) (hS : S x y) (c : K) : S (x+c • y) y :=
    HasTailWeight.shearFirst P L hPL π hπ hC hpC σ hS c
  by_cases h : ∃ c : K, v=c • u
  · obtain ⟨c,hc⟩ := h
    obtain ⟨f,hf⟩ := exists_rank_one_weight_embedding hK hR h₁₂ hD hR' hL' hu hc hSeed
    exact count_tailWeights P L hPL π hπ hC hpC σ hR f hf
  · have hInd : ∀ c : K, v≠c • u := fun c hEq => h ⟨c,hEq⟩
    obtain ⟨f,hf⟩ := exists_rank_two_weight_embedding hK hR h₁₂ h₁₃ h₂₃ hD hR' hL' hu hInd hSeed
    exact (Nat.mul_le_mul_right _ (by decide : (32:ℕ)≤48)).trans
      (count_tailWeights P L hPL π hπ hC hpC σ hR f hf)


/-- Five ambient hyperbolic pairs supply the three needed tail pairs and
the fixed-sector count for the long center on the first two pairs. -/
theorem finrank_centerFixed_ge_of_five_hypPairs
    (hK : Nat.card K=3) (hQ : (polarBilin Q).Nondegenerate)
    (F : Fin 5 → HypPair Q) (hF : Pairwise fun i j => (F i).Orth (F j))
    (hDetect : ∀ x : E, x^3=1 → σ x=1 → x=1) :
    let h01 : (F 0).Orth (F 1) := hF (by decide)
    32*3^(finrank K (tail (F 0) (F 1))-3) ≤
      finrank ℂ (centerFixedSpace (longCenter π hπ hC Nat.prime_three hpC (F 0) (F 1) h01) σ) := by
  let P := F 0
  let L := F 1
  let W₀ := tail P L
  let h01 : P.Orth L := hF (by decide)
  have he (i : Fin 5) (hi₀ : (0:Fin 5) ≠ i) (hi₁ : (1:Fin 5) ≠ i) : (F i).e ∈ W₀ := by
    have h0 := hF hi₀
    have h1 := hF hi₁
    exact ⟨HypPair.mem_perp.mpr ⟨h0.ee,h0.fe⟩,HypPair.mem_perp.mpr ⟨h1.ee,h1.fe⟩⟩
  have hf (i : Fin 5) (hi₀ : (0:Fin 5) ≠ i) (hi₁ : (1:Fin 5) ≠ i) : (F i).f ∈ W₀ := by
    have h0 := hF hi₀
    have h1 := hF hi₁
    exact ⟨HypPair.mem_perp.mpr ⟨h0.ef,h0.ff⟩,HypPair.mem_perp.mpr ⟨h1.ef,h1.ff⟩⟩
  let J (i : Fin 5) (hi₀ : (0:Fin 5) ≠ i) (hi₁ : (1:Fin 5) ≠ i) : HypPair (Q.restrict W₀) :=
    (F i).restrict (he i hi₀ hi₁) (hf i hi₀ hi₁)
  have hj (i j : Fin 5) (hi₀ : (0:Fin 5) ≠ i) (hi₁ : (1:Fin 5) ≠ i)
      (hj₀ : (0:Fin 5) ≠ j) (hj₁ : (1:Fin 5) ≠ j) (hij : i≠j) :
      (J i hi₀ hi₁).Orth (J j hj₀ hj₁) :=
    (hF hij).restrict _ _ _ _
  exact finrank_centerFixed_ge_of_three_tail_hypPairs P L h01 π hπ hC hpC σ hK hQ
    (hj 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hj 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (hj 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    hDetect

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalHeis
