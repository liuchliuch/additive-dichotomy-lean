import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! In close to twice the coordinate dimension, the signed permutation
orbit of a simultaneous cubic weight cannot meet two coordinates. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open scoped BigOperators TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {F W : Type*} [Field F] [IsAlgClosed F] [AddCommGroup W]
  [Module F W] [FiniteDimensional F W]

/-- The simultaneous eigenvector construction only needs commuting
operators and a nonzero invariant subspace. -/
private theorem common_eigenvector_in_submodule
    (A : I → Module.End F W) (hC : ∀ i j, Commute (A i) (A j))
    (X : Submodule F W) (hX : X ≠ ⊥) (hAX : ∀ i x, x ∈ X → A i x ∈ X)
    (s : Finset I) :
    ∃ x ∈ X, x ≠ 0 ∧ ∃ c : I → F, ∀ i ∈ s, A i x = c i • x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
      exact ⟨x,hx,hx0,0,by simp⟩
  | @insert j s hj ih =>
      obtain ⟨x,hx,hx0,c,hc⟩ := ih
      let Y := X ⊓ ⨅ i ∈ s, (A i).eigenspace (c i)
      have hxY : x ∈ Y := by
        refine ⟨hx,(Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_⟩
        exact Module.End.mem_eigenspace_iff.mpr (hc i hi)
      let : Nontrivial Y := ⟨⟨⟨x,hxY⟩,0,fun h => hx0 (congrArg Subtype.val h)⟩⟩
      have hY (a : I) (v : W) (hv : v ∈ Y) : A a v ∈ Y := by
        refine ⟨hAX a v hv.1,(Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_⟩
        have hl := Module.End.mem_eigenspace_iff.mp
          (((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp hv.2) i)) hi)
        apply Module.End.mem_eigenspace_iff.mpr
        rw [← Module.End.mul_apply,(hC i a).eq,Module.End.mul_apply,hl,map_smul]
      let B : Module.End F Y := (A j).restrict (fun v => hY j v)
      obtain ⟨μ,hμ⟩ := B.exists_eigenvalue
      obtain ⟨v,hv,hv0⟩ := hμ.exists_hasEigenvector
      refine ⟨v.val,v.property.1,fun h => hv0 (Subtype.ext h),Function.update c j μ,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
      · rw [Function.update_of_ne (show i ≠ j from by
          intro he
          subst i
          exact hj hi)]
        exact Module.End.mem_eigenspace_iff.mp
          (((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp v.property.2) i)) hi)

private theorem choose_ge_of_internal {n s : ℕ} (hs : 0 < s) (hn : s < n) :
    n ≤ n.choose s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
      by_cases h₁ : s = 1
      · simp [h₁]
      by_cases he : s = n
      · subst s
        rw [← Nat.choose_symm (by omega : n ≤ n+1), show n+1-n=1 by omega, Nat.choose_one_right]
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [Nat.choose_succ_succ]
      have hL := ih (s := s+1) (by omega) (by omega)
      have hR := Nat.choose_pos (show s ≤ n by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega

private theorem orbit_size_large {n s : ℕ} (hn : 4 ≤ n) (hs : 2 ≤ s) (hsn : s ≤ n) :
    2*n+2 < n.choose s * 2^s := by
  by_cases h : s = n
  · subst s
    rw [Nat.choose_self,one_mul]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => decide
    | succ j ih =>
        rw [show 4+j.succ=(4+j)+1 by omega,pow_succ]
        omega
  · have hch := choose_ge_of_internal (by omega : 0 < s) (by omega : s < n)
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
    have hb := Nat.mul_le_mul hch hp
    norm_num at hb
    omega

private def weightSupport (a : I → ZMod 3) : Finset I :=
  Finset.univ.filter fun i => a i ≠ 0

@[simp] private theorem mem_weightSupport (a : I → ZMod 3) (i : I) :
    i ∈ weightSupport a ↔ a i ≠ 0 := by simp [weightSupport]

private theorem exists_perm_of_card_eq (S T : Finset I) (hc : S.card = T.card) :
    ∃ σ : Equiv.Perm I, ∀ i, σ i ∈ T ↔ i ∈ S := by
  let e : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using hc)
  let f : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    simpa only [Fintype.card_coe] using congrArg (Fintype.card I-·) hc)
  let σ := Equiv.subtypeCongr e f
  refine ⟨σ,fun i => ?_⟩
  by_cases h : i ∈ S
  · exact iff_of_true (by simpa [σ,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos h]
      using (e ⟨i,h⟩).property) h
  · exact iff_of_false (by simpa [σ,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg h]
      using (f ⟨i,h⟩).property) h

/-- The signed-permutation orbit contains all cubic weights with a
given support size. -/
private theorem word_of_equal_support
    (P : (I → ZMod 3) → Prop)
    (hN : ∀ a i, P a → P (Function.update a i (-a i)))
    (hPerm : ∀ a (σ : Equiv.Perm I), P a → P (a ∘ σ))
    {a b : I → ZMod 3} (hCard : (weightSupport a).card = (weightSupport b).card)
    (ha : P a) : P b := by
  classical
  obtain ⟨σ,hσ⟩ := exists_perm_of_card_eq (weightSupport b) (weightSupport a) hCard.symm
  let c : I → ZMod 3 := a ∘ σ
  have hc : P c := hPerm a σ ha
  have hs (i : I) : (c i = 0) ↔ (b i = 0) :=
    not_iff_not.mp (by simpa only [c,Function.comp_apply,mem_weightSupport] using hσ i)
  have he (i : I) : b i = c i ∨ b i = -c i :=
    (show ∀ u v : ZMod 3, (u=0 ↔ v=0) → v=u ∨ v= -u by decide) _ _ (hs i)
  let m (S : Finset I) (i : I) : ZMod 3 := if i ∈ S then b i else c i
  have hM (S : Finset I) : P (m S) := by
    induction S using Finset.induction_on with
    | empty => simpa [m] using hc
    | @insert i S hi ih =>
        have hM : m (insert i S) = Function.update (m S) i (b i) := by
          funext j
          by_cases hj : j=i
          · subst j
            simp [m]
          · simp [m,hj]
        rw [hM]
        rcases he i with hiC | hiC
        · have hiE : m S i = b i := by simpa [m,hi] using hiC.symm
          rwa [← hiE,Function.update_eq_self]
        · have hval : m S i = c i := by simp [m,hi]
          rw [hiC,← hval]
          exact hN _ _ ih
  simpa [m] using hM Finset.univ

/-- In dimension 2b+2, a nonzero simultaneous cubic weight has at
most one nontrivial coordinate. -/
theorem cubic_weight_support_le_one
    {ζ : F} (hζ : IsPrimitiveRoot ζ 3) (hn : 4 ≤ Fintype.card I)
    (A : I → Module.End F W) (hC : ∀ i j, Commute (A i) (A j))
    (hDim : finrank F W ≤ 2*Fintype.card I+2)
    (hN : ∀ (a : I → ZMod 3) (i : I), (∃ x : W, x ≠ 0 ∧ ∀ j, A j x = ζ^(a j).val • x) →
      (∃ x : W, x ≠ 0 ∧ ∀ j, A j x = ζ^((Function.update a i (-a i)) j).val • x))
    (hPerm : ∀ (a : I → ZMod 3) (σ : Equiv.Perm I),
      (∃ x : W, x ≠ 0 ∧ ∀ j, A j x = ζ^(a j).val • x) →
      ∃ x : W, x ≠ 0 ∧ ∀ j, A j x = ζ^((a ∘ σ) j).val • x)
    {a : I → ZMod 3} (ha : ∃ x : W, x ≠ 0 ∧ ∀ j, A j x = ζ^(a j).val • x) :
    (weightSupport a).card ≤ 1 := by
  classical
  by_contra! h
  let P := fun a : I → ZMod 3 => ∃ x : W, x ≠ 0 ∧ ∀ i, A i x = ζ^(a i).val • x
  let S := (weightSupport a).card
  let U := {T : Finset I // T ∈ (Finset.univ : Finset I).powersetCard S}
  let X := (T : U) × (T.val → Bool)
  let weight (u : X) (i : I) : ZMod 3 :=
    if hi : i ∈ u.1.val then (if u.2 ⟨i,hi⟩ then 1 else -1) else 0
  have hS (T : U) : T.val.card = S := (Finset.mem_powersetCard.mp T.property).2
  have hSupp (u : X) : weightSupport (weight u) = u.1.val := by
    ext i
    rw [mem_weightSupport]
    by_cases hi : i ∈ u.1.val
    · simp only [weight,dif_pos hi]
      split_ifs <;> norm_num [hi]
    · simp [weight,hi]
  have hP (i : X) : P (weight i) :=
    word_of_equal_support P hN hPerm (by rw [hSupp,hS]) ha
  choose v hv hAv using hP
  have hweight : Function.Injective weight := by
    rintro ⟨T,f⟩ ⟨U,g⟩ hEq
    have hTU : T = U := Subtype.ext (by
      have := congrArg weightSupport hEq
      simpa only [hSupp] using this)
    subst U
    congr
    funext i
    have h := congrFun hEq i.val
    simp only [weight,i.property,dite_true] at h
    exact (show ∀ b c : Bool, (if b then 1 else (-1:ZMod 3)) =
      (if c then 1 else -1) → b=c by decide) _ _ h
  let χ (i : X) (j : I) := ζ^(weight i j).val
  have hχ : Function.Injective χ := fun i j h =>
    hweight (funext fun t => ZMod.val_injective 3
      (hζ.pow_inj ((weight i t).val_lt) ((weight j t).val_lt) (congrFun h t)))
  have hli := linearIndependent_of_eigen A hC χ hχ v hAv hv
  have hCard : Fintype.card X = (Fintype.card I).choose S * 2^S := by
    rw [Fintype.card_sigma]
    have hV (T : U) : Fintype.card (T.val → Bool) = 2^S := by rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hS]
    simp only [hV,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
    change Fintype.card ↥((Finset.univ : Finset I).powersetCard S) =
      (Fintype.card I).choose S
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
  have hI := hli.fintype_card_le_finrank
  rw [hCard] at hI
  exact (not_le_of_gt (orbit_size_large hn (by omega : 2 ≤ S) (Finset.card_le_univ _)))
    (hI.trans hDim)

section Binary

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- The moving projection of a cubic binary operator. -/
def cubicMovingProjection (a : Module.End (ZMod 2) V) : Module.End (ZMod 2) V :=
  a+a^2

theorem cubicMovingProjection_idempotent (a : Module.End (ZMod 2) V) (ha : a^3=1) :
    cubicMovingProjection a * cubicMovingProjection a = cubicMovingProjection a := by
  have hFour : a^4 = a := by rw [show (4:ℕ) = 3+1 by decide,pow_add,ha,one_mul,pow_one]
  unfold cubicMovingProjection
  calc (a+a^2)*(a+a^2) = a^2+a^3+a^3+a^4 := by noncomm_ring
    _ = a+a^2 := by
      rw [ha,hFour]
      have h2 : (1+1 : Module.End (ZMod 2) V) = 0 := by
        ext v
        change v+v=0
        calc v+v = (1+1 : ZMod 2) • v := by simp [add_smul]
          _ = 0 := by rw [show (1+1 : ZMod 2)=0 by decide,zero_smul]
      rw [add_assoc (a^2) 1 1,h2,add_zero,add_comm]

/-- A binary representation with compatible block rotations,
involutions and coordinate permutations has disjoint moving planes. -/
theorem binary_cubic_moving_orthogonal
    {G : Type*} [Group G] (ρ : G →* Module.End (ZMod 2) V)
    (a t : I → G) (hOrder : ∀ i, a i^3 = 1)
    (hAC : ∀ i j, Commute (a i) (a j))
    (hSign : ∀ i j, a j*t i = t i*(if i=j then (a j)^2 else a j))
    (hPerm : ∀ σ : Equiv.Perm I, ∃ g : G, ∀ i, a i*g = g*a (σ i))
    (hn : 4 ≤ Fintype.card I) (hV : finrank (ZMod 2) V ≤ 2*Fintype.card I+2)
    {i j : I} (hij : i ≠ j) :
    cubicMovingProjection (ρ (a i))*cubicMovingProjection (ρ (a j)) = 0 := by
  classical
  let k := ZMod 2
  let K := AlgebraicClosure k
  let U := K ⊗[k] V
  let extρ : Module.End k V →ₐ[k] Module.End K U := Module.End.baseChangeHom k K V
  let π := extρ.toMonoidHom.comp ρ
  let A : I → Module.End K U := fun i => π (a i)
  have hC : ∀ i j, Commute (A i) (A j) := fun i j => (hAC i j).map π
  have hPow (i : I) : A i^3=1 := by change (π (a i))^3=1; rw [← map_pow,hOrder,map_one]
  have hFin : finrank K U ≤ 2*Fintype.card I+2 := (Module.finrank_baseChange (R := K) (S := k) (M' := V)).trans_le hV
  have hζ3 : (3 : K) ≠ 0 := by
    have h3 := (algebraMap k K).injective.ne (by decide : (3 : k) ≠ 0)
    simpa only [map_ofNat,map_zero] using h3
  let : NeZero (3 : K) := ⟨hζ3⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have hNeg (b : ZMod 3) : (ζ^b.val)^2 = ζ^(-b).val := by
    fin_cases b
    · change (ζ^0)^2 = ζ^0
      simp
    · change (ζ^1)^2 = ζ^2
      rw [pow_one]
    · change (ζ^2)^2 = ζ^1
      rw [← pow_mul,show 2*2=3+1 by decide,pow_add,hζ.pow_eq_one,one_mul]
  have hNonzero (g : G) {x : U} (hx : x ≠ 0) : π g x ≠ 0 :=
    fun h0 => hx (by
      have h := congrArg (fun f : Module.End K U => f x) (show π g⁻¹*π g = 1 by
        rw [← map_mul,inv_mul_cancel,map_one])
      simpa [Module.End.mul_apply,h0] using h.symm)
  let P := fun b : I → ZMod 3 => ∃ x : U, x ≠ 0 ∧ ∀ i, A i x = ζ^(b i).val • x
  have hPneg (b : I → ZMod 3) (l : I) (hb : P b) : P (Function.update b l (-b l)) := by
    obtain ⟨x,hx,hA⟩ := hb
    refine ⟨π (t l) x,hNonzero _ hx,fun m => ?_⟩
    have h := congrArg (fun f : Module.End K U => f x) (congrArg π (hSign l m))
    by_cases he : l=m
    · subst m
      have hExp : ((A l)^2) x = (ζ^(b l).val)^2 • x := by
        rw [pow_two,Module.End.mul_apply,hA,map_smul,hA,smul_smul,pow_two]
      have h' : A l (π (t l) x) = π (t l) (((A l)^2) x) := by
        simpa only [map_mul,ite_true,map_pow,Module.End.mul_apply] using h
      rw [hExp,map_smul] at h'
      simpa only [hNeg,Function.update_self] using h'
    · have h' : A m (π (t l) x) = π (t l) (A m x) := by
        simpa only [map_mul,if_neg he,Module.End.mul_apply] using h
      rw [hA,map_smul] at h'
      simpa only [Function.update_of_ne (Ne.symm he)] using h'
  have hPperm (b : I → ZMod 3) (σ : Equiv.Perm I) (hb : P b) : P (b ∘ σ) := by
    obtain ⟨g,hg⟩ := hPerm σ
    obtain ⟨x,hx,hAx⟩ := hb
    refine ⟨π g x,hNonzero _ hx,fun l => ?_⟩
    have h := congrArg (fun f : Module.End K U => f x) (congrArg π (hg l))
    have h' : A l (π g x) = π g (A (σ l) x) := by
      simpa only [map_mul,Module.End.mul_apply] using h
    rw [hAx,map_smul] at h'
    simpa only [Function.comp_apply] using h'
  let B := cubicMovingProjection (ρ (a i))*cubicMovingProjection (ρ (a j))
  let Z := extρ B
  let X := Z.range
  by_contra hB
  have hZ : Z ≠ 0 := by
    intro he
    apply hB
    apply LinearMap.ext
    intro v
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one k (show (1 : K) ≠ 0 from one_ne_zero)
    let eval := (TensorProduct.lid k V).toLinearMap.comp
      (TensorProduct.map ℓ (LinearMap.id : Module.End k V))
    have h := congrArg (fun f : Module.End K U => eval (f (1 ⊗ₜ[k] v))) he
    change eval (1 ⊗ₜ[k] B v) = eval 0 at h
    change B v = 0
    simpa [eval,hℓ] using h
  have hX : X ≠ ⊥ := fun h => hZ (LinearMap.range_eq_bot.mp h)
  have hZformula : Z = (A i+(A i)^2)*(A j+(A j)^2) := by
    change extρ ((ρ (a i)+(ρ (a i))^2)*(ρ (a j)+(ρ (a j))^2)) =
      (extρ (ρ (a i))+(extρ (ρ (a i)))^2)*
        (extρ (ρ (a j))+(extρ (ρ (a j)))^2)
    simp only [map_mul,map_add,map_pow]
  have hAX (m : I) (v : U) (hv : v ∈ X) : A m v ∈ X := by
    obtain ⟨u,rfl⟩ := hv
    have hm : Commute (A m) Z := by
      rw [hZformula]
      exact ((hC m i).add_right ((hC m i).pow_right _)).mul_right
        ((hC m j).add_right ((hC m j).pow_right _))
    exact ⟨A m u, congrArg (fun f : Module.End K U => f u) hm.eq.symm⟩
  obtain ⟨x,hx,hx0,χ,hχ⟩ := common_eigenvector_in_submodule A hC X hX hAX Finset.univ
  have hχPow (m : I) : (χ m)^3 = 1 := by
    have hEig : (A m).HasEigenvector (χ m) x :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hχ m (Finset.mem_univ _)),hx0⟩
    have h := hEig.pow_apply 3
    rw [hPow,Module.End.one_apply] at h
    exact smul_left_injective K hx0 (h.symm.trans (one_smul _ _).symm)
  choose c hc hc' using fun m : I => hζ.eq_pow_of_pow_eq_one (hχPow m)
  let b : I → ZMod 3 := fun m => c m
  have hb : P b := ⟨x,hx0,fun m => by
    rw [show (b m).val = c m by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hc m)]]
    exact (hχ m (Finset.mem_univ _)).trans (congrArg (fun f : K => f • x) (hc' m).symm)⟩
  have hiFix : (A i+(A i)^2) x = x := by
    obtain ⟨y,hy⟩ := hx
    have hPi : (A i+(A i)^2)*(A i+(A i)^2) = A i+(A i)^2 := by
      change (extρ (ρ (a i))+(extρ (ρ (a i)))^2)*
        (extρ (ρ (a i))+(extρ (ρ (a i)))^2) =
          extρ (ρ (a i))+(extρ (ρ (a i)))^2
      simpa only [map_mul,map_add,map_pow,cubicMovingProjection] using
        congrArg extρ (cubicMovingProjection_idempotent (ρ (a i))
          (by rw [← map_pow,hOrder,map_one]))
    rw [← hy,hZformula,← Module.End.mul_apply,← mul_assoc,hPi]
  have hjFix : (A j+(A j)^2) x = x := by
    obtain ⟨y,hy⟩ := hx
    have hPj : (A j+(A j)^2)*(A j+(A j)^2) = A j+(A j)^2 := by
      change (extρ (ρ (a j))+(extρ (ρ (a j)))^2)*
        (extρ (ρ (a j))+(extρ (ρ (a j)))^2) =
          extρ (ρ (a j))+(extρ (ρ (a j)))^2
      simpa only [map_mul,map_add,map_pow,cubicMovingProjection] using
        congrArg extρ (cubicMovingProjection_idempotent (ρ (a j)) (by rw [← map_pow,hOrder,map_one]))
    have hComm : Commute (A j+(A j)^2) (A i+(A i)^2) :=
      ((hC j i).add_right ((hC j i).pow_right _)).add_left
        (((hC j i).pow_left _).add_right (((hC j i).pow_left _).pow_right _))
    rw [← hy,hZformula,← Module.End.mul_apply,← mul_assoc,hComm.eq,mul_assoc,hPj]
  have hb0 (m : I) (hm : (A m+(A m)^2) x = x) : b m ≠ 0 := by
    intro hbm
    obtain ⟨_,_,hAx⟩ := hb
    have hEig := hχ m (Finset.mem_univ _)
    have hc0 : c m = 0 := by
      have he := congrArg ZMod.val hbm
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hc m)] at he
      exact he
    have hOne : A m x = x := by rw [hEig,← hc' m,hc0,pow_zero,one_smul]
    have hSq : ((A m)^2) x = x := by rw [pow_two,Module.End.mul_apply,hOne,hOne]
    have hx2 : x+x=0 := by
      change x+x=0
      rw [← one_smul K x,← add_smul]
      have hh : (1+1 : K)=0 := by
        rw [← map_one (algebraMap k K),← map_add]
        convert (algebraMap k K).map_zero using 2
        decide
      rw [hh,zero_smul]
    exact hx0 (by simpa [LinearMap.add_apply,hOne,hSq,hx2] using hm.symm)
  have hSmall := cubic_weight_support_le_one hζ hn A hC hFin hPneg hPperm hb
  have hLarge : 2 ≤ (weightSupport b).card := by
    have hSub : ({i,j} : Finset I) ⊆ weightSupport b := by
      intro m hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (mem_weightSupport _ _).mpr (hb0 _ hiFix)
      · exact (mem_weightSupport _ _).mpr (hb0 _ hjFix)
    simpa [hij] using Finset.card_le_card hSub
  omega

end Binary

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
