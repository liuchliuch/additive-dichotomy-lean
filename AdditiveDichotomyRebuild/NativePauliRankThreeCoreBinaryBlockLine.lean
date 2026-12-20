import AdditiveDichotomyRebuild.NativePauliRankThreeCoreBinaryBlockWeights
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! In dimension two above the sum of the cubic coordinate planes, the
two-dimensional fixed summand supplies a line unless a coordinate
involution has displacement rank one. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {I G V : Type*} [Fintype I] [DecidableEq I] [Group G]
  [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- The coordinate subgroups of a binary symplectic group and its
generators supported on at most two hyperbolic planes. -/
structure BinaryBlockSystem (I G : Type*) [Fintype I] [DecidableEq I] [Group G] where
  a : I → G
  t : I → G
  cube : ∀ i, a i^3 = 1
  cube_ne : ∀ i, a i ≠ 1
  invol : ∀ i, t i^2 = 1
  commute_a : ∀ i j, Commute (a i) (a j)
  commute_t : ∀ i j, Commute (t i) (t j)
  sign : ∀ i j, a j*t i = t i*(if i=j then (a j)^2 else a j)
  perm : ∀ σ : Equiv.Perm I, ∃ g : G, ∀ i, a i*g = g*a (σ i)
  sparse : Subgroup.closure {g : G | ∃ i j : I, ∀ k : I, k ≠ i → k ≠ j →
    Commute g (a k) ∧ Commute g (t k)} = ⊤

private abbrev F₂ := ZMod 2

private def equivEnd : (V ≃ₗ[F₂] V) →* Module.End F₂ V where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem end_comm_eval {S T : Module.End F₂ V} (h : Commute S T) (x : V) :
    S (T x) = T (S x) := congrArg (fun f : Module.End F₂ V => f x) h.eq

private theorem binary_line_fixed {W : Type*} [AddCommGroup W] [Module F₂ W]
    (hW : finrank F₂ W = 1) {T : Module.End F₂ W} (hT : Function.Injective T) :
    T = 1 := by
  have hpos : 0 < finrank F₂ W := by omega
  let : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have hspan := (finrank_eq_one_iff_of_nonzero' v hv).mp hW
  obtain ⟨c,hc⟩ := hspan (T v)
  have hvT : T v = v := by
    rcases (show ∀ c : F₂, c=0 ∨ c=1 by decide) c with rfl | rfl
    · exact (hv (hT (by simpa using hc.symm))).elim
    · simpa using hc.symm
  ext w
  obtain ⟨d,hd⟩ := hspan w
  rw [← hd,map_smul,hvT,Module.End.one_apply]

private theorem binary_invol_displacement {W : Type*} [AddCommGroup W] [Module F₂ W]
    [FiniteDimensional F₂ W] {T : Module.End F₂ W} (hT : T^2 = 1) :
    (T-1).range ≤ (T-1).ker := by
  rintro _ ⟨v,rfl⟩
  change T (T v-v) - (T v-v) = 0
  have ht := congrArg (fun f : Module.End F₂ W => f v) hT
  rw [pow_two,Module.End.mul_apply,Module.End.one_apply] at ht
  have h₂ (x : W) : x+x=0 := by
    calc x+x = (1+1 : F₂) • x := by simp [add_smul]
      _ = 0 := by rw [show (1+1 : F₂)=0 by decide,zero_smul]
  rw [map_sub,ht]
  calc
    v-T v-(T v-v) = (v+v)-(T v+T v) := by abel
    _ = 0 := by rw [h₂,h₂,sub_zero]

private theorem binary_invol_displacement_dim {W : Type*} [AddCommGroup W] [Module F₂ W]
    [FiniteDimensional F₂ W] {T : Module.End F₂ W}
    (hT : T^2 = 1) (hW : finrank F₂ W ≤ 2) :
    finrank F₂ (T-1).range ≤ 1 := by
  have h₁ := Submodule.finrank_mono (binary_invol_displacement hT)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (T-1)
  omega

private theorem restrict_pow_eq_one {T : Module.End F₂ V} {X : Submodule F₂ V}
    (hTX : ∀ x ∈ X, T x ∈ X) (m : ℕ) (hT : T^m=1) :
    ((T.restrict hTX : Module.End F₂ X)^m) = 1 := by
  have h (n : ℕ) (x : X) : (((T.restrict hTX : Module.End F₂ X)^n) x).val = (T^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]; exact congrArg T ih
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [h,hT]
  rfl

private theorem pow_eq_one_injective {T : Module.End F₂ V} {m : ℕ} (hm : 0 < m) (hT : T^m=1) :
    Function.Injective T := by
  intro x y he
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := congrArg (fun f : Module.End F₂ V => f x) hT
  have h' := congrArg (fun f : Module.End F₂ V => f y) hT
  rw [pow_succ,Module.End.mul_apply,Module.End.one_apply] at h h'
  exact h.symm.trans ((congrArg (T^m) he).trans h')

private theorem binary_cubic_fixed_ker {A : Module.End F₂ V} (hA : A^3=1) (x : V) :
    cubicMovingProjection A x = 0 ↔ A x = x := by
  have h₂ (v : V) : v+v=0 := by
    calc v+v = (1+1 : F₂) • v := by simp [add_smul]
      _ = 0 := by rw [show (1+1 : F₂)=0 by decide,zero_smul]
  constructor
  · intro h
    apply (pow_eq_one_injective (by decide : 0 < 3) hA)
    have hs : A x + A (A x)=0 := by
      simpa [cubicMovingProjection,pow_two,Module.End.mul_apply] using h
    exact add_left_cancel (hs.trans (h₂ (A x)).symm)
  · intro h
    simpa [cubicMovingProjection,pow_two,Module.End.mul_apply,h] using h₂ x

private theorem range_eq_bot_of_fixed {T : Module.End F₂ V} (h : ∀ x, T x = x) :
    (T-1).range = ⊥ := by
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  simp [h]

private theorem submodule_range_disjoint_of_idempotent {P : Module.End F₂ V} (hP : P*P=P) :
    Disjoint P.range P.ker := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨y,rfl⟩ h
  have he := congrArg (fun f : Module.End F₂ V => f y) hP
  exact he.symm.trans h

private theorem cubic_plane_from_orthogonal_projections
    (B : BinaryBlockSystem I G) (hI : 4 ≤ Fintype.card I)
    (ρ : G →* (V ≃ₗ[F₂] V)) (hρ : Function.Injective ρ)
    (hV : finrank F₂ V ≤ 2*Fintype.card I+2) :
    let A := fun i => (ρ (B.a i)).toLinearMap
    let P := fun i => cubicMovingProjection (A i)
    let W := fun i => (P i).range
    let W₀ := ⨅ i, (P i).ker
    (∀ i, P i*P i=P i) ∧ (∀ i j, i ≠ j → P i*P j = 0) ∧
      (∀ i, finrank F₂ (W i) = 2) ∧ finrank F₂ W₀ ≤ 2 := by
  classical
  dsimp only
  let A := fun i => (ρ (B.a i)).toLinearMap
  let P := fun i => cubicMovingProjection (A i)
  let W := fun i => (P i).range
  let W₀ := ⨅ i, (P i).ker
  let r := equivEnd.comp ρ
  have hA (i : I) : A i^3 = 1 := by change (r (B.a i))^3=1; rw [←map_pow,B.cube,map_one]
  have hPP (i : I) : P i*P i=P i := cubicMovingProjection_idempotent _ (hA i)
  have hPQ (i j : I) (hij : i ≠ j) : P i*P j=0 :=
    binary_cubic_moving_orthogonal r B.a B.t B.cube
      (B.commute_a) B.sign B.perm hI hV hij
  have hWi (i : I) : 2 ≤ finrank F₂ (W i) := by
    have hP0 : P i ≠ 0 := by
      intro he
      apply B.cube_ne i (hρ ?_)
      apply LinearEquiv.ext
      intro v
      rw [map_one]
      change A i v = v
      exact (binary_cubic_fixed_ker (hA i) v).mp (show P i v=0 by rw [he]; rfl)
    have hW0 : W i ≠ ⊥ := fun he => hP0 (LinearMap.range_eq_bot.mp he)
    have hDim0 : 0 < finrank F₂ (W i) := Submodule.one_le_finrank_iff.mpr hW0
    by_contra hn
    have hDim1 : finrank F₂ (W i) = 1 := by omega
    have hAW (x : V) (hx : x ∈ W i) : A i x ∈ W i := by
      obtain ⟨y,rfl⟩ := hx
      exact ⟨A i y,(end_comm_eval ((Commute.refl (A i)).add_right ((Commute.refl (A i)).pow_right _)) y).symm⟩
    let S : Module.End F₂ (W i) := (A i).restrict hAW
    have hS := binary_line_fixed hDim1
      (pow_eq_one_injective (by decide : 0 < 3) (restrict_pow_eq_one hAW 3 (hA i)))
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have ha : A i x = x := congrArg (fun f : Module.End F₂ (W i) => (f ⟨x,hx⟩).val) hS
    have hp := (binary_cubic_fixed_ker (hA i) x).mpr ha
    exact hx0 ((Submodule.disjoint_def.mp (submodule_range_disjoint_of_idempotent (hPP i))) x hx hp)
  have hOrth (i j : I) (hij : i ≠ j) : W j ≤ (P i).ker := by
    rintro _ ⟨v,rfl⟩
    change (P i*P j) v=0
    rw [hPQ i j hij,LinearMap.zero_apply]
  have hInd : iSupIndep W := iSupIndep_def.mpr fun i =>
    (submodule_range_disjoint_of_idempotent (hPP i)).mono_right
      (iSup_le fun j => iSup_le fun hj => hOrth i j hj.symm)
  have hSum : finrank F₂ (⨆ i, W i : Submodule F₂ V) = ∑ i, finrank F₂ (W i) := by
    rw [Submodule.iSup_eq_range_dfinsupp_lsum W, ← (LinearEquiv.ofInjective
      (DFinsupp.lsum ℕ fun i => (W i).subtype) hInd.dfinsupp_lsum_injective).finrank_eq]
    exact Module.finrank_directSum (R := F₂) (fun i => W i)
  have hLeast : 2 * Fintype.card I ≤ ∑ i, finrank F₂ (W i) := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hWi i)
  have hEqual (i j : I) : finrank F₂ (W i) = finrank F₂ (W j) := by
    obtain ⟨g,hg⟩ := B.perm (Equiv.swap j i)
    have he : A j*r g = r g*A i := by
      change r (B.a j)*r g = r g*r (B.a i)
      simpa only [map_mul,Equiv.swap_apply_left] using congrArg r (hg j)
    have he₂ : (A j)^2*r g = r g*(A i)^2 := by
      simp only [pow_two]
      calc (A j*A j)*r g = A j*(A j*r g) := mul_assoc _ _ _
        _ = A j*(r g*A i) := by rw [he]
        _ = (A j*r g)*A i := (mul_assoc _ _ _).symm
        _ = (r g*A i)*A i := by rw [he]
        _ = r g*(A i*A i) := mul_assoc _ _ _
    have hp : P j*r g = r g*P i := by
      simp only [P,cubicMovingProjection,add_mul,mul_add,he,he₂]
    have hmap : (W i).map (ρ g).toLinearMap = W j := by
      ext x
      constructor
      · rintro ⟨_,⟨y,rfl⟩,rfl⟩
        exact ⟨r g y,congrArg (fun f : Module.End F₂ V => f y) hp⟩
      · rintro ⟨z,rfl⟩
        obtain ⟨y,rfl⟩ := (ρ g).surjective z
        exact ⟨P i y,⟨y,rfl⟩,(congrArg (fun f : Module.End F₂ V => f y) hp).symm⟩
    exact ((ρ g).ofSubmodules (W i) (W j) hmap).finrank_eq
  have hMax : ∀ i, finrank F₂ (W i) = 2 := by
    intro i
    have he : ∑ j, finrank F₂ (W j) = Fintype.card I * finrank F₂ (W i) := by
      simp only [hEqual _ i,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    have hl := Submodule.finrank_le (⨆ j, W j)
    rw [hSum,he] at hl
    change Fintype.card I * finrank F₂ (W i) ≤ finrank F₂ V at hl
    have hwi := hWi i
    by_contra hh
    have hm := Nat.mul_le_mul_left (Fintype.card I) (show 3 ≤ finrank F₂ (W i) by omega)
    omega
  have hDisj : Disjoint (⨆ i, W i) W₀ := by
    rw [Submodule.disjoint_def]
    intro x hx h0
    have hPsum (i : I) (y : V) (hy : y ∈ W i) : (∑ j, P j) y = y := by
      obtain ⟨z,rfl⟩ := hy
      simp only [LinearMap.sum_apply]
      rw [Finset.sum_eq_single i]
      · exact congrArg (fun f : Module.End F₂ V => f z) (hPP i)
      · intro j _ hj
        exact congrArg (fun f : Module.End F₂ V => f z) (hPQ j i hj)
      · simp
    have hfix : x ∈ ((∑ j, P j) - 1).ker := by
      apply (iSup_le (fun i x hx => ?_) : (⨆ i, W i) ≤ _) hx
      change (∑ j, P j) x-x=0
      rw [hPsum i x hx,sub_self]
    have hzero : (∑ j, P j) x = 0 := by
      rw [LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      exact (Submodule.mem_iInf _).mp h0 j
    change (∑ j, P j) x-x=0 at hfix
    simpa [hzero] using hfix
  have ht := Submodule.finrank_add_finrank_le_of_disjoint hDisj
  rw [hSum] at ht
  change (∑ i, finrank F₂ (W i)) + finrank F₂ W₀ ≤ finrank F₂ V at ht
  have hFixedDim : finrank F₂ W₀ ≤ 2 := by omega
  exact ⟨hPP,hPQ,hMax,hFixedDim⟩

private theorem binary_invol_fixed_of_commute_cubic {W : Type*} [AddCommGroup W] [Module F₂ W]
    [FiniteDimensional F₂ W] {T A : Module.End F₂ W} (hT : T^2=1) (hA : A^3=1)
    (hc : Commute A T) (hW : finrank F₂ W ≤ 2) (hFix : ∀ x, A x = x → x = 0) :
    T = 1 := by
  let D := T-1
  have hAD : Commute A D := hc.sub_right (Commute.one_right A)
  by_contra hn
  have hD : D ≠ 0 := fun hh => hn (sub_eq_zero.mp hh)
  have hR0 : D.range ≠ ⊥ := fun hh => hD (LinearMap.range_eq_bot.mp hh)
  have hd : finrank F₂ D.range = 1 := by
    have hp := Submodule.one_le_finrank_iff.mpr hR0
    have hb := binary_invol_displacement_dim hT hW
    change finrank F₂ D.range ≤ 1 at hb
    omega
  have hAR : ∀ x ∈ D.range, A x ∈ D.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨A x,(end_comm_eval hAD x).symm⟩
  have hARone := binary_line_fixed hd (pow_eq_one_injective (by decide : 0 < 3)
    (restrict_pow_eq_one hAR 3 hA))
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR0
  exact hx0 (hFix x (congrArg (fun f : Module.End F₂ D.range => (f ⟨x,hx⟩).val) hARone))

/-- Two dimensions beyond the natural module leave only two possibilities:
a rank-one involution, or a proper invariant line. -/
theorem binary_block_rank_one_or_invariant_line
    (B : BinaryBlockSystem I G) (hI : 4 ≤ Fintype.card I)
    (ρ : G →* (V ≃ₗ[F₂] V)) (hρ : Function.Injective ρ)
    (hV : finrank F₂ V ≤ 2*Fintype.card I+2) :
    (∃ g : G, finrank F₂ ((ρ g).toLinearMap-1).range = 1) ∨
      (∃ L : Submodule F₂ V, finrank F₂ L = 1 ∧ ∀ g x, x ∈ L → ρ g x ∈ L) := by
  classical
  let r := equivEnd.comp ρ
  let A := fun i => r (B.a i)
  let T := fun i => r (B.t i)
  let P := fun i => cubicMovingProjection (A i)
  let W := fun i => (P i).range
  let W₀ := ⨅ i, (P i).ker
  let D := fun i => T i-1
  have hAc (i : I) : A i^3=1 := by change (r (B.a i))^3=1; rw [← map_pow,B.cube,map_one]
  have hTc (i : I) : T i^2=1 := by change (r (B.t i))^2=1; rw [← map_pow,B.invol,map_one]
  obtain ⟨hPP,hPQ,hWi,hW₀⟩ := cubic_plane_from_orthogonal_projections B hI ρ hρ hV
  change ∀ i, P i*P i=P i at hPP
  change ∀ i j, i ≠ j → P i*P j=0 at hPQ
  change ∀ i, finrank F₂ (W i)=2 at hWi
  change finrank F₂ W₀ ≤ 2 at hW₀
  have hTP (i j : I) : Commute (T i) (P j) := by
    change T i*(A j+(A j)^2) = (A j+(A j)^2)*T i
    have h := congrArg r (B.sign i j)
    by_cases e : i=j
    · subst j
      simp only [ite_true,map_mul,map_pow] at h
      change A i*T i=T i*(A i)^2 at h
      have h' : (A i)^2*T i=T i*A i := by
        calc
          (A i)^2*T i = A i*(A i*T i) := by rw [pow_two,mul_assoc]
          _ = (T i*(A i)^2)*(A i)^2 := by rw [h,←mul_assoc,h]
          _ = T i*A i := by rw [mul_assoc,←pow_add,show (2:ℕ)+2=3+1 by decide,
            pow_add,hAc,one_mul,pow_one]
      rw [mul_add,add_mul,h,h',add_comm]
    · simp only [if_neg e,map_mul] at h
      have hc : Commute (T i) (A j) := h.symm
      exact (hc.add_right (hc.pow_right _)).eq
  have hTW (i j : I) (x : V) (hx : x ∈ W j) : T i x ∈ W j := by
    rcases hx with ⟨y,rfl⟩
    exact ⟨T i y,(end_comm_eval (hTP i j) y).symm⟩
  have hTW₀ (i : I) (x : V) (hx : x ∈ W₀) : T i x ∈ W₀ := by
    apply (Submodule.mem_iInf _).mpr
    intro j
    change P j (T i x)=0
    rw [end_comm_eval (hTP i j).symm,show P j x=0 from (Submodule.mem_iInf _).mp hx j,map_zero]
  have hAW (j : I) (x : V) (hx : x ∈ W j) : A j x ∈ W j := by
    rcases hx with ⟨y,rfl⟩
    exact ⟨A j y,(end_comm_eval ((Commute.refl (A j)).add_right
      ((Commute.refl (A j)).pow_right _)) y).symm⟩
  have hFixed (j : I) (x : V) (hx : x ∈ W j) (h : A j x=x) : x=0 := by
    exact (Submodule.disjoint_def.mp (submodule_range_disjoint_of_idempotent (hPP j))) x hx
      ((binary_cubic_fixed_ker (hAc j) x).mpr h)
  let TR (i j : I) : Module.End F₂ (W j) := (T i).restrict (hTW i j)
  let AR (j : I) : Module.End F₂ (W j) := (A j).restrict (hAW j)
  have hTRc (i j : I) : TR i j^2=1 := restrict_pow_eq_one (hTW i j) 2 (hTc i)
  have hARc (j : I) : AR j^3=1 := restrict_pow_eq_one (hAW j) 3 (hAc j)
  have hTrivial (i j : I) (hij : i ≠ j) : TR i j=1 := by
    have hc : Commute (AR j) (TR i j) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f : Module.End F₂ V => f x.val)
        (by simpa only [if_neg hij,map_mul] using congrArg r (B.sign i j))
    apply binary_invol_fixed_of_commute_cubic (hTRc i j) (hARc j) hc (hWi j).le
    intro x hx
    apply Subtype.ext
    exact hFixed j x.val x.property (congrArg Subtype.val hx)
  have hNontriv (i : I) : TR i i ≠ 1 := by
    intro he
    have ht : ∀ x ∈ W i, T i x=x := fun x hx =>
      congrArg (fun f : Module.End F₂ (W i) => (f ⟨x,hx⟩).val) he
    have hAct (x : V) (hx : x ∈ W i) : A i x = ((A i)^2) x := by
      have hsign : A i*T i = T i*(A i)^2 := by
        simpa only [map_mul,map_pow] using congrArg r
          (show B.a i*B.t i = B.t i*(B.a i)^2 by simpa using B.sign i i)
      have he' := congrArg (fun f : Module.End F₂ V => f x) hsign
      have hx' : ((A i)^2) x ∈ W i := by
        rw [pow_two,Module.End.mul_apply]
        exact hAW i _ (hAW i x hx)
      change A i (T i x) = T i (((A i)^2) x) at he'
      rwa [ht x hx,ht _ hx'] at he'
    have hp : 0 < finrank F₂ (W i) := by rw [hWi]; decide
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hp)
    apply hx0 (hFixed i x hx ?_)
    apply pow_eq_one_injective (by decide : 0 < 3) (hAc i)
    simpa [pow_two,Module.End.mul_apply] using (hAct x hx).symm
  let UR (i : I) : Module.End F₂ W₀ := (T i).restrict (hTW₀ i)
  let R (i : I) := (TR i i-1).range
  let L₀ (i : I) := (UR i-1).range
  let L (i : I) := (L₀ i).map W₀.subtype
  have hURc (i : I) : UR i^2=1 := restrict_pow_eq_one (hTW₀ i) 2 (hTc i)
  have hR (i : I) : finrank F₂ (R i)=1 := by
    have hp : R i ≠ ⊥ := fun he => hNontriv i (sub_eq_zero.mp (LinearMap.range_eq_bot.mp he))
    have hpos := Submodule.one_le_finrank_iff.mpr hp
    have hb := binary_invol_displacement_dim (hTRc i i) (hWi i).le
    change finrank F₂ (R i) ≤ 1 at hb
    omega
  have hDec (x : V) : ∃ z : W₀, x=z.val+∑ j, P j x := by
    have h0 : x-∑ j,P j x ∈ W₀ := by
      apply (Submodule.mem_iInf _).mpr
      intro j
      change P j (x-∑ l,P l x)=0
      rw [map_sub,map_sum,Finset.sum_eq_single j]
      · have hh := congrArg (fun f : Module.End F₂ V => f x) (hPP j)
        exact sub_eq_zero.mpr hh.symm
      · intro l _ hlj
        exact congrArg (fun f : Module.End F₂ V => f x) (hPQ j l hlj.symm)
      · simp
    exact ⟨⟨_,h0⟩,(sub_add_cancel _ _).symm⟩
  have hDsum (i : I) (x : V) (z : W₀) (hz : x=z.val+∑ j, P j x) :
      D i x = D i z.val + D i (P i x) := by
    have hs : ∑ j, D i (P j x) = D i (P i x) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        have ht := congrArg (fun f : Module.End F₂ (W j) =>
          (f ⟨P j x,⟨x,rfl⟩⟩).val) (hTrivial i j hji.symm)
        change T i (P j x)-P j x=0
        exact sub_eq_zero.mpr ht
      · simp
    calc
      D i x = D i z.val + ∑ j, D i (P j x) := by
        conv_lhs => rw [hz]
        rw [map_add,map_sum]
      _ = D i z.val + D i (P i x) := congrArg (D i z.val + ·) hs
  have hDsplit (i : I) : (D i).range = L i ⊔ (R i).map (W i).subtype := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨z,hz⟩ := hDec x
      rw [hDsum i x z hz]
      apply Submodule.add_mem_sup
      · exact ⟨(UR i-1) z,⟨z,rfl⟩,rfl⟩
      · let w : W i := ⟨P i x,⟨x,rfl⟩⟩
        exact ⟨(TR i i-1) w,⟨w,rfl⟩,rfl⟩
    · apply sup_le
      · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
        exact ⟨z.val,rfl⟩
      · rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
        exact ⟨w.val,rfl⟩
  by_cases hSome : ∃ g : G, finrank F₂ ((ρ g).toLinearMap-1).range = 1
  · exact Or.inl hSome
  apply Or.inr
  have hLd (i : I) : finrank F₂ (L₀ i)=1 := by
    have hLb := binary_invol_displacement_dim (hURc i) hW₀
    change finrank F₂ (L₀ i) ≤ 1 at hLb
    have hNe : L₀ i ≠ ⊥ := by
      intro he
      apply hSome
      refine ⟨B.t i,?_⟩
      change finrank F₂ (D i).range=1
      rw [hDsplit,show L i=⊥ by simp [L,he],bot_sup_eq,
        ← (Submodule.equivMapOfInjective (W i).subtype Subtype.val_injective (R i)).finrank_eq]
      exact hR i
    have hp := Submodule.one_le_finrank_iff.mpr hNe
    omega
  have hLker (i : I) : (UR i-1).ker=L₀ i := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq (binary_invol_displacement (hURc i))
    change finrank F₂ (L₀ i) = finrank F₂ ((UR i-1).ker)
    have he := LinearMap.finrank_range_add_finrank_ker (UR i-1)
    have hm := Submodule.finrank_mono (binary_invol_displacement (hURc i))
    have hLi := hLd i
    change finrank F₂ (L₀ i) ≤ _ at hm
    change finrank F₂ (L₀ i)+_=_ at he
    omega
  have hSame (i j : I) : L₀ i=L₀ j := by
    have hc : Commute (UR j) (UR i) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact end_comm_eval ((B.commute_t j i).map r) x.val
    have hInv : ∀ x ∈ L₀ i, UR j x ∈ L₀ i := by
      rintro _ ⟨x,rfl⟩
      exact ⟨UR j x,(end_comm_eval (hc.sub_right (Commute.one_right _)) x).symm⟩
    have he := binary_line_fixed (hLd i)
      (pow_eq_one_injective (by decide : 0 < 2) (restrict_pow_eq_one hInv 2 (hURc j)))
    apply Submodule.eq_of_le_of_finrank_eq _ ((hLd i).trans (hLd j).symm)
    intro x hx
    rw [←hLker]
    change UR j x-x=0
    exact sub_eq_zero.mpr (congrArg
      (fun f : Module.End F₂ (L₀ i) => (f ⟨x,hx⟩).val) he)
  have hIntrinsic (i : I) : L i=(D i).range ⊓ (P i).ker := by
    apply le_antisymm
    · intro x hx
      refine ⟨?_,?_⟩
      · rw [hDsplit]
        exact Submodule.mem_sup_left hx
      · obtain ⟨z,_,rfl⟩ := hx
        exact (Submodule.mem_iInf _).mp z.property i
    · rintro x ⟨⟨y,rfl⟩,hy⟩
      obtain ⟨z,hz⟩ := hDec y
      have hde : D i y = D i z.val + D i (P i y) := hDsum i y z hz
      have h0 : P i (D i z.val)=0 :=
        (Submodule.mem_iInf _).mp (W₀.sub_mem (hTW₀ i _ z.property) z.property) i
      have h1 : P i (D i (P i y))=D i (P i y) := by
        have hh : D i (P i y) ∈ W i :=
          (W i).sub_mem (hTW i i _ ⟨y,rfl⟩) ⟨y,rfl⟩
        obtain ⟨w,hw⟩ := hh
        rw [←hw]
        exact congrArg (fun f : Module.End F₂ V => f w) (hPP i)
      change P i (D i y)=0 at hy
      rw [hde,map_add,h0,zero_add,h1] at hy
      rw [hde,hy,add_zero]
      exact ⟨(UR i-1) z,⟨z,rfl⟩,rfl⟩
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice inferInstance
  refine ⟨L i₀,?_,?_⟩
  · rw [← (Submodule.equivMapOfInjective W₀.subtype Subtype.val_injective (L₀ i₀)).finrank_eq]
    exact hLd i₀
  have hOutside (i j : I) : ∃ l : I, l ≠ i ∧ l ≠ j := by
    have hlt : ({i,j} : Finset I).card < Fintype.card I := by
      by_cases e : i=j <;> simp [e] <;> omega
    have eh : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by simpa using hlt
    obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card eh
    exact ⟨l,fun e => hl (by simp [e]),fun e => hl (by simp [e])⟩
  let H : Subgroup G := {
    carrier := {g | (∀ x ∈ L i₀, r g x ∈ L i₀) ∧
      (∀ x ∈ L i₀, r g⁻¹ x ∈ L i₀)}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh
      refine ⟨fun x hx => ?_,fun x hx => ?_⟩
      · simpa only [map_mul,Module.End.mul_apply] using hg.1 _ (hh.1 _ hx)
      · simpa only [mul_inv_rev,map_mul,Module.End.mul_apply] using hh.2 _ (hg.2 _ hx)
    inv_mem' := by
      intro g hg
      exact ⟨hg.2,by simpa using hg.1⟩
  }
  have hStab (g : G) (i : I) (ha : Commute g (B.a i)) (ht : Commute g (B.t i)) :
      ∀ x ∈ L i₀, r g x ∈ L i₀ := by
    have he : L i₀=L i := by change (L₀ i₀).map _=(L₀ i).map _; rw [hSame i₀ i]
    have hD : Commute (r g) (D i) := (ht.map r).sub_right (Commute.one_right _)
    have hP : Commute (r g) (P i) := (ha.map r).add_right ((ha.map r).pow_right _)
    rw [he,hIntrinsic]
    rintro x ⟨⟨y,rfl⟩,hy⟩
    refine ⟨⟨r g y,(end_comm_eval hD y).symm⟩,?_⟩
    change P i (r g (D i y))=0
    rw [end_comm_eval hP.symm,show P i (D i y)=0 from hy,map_zero]
  have hH : H=⊤ := by
    rw [eq_top_iff,←B.sparse,Subgroup.closure_le]
    rintro g ⟨i,j,h⟩
    obtain ⟨l,hli,hlj⟩ := hOutside i j
    exact ⟨hStab g l (h l hli hlj).1 (h l hli hlj).2,
      hStab g⁻¹ l (h l hli hlj).1.inv_left (h l hli hlj).2.inv_left⟩
  intro g x hx
  have hg : g ∈ H := by rw [hH]; trivial
  exact hg.1 x hx

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
