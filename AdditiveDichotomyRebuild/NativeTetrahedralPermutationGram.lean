import AdditiveDichotomyRebuild.NativeTetrahedralSpectatorTransvection
import AdditiveDichotomyRebuild.NativeTetrahedralAdjacentWireBasis
import AdditiveDichotomyRebuild.NativeTetrahedralOddHermitianFrame

/-! The projected adjacent physical swaps identify the natural unitary
module with the literal coordinate sum-zero module. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open Module NativePauliRankThreeCore CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F V : Type} [Field F] [Finite F] [CharP F 2]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem norm_nonzero (hF : Nat.card F = 4) {c : F} (hc : c ≠ 0) :
    sigmaFour F c * c = 1 := by
  letI := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
  rw [sigmaFour, unitaryInvolution_apply, pow_one, ← pow_succ]
  simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one c hc

private theorem transvection_commute_iff
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm)
    (s t : V ≃ₗ[F] V) (u v : V) (hv : v ≠ 0) (hvv : B v v = 0)
    (hs : ∀ x, s x = x + B u x • u) (ht : ∀ x, t x = x + B v x • v) :
    Commute s t ↔ B u v = 0 := by
  constructor
  · intro h
    have hfix : t v = v := by rw [ht,hvv,zero_smul,add_zero]
    have he : t (s v) = s v := calc
      t (s v) = s (t v) := congrArg (fun f : V ≃ₗ[F] V => f v) h.symm.eq
      _ = s v := by rw [hfix]
    have hz : B v (s v) • v = 0 := by
      rw [ht] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
    have hz₀ := (smul_eq_zero.mp hz).resolve_right hv
    rw [hs,map_add,map_smul,hvv,zero_add,smul_eq_mul] at hz₀
    rcases mul_eq_zero.mp hz₀ with h₀ | h₀
    · exact h₀
    · exact hB.eq_iff.mpr h₀
  · intro huv
    have hvu := hB.eq_iff.mp huv
    change s*t=t*s
    apply LinearEquiv.ext
    intro x
    change s (t x) = t (s x)
    have hst : B u (t x) = B u x := by rw [ht,map_add,map_smul,huv,smul_zero,add_zero]
    have hts : B v (s x) = B v x := by rw [hs,map_add,map_smul,hvu,smul_zero,add_zero]
    calc
      s (t x) = (x+B v x • v)+B u x • u := by
        calc
          s (t x) = t x+B u (t x) • u := hs _
          _ = _ := by rw [hst,ht]
      _ = (x+B u x • u)+B v x • v := by abel
      _ = t (s x) := by
        symm
        calc
          t (s x) = s x+B v (s x) • v := ht _
          _ = _ := by rw [hts,hs]

/-- The two indices of an adjacent physical wire swap. -/
def adjacentPermutation {r : ℕ} (i : Fin r) : Equiv.Perm (Fin (r+1)) :=
  Equiv.swap i.castSucc i.succ

private theorem adjacentPermutation_not_commute {r : ℕ} {i j : Fin r}
    (h : i.val+1=j.val) : ¬ Commute (adjacentPermutation i) (adjacentPermutation j) := by
  intro hc
  have hm : i.succ=j.castSucc := Fin.ext h
  have h₁ : i.castSucc≠j.castSucc := fun he => by
    have := congrArg Fin.val he
    simp only [Fin.val_castSucc] at this
    omega
  have h₂ : i.castSucc≠j.succ := fun he => by
    have := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_succ] at this
    omega
  have he : i.succ=j.succ := by
    have hp := congrArg (fun p : Equiv.Perm (Fin (r+1)) => p i.castSucc) hc.eq
    simpa only [adjacentPermutation,Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_left,hm] using hp
  have := congrArg Fin.val he
  simp only [Fin.val_succ] at this
  omega

private theorem adjacentPermutation_commute_of_far {r : ℕ} {i j : Fin r}
    (hne : i ≠ j) (hij : i.val+1≠j.val) (hji : j.val+1≠i.val) :
    Commute (adjacentPermutation i) (adjacentPermutation j) := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  have h₁ : i.castSucc≠j.castSucc := fun h => hne (Fin.castSucc_injective r h)
  have h₂ : i.castSucc≠j.succ := fun h => hji (congrArg Fin.val h).symm
  have h₃ : i.succ≠j.castSucc := fun h => hij (congrArg Fin.val h)
  have h₄ : i.succ≠j.succ := fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
  rcases eq_or_ne x i.castSucc with rfl | ha
  · exact Or.inr (Equiv.swap_apply_of_ne_of_ne h₁ h₂)
  rcases eq_or_ne x i.succ with rfl | hb
  · exact Or.inr (Equiv.swap_apply_of_ne_of_ne h₃ h₄)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne ha hb)

private def scalePath (σ : F ≃+* F) (a : ℕ → F) : ℕ → F
  | 0 => 1
  | k+1 => (σ (scalePath σ a k)*a k)⁻¹

private theorem scalePath_ne_zero (σ : F ≃+* F) (a : ℕ → F)
    (ha : ∀ k, a k ≠ 0) (k : ℕ) : scalePath σ a k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    exact inv_ne_zero (mul_ne_zero (fun he => ih (σ.injective (he.trans (map_zero σ).symm))) (ha k))

/-- Neighboring projected swaps have nonorthogonal roots, while distant
projected swaps have orthogonal roots. Normalize along the path. -/
theorem exists_normalized_adjacent_transvection_roots {r : ℕ}
    (hF : Nat.card F = 4) (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm)
    (π : Equiv.Perm (Fin (r+1)) →* (V ≃ₗ[F] V)) (hπ : Function.Injective π)
    (hRoots : ∀ i : Fin r, ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧
      ∀ x, π (adjacentPermutation i) x = x+B v x • v) :
    ∃ v : Fin r → V,
      (∀ i j, B (v i) (v j) = if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0) ∧
      ∀ i x, π (adjacentPermutation i) x = x+B (v i) x • v i := by
  classical
  choose u hu huIso huApply using hRoots
  have hNear (i j : Fin r) (hij : i.val+1=j.val) : B (u i) (u j) ≠ 0 := by
    intro h
    have hc := (transvection_commute_iff B hB _ _ _ _ (hu j) (huIso j)
      (huApply i) (huApply j)).mpr h
    apply adjacentPermutation_not_commute hij
    exact hπ (by simpa only [map_mul] using hc.eq)
  have hFar (i j : Fin r) (hij : i.val+1≠j.val) (hji : j.val+1≠i.val) :
      B (u i) (u j) = 0 := by
    rcases eq_or_ne i j with rfl | h
    · exact huIso i
    exact (transvection_commute_iff B hB _ _ _ _ (hu j) (huIso j)
      (huApply i) (huApply j)).mp ((adjacentPermutation_commute_of_far h hij hji).map π)
  let a (k : ℕ) : F :=
    if hk : k+1<r then B (u ⟨k,by omega⟩) (u ⟨k+1,hk⟩) else 1
  have ha (k : ℕ) : a k ≠ 0 := by
    unfold a
    split
    · exact hNear _ _ rfl
    · exact one_ne_zero
  let c := scalePath (sigmaFour F) a
  let v (i : Fin r) := c i.val • u i
  have hScale (i j : Fin r) :
      B (v i) (v j) = (sigmaFour F (c i.val) * B (u i) (u j)) * c j.val := by
    simp only [v,LinearMap.map_smulₛₗ₂,map_smul,smul_eq_mul,
      RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom]
    ring
  have hGramNear (i j : Fin r) (hij : i.val+1=j.val) : B (v i) (v j) = 1 := by
    have haj : a i.val = B (u i) (u j) := by
      have hlt : i.val+1<r := hij ▸ j.isLt
      have hcast : (⟨i.val+1,hlt⟩ : Fin r)=j := Fin.ext hij
      simp only [a,dif_pos hlt,hcast]
    have hc : c j.val = (sigmaFour F (c i.val)*a i.val)⁻¹ := by
      rw [←hij]
      rfl
    rw [hScale,←haj,hc,mul_inv_cancel₀]
    exact mul_ne_zero (by
      intro he
      exact scalePath_ne_zero _ _ ha _ ((sigmaFour F).injective (he.trans (map_zero _).symm))) (ha _)
  refine ⟨v,?_ ,?_⟩
  · intro i j
    by_cases hij : i.val+1=j.val
    · simp [if_pos (Or.inl hij),hGramNear i j hij]
    by_cases hji : j.val+1=i.val
    · rw [if_pos (Or.inr hji),←hB.eq (v j) (v i),hGramNear j i hji,map_one]
    · rw [if_neg (not_or.mpr ⟨hij,hji⟩),hScale,hFar i j hij hji,mul_zero,zero_mul]
  · intro i x
    rw [huApply]
    simp only [v,LinearMap.map_smulₛₗ₂,smul_eq_mul,smul_smul,
      RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom]
    have hNorm : sigmaFour F (c i.val) * c i.val = 1 :=
      norm_nonzero hF (scalePath_ne_zero (sigmaFour F) a ha i.val)
    rw [mul_right_comm (sigmaFour F (c i.val)) (B (u i) x) (c i.val),hNorm,one_mul]

/-- Standard Hermitian form on the sum-zero module in physical wire
coordinates. -/
def wireSumZeroHermitian (r : ℕ) :
    supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ →ₛₗ[(sigmaFour F).toRingHom]
      supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ →ₗ[F] F where
  toFun x :=
    { toFun := fun y => hermitianDot (sigmaFour F) x.val y.val
      map_add' y z := by
        change hermitianDot _ x.val (y.val+z.val)=_
        simp [hermitianDot,mul_add,Finset.sum_add_distrib]
      map_smul' c y := by
        change hermitianDot _ x.val (c • y.val) = c * hermitianDot _ x.val y.val
        simp only [hermitianDot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change hermitianDot _ (x.val+y.val) z.val = _
    simp [hermitianDot,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change hermitianDot _ (c • x.val) z.val = sigmaFour F c * hermitianDot _ x.val z.val
    simp [hermitianDot,Finset.mul_sum,mul_assoc,smul_eq_mul]

private theorem wireSumZeroHermitian_separatingLeft {r : ℕ} (hodd : Odd (r+1)) :
    (wireSumZeroHermitian (F:=F) r).SeparatingLeft := by
  intro x hx
  apply Subtype.ext
  have hOdd : Odd (Fintype.card (Fin (r+1))) := by simpa using hodd
  apply hermitian_sumZero_nondegenerate (sigmaFour F).symm hOdd x.val x.property.1
  intro y hy
  have hy' : y ∈ supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ := by
    exact ⟨hy,by simp⟩
  have h := hx ⟨y,hy'⟩
  change (∑ i, sigmaFour F (x.val i)*y i)=0 at h
  apply (sigmaFour F).injective
  rw [map_zero,map_sum]
  simpa only [map_mul,RingEquiv.apply_symm_apply] using h

private theorem wireDot_root {r : ℕ} (a b : Fin (r+1)) (x : Fin (r+1) → F) :
    hermitianDot (sigmaFour F) (wireRoot a b) x = x a+x b := by
  have hs (j : Fin (r+1)) :
      (∑ i, sigmaFour F ((Pi.single j 1 : Fin (r+1) → F) i)*x i) = x j := by
    simp [Pi.single_apply,apply_ite,Finset.sum_ite_eq']
  rw [hermitianDot]
  simp only [wireRoot,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,hs]

private theorem wireSumZeroHermitian_adjacent_gram {r : ℕ} (i j : Fin r) :
    wireSumZeroHermitian (F:=F) r (adjacentWireBasis F r i) (adjacentWireBasis F r j) =
      if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0 := by
  change hermitianDot (sigmaFour F) (adjacentWireBasis F r i).val (adjacentWireBasis F r j).val = _
  rw [adjacentWireBasis_val,adjacentWireBasis_val,wireDot_root]
  have hc : (i.castSucc : Fin (r+1)) = j.castSucc ↔ i=j :=
    ⟨fun h => Fin.castSucc_injective r h,congrArg Fin.castSucc⟩
  have hs : (i.succ : Fin (r+1)) = j.succ ↔ i=j :=
    ⟨fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)),congrArg Fin.succ⟩
  have hL : (i.castSucc : Fin (r+1)) = j.succ ↔ j.val+1=i.val :=
    ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩
  have hR : (i.succ : Fin (r+1)) = j.castSucc ↔ i.val+1=j.val :=
    ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  simp only [wireRoot,Pi.add_apply,Pi.single_apply,hc,hs,hL,hR]
  by_cases hij : i=j
  · subst j
    have hn : i.val+1≠i.val := by omega
    simp [hn,CharTwo.add_self_eq_zero]
  by_cases hL' : j.val+1=i.val
  · have hR' : i.val+1≠j.val := by omega
    simp [hij,hL',hR']
  by_cases hR' : i.val+1=j.val
  · simp [hij,hL',hR']
  · simp [hij,hL',hR']

/-- A wire permutation acts on the standard natural module by inverse
relabeling of the coordinates. -/
def wirePermutationNatural (r : ℕ) :
    Equiv.Perm (Fin (r+1)) →*
      (supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ ≃ₗ[F]
        supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ) := by
  let action (p : Equiv.Perm (Fin (r+1)))
      (x : supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ) :
      supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ :=
    ⟨fun i => x.val (p⁻¹ i),by
      refine ⟨?_, by simp⟩
      change (∑ i, x.val (p⁻¹ i))=0
      exact (Equiv.sum_comp (p⁻¹) x.val).trans x.property.1⟩
  exact
    { toFun := fun p =>
        { toFun := action p
          invFun := action p⁻¹
          left_inv := fun x => by apply Subtype.ext; funext i; simp [action]
          right_inv := fun x => by apply Subtype.ext; funext i; simp [action]
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl }
      map_one' := by
        apply LinearEquiv.ext
        intro x
        apply Subtype.ext
        funext i
        rfl
      map_mul' := fun p q => by
        apply LinearEquiv.ext
        intro x
        apply Subtype.ext
        funext i
        change x.val ((p*q)⁻¹ i)=x.val (q⁻¹ (p⁻¹ i))
        rw [mul_inv_rev,Equiv.Perm.mul_apply] }

@[simp] theorem wirePermutationNatural_apply {r : ℕ} (p : Equiv.Perm (Fin (r+1)))
    (x : supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ) (i : Fin (r+1)) :
    (wirePermutationNatural r p x).val i = x.val (p⁻¹ i) := rfl

theorem wirePermutationNatural_adjacent {r : ℕ} (i : Fin r)
    (x : supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ) :
    wirePermutationNatural r (adjacentPermutation i) x =
      x + wireSumZeroHermitian r (adjacentWireBasis F r i) x • adjacentWireBasis F r i := by
  apply Subtype.ext
  have hne : (i.castSucc : Fin (r+1))≠i.succ := fun h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at hv
    omega
  have hv : (wirePermutationNatural r (adjacentPermutation i) x).val =
      fun k => x.val (Equiv.swap i.castSucc i.succ k) := by
    funext k
    simp [adjacentPermutation]
  rw [hv,wireSwap_root_formula hne]
  change _ = x.val + hermitianDot (sigmaFour F) (adjacentWireBasis F r i).val x.val •
    (adjacentWireBasis F r i).val
  rw [adjacentWireBasis_val,wireDot_root]

/-- The Gram identification intertwines every projected physical wire
permutation with its literal action on the standard natural labels. -/
theorem exists_wire_sum_zero_permutation_isometry {r : ℕ}
    (hF : Nat.card F = 4) (hOdd : Odd (r+1)) (hd : finrank F V = r)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm)
    (π : Equiv.Perm (Fin (r+1)) →* (V ≃ₗ[F] V)) (hπ : Function.Injective π)
    (hRoots : ∀ i : Fin r, ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧
      ∀ x, π (adjacentPermutation i) x = x+B v x • v) :
    ∃ E : supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ ≃ₗ[F] V,
      (∀ x y, B (E x) (E y) = wireSumZeroHermitian r x y) ∧
      ∀ p x, π p (E x)=E (wirePermutationNatural r p x) := by
  classical
  obtain ⟨v,hGram,hAct⟩ := exists_normalized_adjacent_transvection_roots hF B hB π hπ hRoots
  let W := supportedSumZero (F:=F) (I:=Fin (r+1)) Finset.univ
  let b : Basis (Fin r) F W := adjacentWireBasis F r
  let f : W →ₗ[F] V := b.constr F v
  have hf (i : Fin r) : f (b i) = v i := b.constr_basis F v i
  have hGram' (i j : Fin r) : B (f (b i)) (f (b j)) = wireSumZeroHermitian r (b i) (b j) := by
    rw [hf,hf,hGram]
    exact (wireSumZeroHermitian_adjacent_gram i j).symm
  have hCol (i : Fin r) :
      (B (f (b i))).comp f = wireSumZeroHermitian r (b i) := b.ext (hGram' i)
  have hPair (x y : W) : B (f x) (f y)=wireSumZeroHermitian r x y := by
    let b₁ : W →ₛₗ[(sigmaFour F).toRingHom] F := (B.flip (f y)).comp f
    let b₂ : W →ₛₗ[(sigmaFour F).toRingHom] F := (wireSumZeroHermitian r).flip y
    have he : b₁=b₂ := b.ext fun i => DFunLike.congr_fun (hCol i) y
    exact DFunLike.congr_fun he x
  have hfi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply wireSumZeroHermitian_separatingLeft hOdd
    intro y
    rw [←hPair,hx,map_zero,LinearMap.zero_apply]
  have hDim : finrank F W = finrank F V := by
    rw [hd]
    simpa using Module.finrank_eq_card_basis b
  let E := LinearEquiv.ofInjectiveOfFinrankEq f hfi hDim
  refine ⟨E,hPair,?_⟩
  have hGen (i : Fin r) (x : W) :
      π (adjacentPermutation i) (E x)=E (wirePermutationNatural r (adjacentPermutation i) x) := by
    rw [hAct,wirePermutationNatural_adjacent,map_add,map_smul]
    change _ + B (v i) (f x) • v i = _ + wireSumZeroHermitian r (b i) x • f (b i)
    rw [←hf i,hPair]
  intro p
  have hMem : p ∈ Submonoid.closure (Set.range (adjacentPermutation (r:=r))) := by
    rw [show Submonoid.closure (Set.range (adjacentPermutation (r:=r))) = ⊤ from
      Equiv.Perm.mclosure_swap_castSucc_succ r]
    trivial
  induction hMem using Submonoid.closure_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    exact hGen i
  | one => intro x; simp only [map_one]; rfl
  | mul p q _ _ hp hq =>
    intro x
    rw [map_mul,map_mul]
    change π p (π q (E x))=E (wirePermutationNatural r p (wirePermutationNatural r q x))
    rw [hq,hp]


/-- At a rank coprime to three, any binary Hermitian coordinate change
can be multiplied by a unit scalar to have determinant one. -/
theorem exists_determinant_one_rescale_of_hermitian
    (hF : Nat.card F = 4) (hc : Nat.Coprime (finrank F V) 3)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F)
    (E : V ≃ₗ[F] V) (hE : ∀ x y, B (E x) (E y) = B x y) :
    ∃ c : F, c ≠ 0 ∧ LinearMap.det (c • E.toLinearMap) = 1 ∧
       ∀ x y, B (c • E x) (c • E y) = B x y := by
  classical
  letI := Fintype.ofFinite F
  let d := LinearEquiv.det E
  have hcard : Fintype.card F = 4 := Nat.card_eq_fintype_card.symm.trans hF
  have hOrder : orderOf d⁻¹ ∣ 3 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    have hh := FiniteField.pow_card_sub_one_eq_one (↑(d⁻¹) : F) (Units.ne_zero _)
    simpa only [hcard,Units.val_pow_eq_pow_val,Units.val_one] using hh
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (x:=d⁻¹) (hc.of_dvd_right hOrder)
  let c := (↑((d⁻¹)^m) : F)
  have hc₀ : c ≠ 0 := Units.ne_zero _
  have hp : ((d⁻¹)^m)^(finrank F V)=d⁻¹ := by
    rw [pow_right_comm]
    exact hm
  refine ⟨c,hc₀,?_,fun x y => ?_⟩
  · rw [LinearMap.det_smul,←LinearEquiv.coe_det E]
    exact congrArg Units.val (show ((d⁻¹)^m)^(finrank F V)*d=1 by rw [hp,inv_mul_cancel])
  · simp only [LinearMap.map_smulₛₗ₂,map_smul,smul_eq_mul]
    have hnorm := norm_nonzero hF hc₀
    calc
      _ = (sigmaFour F c*c)*B (E x) (E y) := by
        simp only [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom]
        ring
      _ = _ := by rw [hnorm,one_mul,hE]

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
