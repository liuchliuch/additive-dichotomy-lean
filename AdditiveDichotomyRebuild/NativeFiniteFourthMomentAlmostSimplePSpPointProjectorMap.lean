import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjection
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Intertwining

/-! Maschke's equivariant retraction of the kernel of a spanning
orbit map gives an idempotent on the finite point permutation space. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation
open scoped BigOperators MonoidAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {S X W : Type*} [Group S] [MulAction S X] [Fintype X] [DecidableEq X]
variable [AddCommGroup W] [Module ℂ W]

private def pointPerm : Representation ℂ S (X → ℂ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change f ((1 : S)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

private def pointOrbitLinear (L : X → W) : (X → ℂ) →ₗ[ℂ] W where
  toFun f := ∑ x, f x • L x
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem pointOrbitLinear_single (L : X → W) (x : X) :
    pointOrbitLinear L (Pi.single x 1) = L x := by
  classical
  change ∑ y, Pi.single (M := fun _ : X => ℂ) x 1 y • L y = L x
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

omit [Fintype X] in
private theorem pointPerm_single (g : S) (x : X) :
    (pointPerm (X := X) g) (Pi.single x 1) = Pi.single (g • x) 1 := by
  ext y
  change Pi.single (M := fun _ : X => ℂ) x 1 (g⁻¹ • y) = Pi.single (M := fun _ : X => ℂ) (g • x) 1 y
  have he : g⁻¹ • y = x ↔ y = g • x := by
    constructor
    · intro h
      rw [← h, smul_inv_smul]
    · rintro rfl
      exact inv_smul_smul _ _
  simp only [Pi.single_apply, he]

/-- A surjective intertwiner determines an equivariant projection with
the same kernel and range dimension equal to the target dimension. -/
theorem orbitMap_projection_with_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite S]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (τ : Representation ℂ S V) (σ : Representation ℂ S W)
    (f : IntertwiningMap τ σ) (hsurj : Function.Surjective f) :
    ∃ p : IntertwiningMap τ τ, IsIdempotentElem p.toLinearMap ∧
      (∀ z, f z = 0 → p z = 0) ∧
      finrank ℂ (LinearMap.range p.toLinearMap) = finrank ℂ W ∧
      ∀ g, LinearMap.trace ℂ V (τ g*p.toLinearMap)=LinearMap.trace ℂ W (σ g) := by
  classical
  let F := IntertwiningMap.equivLinearMapAsModule τ σ f
  let N : Submodule (MonoidAlgebra ℂ S) τ.asModule := F.ker
  have : NeZero (Nat.card S : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let i : N →ₗ[MonoidAlgebra ℂ S] τ.asModule := N.subtype
  have hi : i.ker = ⊥ := N.ker_subtype
  obtain ⟨q, hq⟩ := MonoidAlgebra.exists_leftInverse_of_injective (G := S) (k := ℂ)
    (V := N) (W := τ.asModule) i hi
  let p' := (IntertwiningMap.equivLinearMapAsModule τ τ).symm
    (LinearMap.id - N.subtype.comp q)
  let p := p'.toLinearMap
  have p_apply (z : V) :
      p z = z - τ.asModuleEquiv (q (τ.asModuleEquiv.symm z)).val := rfl
  have pkill (z : V) (hz : f z = 0) : p z = 0 := by
    let n : N := ⟨τ.asModuleEquiv.symm z, hz⟩
    have hn := LinearMap.congr_fun hq n
    change q (τ.asModuleEquiv.symm z) = n at hn
    rw [p_apply, hn]
    change z - (τ.asModuleEquiv (τ.asModuleEquiv.symm z)) = 0
    rw [LinearEquiv.apply_symm_apply, sub_self]
  have pcomp (z : V) : f (p z) = f z := by
    change f.toLinearMap (p z) = f z
    rw [p_apply, map_sub, show f.toLinearMap (τ.asModuleEquiv (q (τ.asModuleEquiv.symm z)).val) = 0 from
      (q (τ.asModuleEquiv.symm z)).property, sub_zero]
    rfl
  have hp : IsIdempotentElem p := by
    apply LinearMap.ext
    intro z
    change p (p z) = p z
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact pkill _ (by
      change f.toLinearMap (p z - z) = 0
      rw [map_sub, show f.toLinearMap (p z) = f.toLinearMap z from pcomp z, sub_self])
  let R := LinearMap.range p
  let fr : R →ₗ[ℂ] W := f.toLinearMap.comp R.subtype
  have hfr : Function.Bijective fr := by
    constructor
    · apply (LinearMap.ker_eq_bot (f := fr)).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply Subtype.ext
      have hx' : f x.val = 0 := hx
      have hpx : p x.val = x.val := ((LinearMap.isProj_range_iff_isIdempotentElem p).2 hp).map_id x.val x.property
      exact hpx.symm.trans (pkill _ hx')
    · intro y
      obtain ⟨z, hz⟩ := hsurj y
      exact ⟨⟨p z, ⟨z,rfl⟩⟩, (pcomp z).trans hz⟩
  let e := LinearEquiv.ofBijective fr hfr
  let j := R.subtype.comp e.symm.toLinearMap
  have hfj (w : W) : f (j w)=w := e.apply_symm_apply w
  have hpj (v : V) : p v=j (f v) := by
    have he : e ⟨p v,⟨v,rfl⟩⟩=f v := pcomp v
    have hEq : e.symm (f v)=⟨p v,⟨v,rfl⟩⟩ := by
      rw [←he,e.symm_apply_apply]
    exact (congrArg Subtype.val hEq).symm
  have htrace (g : S) : LinearMap.trace ℂ V (τ g*p)=LinearMap.trace ℂ W (σ g) := by
    have hLeft : τ g*p=((τ g).comp j).comp f.toLinearMap := by
      ext v
      change τ g (p v)=τ g (j (f v))
      rw [hpj]
    have hRight : f.toLinearMap.comp ((τ g).comp j)=σ g := by
      ext w
      change f (τ g (j w))=σ g w
      exact (Representation.IntertwiningMap.isIntertwining τ σ f g (j w)).trans
        (congrArg (σ g) (hfj w))
    rw [hLeft,LinearMap.trace_comp_comm',hRight]
  exact ⟨p',hp,pkill,e.finrank_eq,htrace⟩

/-- A surjective intertwiner determines an equivariant projection with
its kernel and the dimension of the target. -/
theorem orbitMap_projection {V : Type*} [AddCommGroup V] [Module ℂ V] [Finite S]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (τ : Representation ℂ S V) (σ : Representation ℂ S W)
    (f : IntertwiningMap τ σ) (hsurj : Function.Surjective f) :
    ∃ p : IntertwiningMap τ τ, IsIdempotentElem p.toLinearMap ∧
      (∀ z, f z = 0 → p z = 0) ∧
      finrank ℂ (LinearMap.range p.toLinearMap) = finrank ℂ W := by
  obtain ⟨p,hp,hkill,hdim,_⟩ := orbitMap_projection_with_trace τ σ f hsurj
  exact ⟨p,hp,hkill,hdim⟩

/-- The span and zero-sum conditions on actual vectors at the points
produce an invariant matrix whose trace is the dimension of that span. -/
theorem point_orbit_projection_with_trace [Finite S] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : X → W)
    (hL : ∀ g x, L (g • x) = σ g (L x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) (hsum : ∑ x, L x = 0) :
    ∃ P : Matrix X X ℂ, P * P = P ∧ P * rankThreeAllOnes X = 0 ∧
      P.trace = (finrank ℂ W : ℂ) ∧
      (∀ (g : S) (x y : X), P (g • x) (g • y) = P x y) ∧
      ∀ g : S, LinearMap.trace ℂ W (σ g)=∑ x, P (g⁻¹ • x) x := by
  classical
  let τ : Representation ℂ S (X → ℂ) := pointPerm
  let f : IntertwiningMap τ σ := (pointOrbitLinear L).intertwiningMap_of_isIntertwiningMap τ σ (by
    intro g z
    change ∑ x, z (g⁻¹ • x) • L x = σ g (∑ x, z x • L x)
    rw [map_sum]
    calc
      _ = ∑ x, z (g⁻¹ • (g • x)) • L (g • x) :=
        ((MulAction.toPerm g : Equiv.Perm X).bijective.sum_comp
          (fun x : X => z (g⁻¹ • x) • L x)).symm
      _ = _ := by simp only [inv_smul_smul, hL, map_smul])
  have hsurj : Function.Surjective f := by
    apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨Pi.single x 1, pointOrbitLinear_single L x⟩
  have hzero : f (1 : X → ℂ) = 0 := by
    change ∑ x, (1 : ℂ) • L x = 0
    simpa only [one_smul] using hsum
  obtain ⟨p', hp, pkill, hdim,htr⟩ := orbitMap_projection_with_trace τ σ f hsurj
  let p := p'.toLinearMap
  let P := LinearMap.toMatrix' p
  have hPl : Matrix.toLin' P = p := LinearEquiv.apply_symm_apply Matrix.toLin' p
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hPl]
    exact hp
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hPl, map_zero]
    apply LinearMap.ext
    intro z
    change p (Matrix.toLin' (rankThreeAllOnes X) z) = 0
    have hJ : Matrix.toLin' (rankThreeAllOnes X) z = (∑ x, z x) • (1 : X → ℂ) := by
      ext i
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, rankThreeAllOnes]
    rw [hJ, map_smul, show p 1 = 0 from pkill _ hzero, smul_zero]
  · rw [← Matrix.trace_toLin'_eq, hPl, ((LinearMap.isProj_range_iff_isIdempotentElem p).2 hp).trace, hdim]
  · intro g x y
    have hP (i j : X) : P i j = p (Pi.single j 1) i := LinearMap.toMatrix'_apply p i j
    rw [hP, hP, ← pointPerm_single g y]
    have he := Representation.IntertwiningMap.isIntertwining τ τ p' g (Pi.single y 1)
    change p (pointPerm g (Pi.single y 1)) = pointPerm g (p (Pi.single y 1)) at he
    rw [he]
    change p (Pi.single y 1) (g⁻¹ • (g • x)) = _
    rw [inv_smul_smul]
  · intro g
    let M := LinearMap.toMatrix' (τ g*p)
    have hM : Matrix.toLin' M=τ g*p := LinearEquiv.apply_symm_apply Matrix.toLin' _
    rw [←htr g,←hM,Matrix.trace_toLin'_eq]
    apply Finset.sum_congr rfl
    intro x _
    change M x x=P (g⁻¹ • x) x
    rw [show M x x=(τ g*p) (Pi.single x 1) x from LinearMap.toMatrix'_apply _ _ _,
      show P (g⁻¹ • x) x=p (Pi.single x 1) (g⁻¹ • x) from LinearMap.toMatrix'_apply _ _ _]
    rfl

/-- The span and zero-sum conditions produce the invariant point projection. -/
theorem point_orbit_projection [Finite S] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : X → W)
    (hL : ∀ g x, L (g • x) = σ g (L x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) (hsum : ∑ x, L x = 0) :
    ∃ P : Matrix X X ℂ, P * P = P ∧ P * rankThreeAllOnes X = 0 ∧
      P.trace = (finrank ℂ W : ℂ) ∧
      ∀ (g : S) (x y : X), P (g • x) (g • y) = P x y := by
  obtain ⟨P,hP,hJ,ht,hi,_⟩ := point_orbit_projection_with_trace σ L hL hspan hsum
  exact ⟨P,hP,hJ,ht,hi⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
