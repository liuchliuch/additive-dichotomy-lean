import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjectorMap

/-! A signed projective-point orbit produces an equivariant idempotent
whose trace is its spanning dimension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {S X W : Type*} [Group S] [MulAction S X] [Fintype X] [DecidableEq X]
variable [AddCommGroup W] [Module ℂ W]

private def signedPointPerm (c : S → X → ℂ) (hc1 : ∀ x, c 1 x = 1)
    (hc : ∀ g h x, c (g*h) x = c g (h • x) * c h x) :
    Representation ℂ S (X → ℂ) where
  toFun g :=
    { toFun := fun f x => c g (g⁻¹ • x) * f (g⁻¹ • x)
      map_add' := fun f h => by
        ext x
        change _ * (f _ + h _) = _ * f _ + _ * h _
        rw [mul_add]
      map_smul' := fun a f => by
        ext x
        change _ * (a * f _) = a * (_ * f _)
        ring }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change c 1 ((1 : S)⁻¹ • x) * f ((1 : S)⁻¹ • x) = f x
    rw [inv_one, one_smul, hc1, one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    change c (g*h) ((g*h)⁻¹ • x) * f ((g*h)⁻¹ • x) =
      c g (g⁻¹ • x) * (c h (h⁻¹ • (g⁻¹ • x)) * f (h⁻¹ • (g⁻¹ • x)))
    rw [mul_inv_rev, mul_smul, hc, smul_inv_smul, mul_assoc]

omit [Fintype X] in
private theorem signedPointPerm_single (c : S → X → ℂ) (hc1 hc) (g : S) (x : X) :
    signedPointPerm c hc1 hc g (Pi.single x 1) = c g x • Pi.single (g • x) 1 := by
  ext y
  change c g (g⁻¹ • y) * Pi.single (M := fun _ : X => ℂ) x 1 (g⁻¹ • y) =
    c g x * Pi.single (M := fun _ : X => ℂ) (g • x) 1 y
  by_cases h : y = g • x
  · subst y
    simp
  · have h' : g⁻¹ • y ≠ x := fun e => h (by rw [← e, smul_inv_smul])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Maschke's projection for a scalar-weighted orbit, with its
entry transformation and exact rank. -/
theorem weighted_point_orbit_projection_with_trace [Finite S] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : X → W) (c : S → X → ℂ)
    (hc1 : ∀ x, c 1 x = 1) (hc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (hc2 : ∀ g x, c g x ≠ 0)
    (hL : ∀ g x, σ g (L x) = c g x • L (g • x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) :
    ∃ P : Matrix X X ℂ, P * P = P ∧ P.trace = (finrank ℂ W : ℂ) ∧
      (∀ (g : S) (x y : X), P (g • x) (g • y) = (c g x * (c g y)⁻¹) * P x y) ∧
      ∀ g : S, LinearMap.trace ℂ W (σ g) = ∑ x, c g (g⁻¹ • x) * P (g⁻¹ • x) x := by
  let τ := signedPointPerm c hc1 hc
  let l : (X → ℂ) →ₗ[ℂ] W :=
    { toFun f := ∑ x, f x • L x
      map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' a f := by
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum, RingHom.id_apply] }
  let f : IntertwiningMap τ σ := l.intertwiningMap_of_isIntertwiningMap τ σ (by
    intro g z
    change ∑ x, (c g (g⁻¹ • x) * z (g⁻¹ • x)) • L x = σ g (∑ x, z x • L x)
    rw [map_sum]
    calc
      _ = ∑ x, (c g (g⁻¹ • (g • x)) * z (g⁻¹ • (g • x))) • L (g • x) :=
        ((MulAction.toPerm g : Equiv.Perm X).bijective.sum_comp
          (fun x : X => (c g (g⁻¹ • x) * z (g⁻¹ • x)) • L x)).symm
      _ = _ := by
        simp only [inv_mul_cancel, one_smul, map_smul, hL, smul_smul, mul_comm (c g _) (z _)])
  have hsurj : Function.Surjective f := by
    apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single x 1, ?_⟩
    change ∑ y, Pi.single (M := fun _ : X => ℂ) x 1 y • L y = L x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · simp
  obtain ⟨p', hp, _, hdim, hTrace⟩ := orbitMap_projection_with_trace τ σ f hsurj
  let p := p'.toLinearMap
  let P := LinearMap.toMatrix' p
  have hPl : Matrix.toLin' P = p := LinearEquiv.apply_symm_apply Matrix.toLin' p
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hPl]
    exact hp
  · rw [← Matrix.trace_toLin'_eq, hPl,
      ((LinearMap.isProj_range_iff_isIdempotentElem p).2 hp).trace, hdim]
  · intro g x y
    have hP (i j : X) : P i j = p (Pi.single j 1) i := LinearMap.toMatrix'_apply p i j
    have he := Representation.IntertwiningMap.isIntertwining τ τ p' g (Pi.single y 1)
    change p (signedPointPerm c hc1 hc g (Pi.single y 1)) =
      signedPointPerm c hc1 hc g (p (Pi.single y 1)) at he
    rw [signedPointPerm_single, map_smul] at he
    have he' := congrFun he (g • x)
    change c g y * P (g • x) (g • y) =
      c g (g⁻¹ • (g • x)) * p (Pi.single y 1) (g⁻¹ • (g • x)) at he'
    rw [inv_smul_smul, ← hP] at he'
    calc
      P (g • x) (g • y) = (c g y)⁻¹ * (c g y * P (g • x) (g • y)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hc2 g y), one_mul]
      _ = (c g x * (c g y)⁻¹) * P x y := by rw [he']; ring
  · intro g
    let M := LinearMap.toMatrix' (τ g*p)
    have hM : Matrix.toLin' M=τ g*p := LinearEquiv.apply_symm_apply Matrix.toLin' _
    rw [← hTrace g,← hM,Matrix.trace_toLin'_eq]
    apply Finset.sum_congr rfl
    intro x _
    change M x x=c g (g⁻¹ • x)*P (g⁻¹ • x) x
    rw [show M x x=(τ g*p) (Pi.single x 1) x from LinearMap.toMatrix'_apply _ _ _,
      show P (g⁻¹ • x) x=p (Pi.single x 1) (g⁻¹ • x) from LinearMap.toMatrix'_apply _ _ _]
    rfl

theorem weighted_point_orbit_projection [Finite S] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : X → W) (c : S → X → ℂ)
    (hc1 : ∀ x, c 1 x = 1) (hc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (hc2 : ∀ g x, c g x ≠ 0)
    (hL : ∀ g x, σ g (L x) = c g x • L (g • x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) :
    ∃ P : Matrix X X ℂ, P * P = P ∧ P.trace = (finrank ℂ W : ℂ) ∧
      ∀ (g : S) (x y : X), P (g • x) (g • y) = (c g x * (c g y)⁻¹) * P x y := by
  obtain ⟨P,hPP,htr,hcov,_⟩ := weighted_point_orbit_projection_with_trace σ L c hc1 hc hc2 hL hspan
  exact ⟨P,hPP,htr,hcov⟩

/-- Maschke's projection for a genuinely signed orbit, with its signed
entry transformation and exact rank. -/
theorem signed_point_orbit_projection [Finite S] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : X → W) (c : S → X → ℂ)
    (hc1 : ∀ x, c 1 x = 1) (hc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (hc2 : ∀ g x, c g x * c g x = 1)
    (hL : ∀ g x, σ g (L x) = c g x • L (g • x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) :
    ∃ P : Matrix X X ℂ, P * P = P ∧ P.trace = (finrank ℂ W : ℂ) ∧
      ∀ (g : S) (x y : X), P (g • x) (g • y) = (c g x * c g y) * P x y := by
  have hn (g : S) (x : X) : c g x ≠ 0 := by
    intro h
    simpa [h] using hc2 g x
  obtain ⟨P,hP,htr,hcov⟩ := weighted_point_orbit_projection σ L c hc1 hc hn hL hspan
  refine ⟨P,hP,htr,?_⟩
  intro g x y
  simpa only [inv_eq_of_mul_eq_one_left (hc2 g y)] using hcov g x y

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
