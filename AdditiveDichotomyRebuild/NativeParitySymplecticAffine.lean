import AdditiveDichotomyRebuild.NativeParitySymplecticRefinements

/-! The split orthogonal subgroup fixes a point of the affine action. Its
orbit in the larger symplectic group injects into the singular refinements. -/
namespace AdditiveDichotomyRebuild.NativeParitySymplecticRefinements

open NativeBinaryGLCocycle NativeParityOrthogonalGraph QuadraticMap
open CFSG.ClassicalGroups.Orthogonal Function

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem hyperbolicOmega_le_orthogonal (d : ℕ) :
    hyperbolicOmega d ≤ hyperbolicOrthogonal d :=
  Subgroup.comap_mono (elementaryGroup_le_orthogonalGroup (splitForm d))

/-- An affine action whose linear subgroup contains the split orthogonal
group and preserves the polar form has a proper orbit. -/
theorem exists_nontransitive_affine_orbit {d : ℕ} (hd : 4 ≤ d)
    {Q : Subgroup (HyperbolicLinear d)} (hO : hyperbolicOrthogonal d ≤ Q)
    (hQ : ∀ (g : Q) x y, polar (hyperbolicForm d) (g.val x) (g.val y) =
      polar (hyperbolicForm d) x y)
    (c : Q → HyperbolicSpace d)
    (hc : ∀ x y, c (x*y) = c x + (x : HyperbolicLinear d) (c y)) :
    ∃ p : HyperbolicSpace d, ¬ ∀ x : HyperbolicSpace d, ∃ g : Q, g.val p + c g = x := by
  classical
  let O := hyperbolicOrthogonal d
  let i : O →* Q := Subgroup.inclusion hO
  have : ((hyperbolicOmega d).subgroupOf O).Normal :=
    omega_normal_of_le_orthogonal (by omega) (hyperbolicOmega_le_orthogonal d) le_rfl
  obtain ⟨p,hp,_⟩ := normal_omega_existsUnique_affine_fixed hd (hyperbolicOmega_le_orthogonal d)
    (c ∘ i) (by
      intro x y
      simpa only [Function.comp_apply, map_mul, i, Subgroup.coe_inclusion] using hc (i x) (i y))
  have hfix (g : O) : (i g).val p + c (i g) = p := by
    simpa only [i,Subgroup.coe_inclusion,Function.comp_apply] using hp g
  refine ⟨p,?_⟩
  intro hall
  choose r hr using hall
  let f (x : HyperbolicSpace d) := refinementDisplacement ((r x)⁻¹).val (hQ ((r x)⁻¹))
  have hinj : Injective f := by
    intro x y hxy
    have he (z : HyperbolicSpace d) :
        hyperbolicForm d (((r x)⁻¹).val z) = hyperbolicForm d (((r y)⁻¹).val z) := by
      rw [refinementDisplacement_spec ((r x)⁻¹).val (hQ ((r x)⁻¹)),
        refinementDisplacement_spec ((r y)⁻¹).val (hQ ((r y)⁻¹))]
      change _ + polar _ (f x) z = _ + polar _ (f y) z
      rw [hxy]
    have hmem : ((r y)⁻¹ * r x).val ∈ O := by
      apply (mem_hyperbolicOrthogonal_iff _).mpr
      intro z
      have hz := (he ((r x).val z)).symm
      change hyperbolicForm d (((r y).val).symm ((r x).val z)) =
        hyperbolicForm d (((r x).val).symm ((r x).val z)) at hz
      change hyperbolicForm d (((r y).val).symm ((r x).val z)) = hyperbolicForm d z
      simpa only [LinearEquiv.symm_apply_apply] using hz
    let g : O := ⟨((r y)⁻¹ * r x).val,hmem⟩
    have hprod : r y * i g = r x := by
      change r y * ((r y)⁻¹ * r x) = r x
      rw [mul_inv_cancel_left]
    have hact : (r y * i g).val p + c (r y * i g) =
        (r y).val ((i g).val p + c (i g)) + c (r y) := by
      simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, map_add, hc]
      abel
    calc
      x = (r x).val p + c (r x) := (hr x).symm
      _ = (r y).val ((i g).val p + c (i g)) + c (r y) := hprod ▸ hact
      _ = y := by rw [hfix, hr]
  obtain ⟨v,hv⟩ := exists_hyperbolicForm_one (by omega : 0 < d)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hinj v
  have hz : hyperbolicForm d (f x) = 0 :=
    refinementDisplacement_singular ((r x)⁻¹).val (hQ ((r x)⁻¹))
  exact zero_ne_one (hz.symm.trans ((congrArg (hyperbolicForm d) hx).trans hv))

end
end AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
