import AdditiveDichotomyRebuild.FiniteMomentCommutant

/-! Commutant dimension of the doubled actual Weil representation.
Each of the four intertwining blocks has the original commutant dimension. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open Representation FiniteMomentCommutant

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def endCongr {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : Representation.Equiv ρ τ) : IntertwiningMap ρ ρ ≃ₗ[ℂ] IntertwiningMap τ τ where
  toFun f := e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  invFun f := e.symm.toIntertwiningMap.comp (f.comp e.toIntertwiningMap)
  left_inv f := by ext v; simp
  right_inv f := by ext v; simp
  map_add' f h := by ext v; exact map_add e _ _
  map_smul' z f := by ext v; exact map_smul e _ _

private def doubledBlocks (ρ : Representation ℂ G V) :
    IntertwiningMap (ρ.prod ρ) (ρ.prod ρ) ≃ₗ[ℂ]
      (IntertwiningMap ρ ρ × IntertwiningMap ρ ρ) ×
      (IntertwiningMap ρ ρ × IntertwiningMap ρ ρ) where
  toFun f :=
    let fst := IntertwiningMap.fst ℂ ρ ρ
    let snd := IntertwiningMap.snd ℂ ρ ρ
    let inl := IntertwiningMap.inl ℂ ρ ρ
    let inr := IntertwiningMap.inr ℂ ρ ρ
    ((fst.comp (f.comp inl), fst.comp (f.comp inr)),
      (snd.comp (f.comp inl), snd.comp (f.comp inr)))
  invFun F :=
    let fst := IntertwiningMap.fst ℂ ρ ρ
    let snd := IntertwiningMap.snd ℂ ρ ρ
    IntertwiningMap.prod (F.1.1.comp fst + F.1.2.comp snd)
      (F.2.1.comp fst + F.2.2.comp snd)
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change f (x,0) + f (0,y) = f (x,y)
    simpa using (map_add f (x,0) (0,y)).symm
  right_inv F := by
    rcases F with ⟨⟨a,b⟩,⟨c,d⟩⟩
    apply Prod.ext <;> apply Prod.ext <;> ext x
    · change a x + b 0 = a x
      simp
    · change a 0 + b x = b x
      simp
    · change c x + d 0 = c x
      simp
    · change c 0 + d x = d x
      simp
  map_add' f h := rfl
  map_smul' z f := rfl

/-- Ordinary equivalence transports the commutant as a linear space. -/
theorem commutant_finrank_eq_of_equiv (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (e : Representation.Equiv ρ τ) :
    Module.finrank ℂ (commutant ρ)=Module.finrank ℂ (commutant τ) := by
  change Module.finrank ℂ (ρ.linHom ρ).invariants = Module.finrank ℂ (τ.linHom τ).invariants
  rw [(invariantsEquivIntertwiningMap ρ ρ).finrank_eq,(endCongr e).finrank_eq,
    (invariantsEquivIntertwiningMap τ τ).finrank_eq]

theorem commutant_finrank_of_doubled [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (e : Representation.Equiv τ (ρ.prod ρ)) :
    Module.finrank ℂ (commutant τ) = 4 * Module.finrank ℂ (commutant ρ) := by
  change Module.finrank ℂ (τ.linHom τ).invariants =
    4 * Module.finrank ℂ (ρ.linHom ρ).invariants
  rw [(invariantsEquivIntertwiningMap τ τ).finrank_eq,
    (endCongr e).finrank_eq, (doubledBlocks ρ).finrank_eq,
    (invariantsEquivIntertwiningMap ρ ρ).finrank_eq]
  simp only [Module.finrank_prod]
  omega

/-- The canonical odd-width action has commutant dimension twelve when
it is identified with two copies of the ordinary even-rank Weil action. -/
theorem commutant_finrank_twelve_of_doubled_weil [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (e : Representation.Equiv τ (ρ.prod ρ))
    (hρ : Module.finrank ℂ (commutant ρ) = 3) : Module.finrank ℂ (commutant τ) = 12 := by
  rw [commutant_finrank_of_doubled ρ τ e, hρ]

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
