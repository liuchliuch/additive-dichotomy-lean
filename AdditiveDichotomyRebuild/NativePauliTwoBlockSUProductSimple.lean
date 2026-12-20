import AdditiveDichotomyRebuild.NativePauliTwoBlockSUScalarDescent
import AdditiveDichotomyRebuild.NativeCharacteristicPCore
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! The two factors of an actual simple product representation have
multiplicative lower bounds. The proof uses one canonical isotypic
component and its multiplicity space over the group algebra. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductSimple

open Representation NativePauliTwoBlockSUScalarDescent
open scoped MonoidAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K G H V : Type} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]

private def rightIntertwining (ρ : Representation K (G × H) V) :
    H →* IntertwiningMap (ρ.comp (MonoidHom.inl G H)) (ρ.comp (MonoidHom.inl G H)) where
  toFun h :=
    { toLinearMap := ρ (1,h)
      isIntertwining' := fun g => by
        change ρ (1,h) * ρ (g,1) = ρ (g,1) * ρ (1,h)
        rw [← map_mul, ← map_mul]
        congr 1
        apply Prod.ext
        · change 1 * g = g * 1
          simp
        · change h * 1 = 1 * h
          simp }
  map_one' := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change ρ 1 v = v
    rw [map_one]
    rfl
  map_mul' a b := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change ρ (1,a*b) v = ρ (1,a) (ρ (1,b) v)
    have he : ((1:G),a*b) = ((1:G),a)*(1,b) := by
      apply Prod.ext
      · change (1:G) = 1*1
        simp
      · rfl
    rw [he, map_mul]
    rfl

private def onMultiplicity {R : Type} [Ring R] [Algebra K R]
    {S M : Type} [AddCommGroup S] [Module R S] [Module K S] [IsScalarTower K R S]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    (μ : H →* Module.End R M) : Representation K H (S →ₗ[R] M) where
  toFun h :=
    { toFun := fun f => (μ h).comp f
      map_add' := fun f g => LinearMap.ext fun x => (μ h).map_add (f x) (g x)
      map_smul' := fun a f => LinearMap.ext fun x => ((μ h).restrictScalars K).map_smul a (f x) }
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [Module.End.mul_apply]

/-- The defining-characteristic product bound for an absolutely simple
module with both independently acting factors. -/
theorem simpleProduct_finrank_ge_mul [CharP K 2] [IsAlgClosed K] [FiniteDimensional K V]
    (ρ : Representation K (G × H) V) [IsIrreducible ρ]
    (g : G) (h : H) (hh : h^3 = 1) {a b : ℕ}
    (Dg : SimpleActionLowerBound (K := K) g a)
    (Dh : SimpleActionLowerBound (K := K) h b)
    (hl : ρ (g,1) ≠ 1) (hr : ρ (1,h) ≠ 1) :
    a*b ≤ Module.finrank K V := by
  classical
  let τ : Representation K G V := ρ.comp (MonoidHom.inl G H)
  let R := K[G]
  let M := τ.asModule
  let μ : H →* Module.End R M :=
    (IntertwiningMap.equivAlgEnd (ρ := τ)).toMonoidHom.comp (rightIntertwining ρ)
  have hμ (y : H) (v : M) : μ y v = ρ (1,y) v := rfl
  let : Nontrivial V := NativeCharacteristicPCore.representation_nontrivial ρ
  let : Nontrivial M := inferInstanceAs (Nontrivial V)
  let : IsArtinian R M := isArtinian_of_tower K inferInstance
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule R M)
  let : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
  let I := isotypicComponent R M S
  let W₀ := Subrepresentation.ofSubmodule' (ρ := τ) I
  let W : Subrepresentation ρ :=
    { toSubmodule := W₀.toSubmodule
      apply_mem_toSubmodule := by
        rintro ⟨x,y⟩ v hv
        have hy : μ y v ∈ I :=
          Submodule.IsFullyInvariant.isotypicComponent R M S (μ y) hv
        have hx : τ x (μ y v) ∈ W₀ := W₀.apply_mem_toSubmodule x hy
        have he : ρ (x,y) v = τ x (μ y v) := by
          rw [hμ]
          change ρ (x,y) v = ρ (x,1) (ρ (1,y) v)
          rw [← Module.End.mul_apply, ← map_mul, Prod.fst_mul_snd (x,y)]
        exact he ▸ hx }
  have hI : I = ⊤ := by
    rcases eq_bot_or_eq_top W with h0 | htop
    · have hbot : I ≤ ⊥ := by
        intro v hv
        have hh' : v ∈ W := hv
        rw [h0] at hh'
        exact hh'
      exact (not_le_of_gt (bot_lt_isotypicComponent S) hbot).elim
    · apply top_unique
      intro v _
      change v ∈ W
      rw [htop]
      trivial
  let : IsSemisimpleModule R M := IsSemisimpleModule.congr (LinearEquiv.ofTop I hI).symm
  let : Module.Finite R M := Module.Finite.of_restrictScalars_finite K R M
  obtain ⟨r,⟨E⟩⟩ := (IsIsotypicOfType.of_isotypicComponent_eq_top hI).linearEquiv_fun
  let : FiniteDimensional K S := inferInstanceAs (FiniteDimensional K (S.restrictScalars K))
  let ES : RestrictScalars K R S ≃ₗ[K] S :=
    { toAddEquiv := RestrictScalars.addEquiv K R S
      map_smul' := fun a x => by
        change RestrictScalars.addEquiv K R S (a • x) =
          a • RestrictScalars.addEquiv K R S x
        rw [RestrictScalars.addEquiv_map_smul, algebraMap_smul] }
  let : FiniteDimensional K (RestrictScalars K R S) :=
    Module.Finite.of_injective ES.toLinearMap ES.injective
  let α := Representation.ofModule (k := K) (G := G) S
  let : IsIrreducible α := (isSimpleModule_iff_irreducible_ofModule (k := K) (G := G) S).mp inferInstance
  have hα : α g ≠ 1 := by
    intro h0
    apply hl
    apply LinearMap.ext
    intro v
    apply E.injective
    funext i
    change E (τ.asModuleEquiv.symm (ρ (g,1) v)) i = E (τ.asModuleEquiv.symm v) i
    have hv : (MonoidAlgebra.single g (1:K)) • τ.asModuleEquiv.symm v =
        τ.asModuleEquiv.symm (ρ (g,1) v) := by
      rw [Representation.single_smul, one_smul]
      rfl
    rw [← hv, E.map_smul]
    let w := E (τ.asModuleEquiv.symm v) i
    change (MonoidAlgebra.single g (1:K)) • w = w
    have hw : α g (ES.symm w) = ES.symm w := by rw [h0]; rfl
    have he : α g (ES.symm w) =
        ES.symm ((MonoidAlgebra.single g (1:K)) • w) := by
      simp only [α, Representation.ofModule, MonoidAlgebra.lift_symm_apply,
        RestrictScalars.lsmul_apply_apply]
      have he' : RestrictScalars.addEquiv K (K[G]) S (ES.symm w) = w := ES.apply_symm_apply w
      rw [he']
      rfl
    exact ES.symm.injective (he.symm.trans hw)
  have ha : a ≤ Module.finrank K S := ES.finrank_eq ▸ Dg α hα
  let η : Representation K H (S →ₗ[R] M) := onMultiplicity μ
  have hη : η h ≠ 1 := by
    intro he
    apply hr
    apply LinearMap.ext
    intro v
    let f (i : Fin r) : S →ₗ[R] M :=
      E.symm.toLinearMap.comp (LinearMap.single R (fun _ : Fin r => S) i)
    have hv : ∑ i, f i (E v i) = v := by
      apply E.injective
      rw [map_sum]
      funext j
      simp [f, Finset.sum_apply]
    change ρ (1,h) v = v
    calc
      _ = ∑ i, ρ (1,h) (f i (E v i)) := by rw [← map_sum, hv]
      _ = ∑ i, f i (E v i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hei : η h (f i) = f i := by rw [he]; rfl
        exact congrArg (fun z : S →ₗ[R] M => z (E v i)) hei
      _ = _ := hv
  have hb := moduleLowerBound h hh b Dh hη
  let EH : (S →ₗ[R] M) ≃ₗ[K] (S →ₗ[R] (Fin r → S)) :=
    { toFun := fun f => E.toLinearMap.comp f
      invFun := fun f => E.symm.toLinearMap.comp f
      left_inv := fun f => LinearMap.ext fun x => E.symm_apply_apply (f x)
      right_inv := fun f => LinearMap.ext fun x => E.apply_symm_apply (f x)
      map_add' f g := LinearMap.ext fun x => E.map_add (f x) (g x)
      map_smul' a f := LinearMap.ext fun x => (E.restrictScalars K).map_smul a (f x) }
  let eEnd := LinearEquiv.ofBijective (Algebra.linearMap K (Module.End R S))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K)
  let E₁ : (S →ₗ[R] M) ≃ₗ[K] (Fin r → K) := EH.trans
    ((LinearEquiv.linearMapPi (R := R) (M₂ := S) (φ := fun _ : Fin r => S) K).symm.trans
      (LinearEquiv.piCongrRight fun _ : Fin r => eEnd.symm))
  have hH : Module.finrank K (S →ₗ[R] M) = r := by
    rw [E₁.finrank_eq, Module.finrank_pi_fintype]
    simp
  have hV : Module.finrank K V = r * Module.finrank K S := by
    change Module.finrank K M = _
    rw [(E.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
    simp
  rw [hH] at hb
  rw [hV, Nat.mul_comm r]
  exact Nat.mul_le_mul ha hb

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUProductSimple
