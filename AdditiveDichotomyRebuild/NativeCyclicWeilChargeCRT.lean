import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalCubic
import AdditiveDichotomyRebuild.NativeCanonicalWeilChargeProjective
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import CFSG.LieType.Steinberg.CentralExt.PerfectLift

/-! The three ordinary charge matches combine into one invertible map
on the actual qubit space, commuting with the literal collective cubic. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics ProjectiveTower NativeCanonicalWeilCenter NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open Representation
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem cubic_root_pow (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (i : Fin 3) :
    (ω^(i:ℕ))^3=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,hω.pow_eq_one,one_pow]

theorem commute_cubic_projection {A D : Module.End ℂ V} (hA : Commute A D) (ζ : ℂ) :
    Commute A (cubicProjection D ζ) := by
  change A*cubicProjection D ζ = cubicProjection D ζ*A
  simp only [cubicProjection,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,
    hA.eq,(hA.pow_right 2).eq]

private theorem cubic_projection_of_eigenvector (D : Module.End ℂ V) (hD : D^3=1)
    {ζ ξ : ℂ} (hζ : ζ^3=1) (x : D.eigenspace ξ) :
    cubicProjection D ζ x.val = if ζ=ξ then x.val else 0 := by
  classical
  by_cases h : ζ=ξ
  · subst ξ
    rw [if_pos rfl]
    exact (cubicProjection_isProj D ζ hD hζ).map_id _ x.property
  rw [if_neg h]
  have h₁ := congrArg (fun T : Module.End ℂ V => T x.val) (mul_cubicProjection D ζ hD hζ)
  have h₂ := congrArg (fun T : Module.End ℂ V => T x.val)
    (commute_cubic_projection (Commute.refl D) ζ).eq
  change D (cubicProjection D ζ x.val) = ζ • cubicProjection D ζ x.val at h₁
  change D (cubicProjection D ζ x.val) = cubicProjection D ζ (D x.val) at h₂
  rw [Module.End.mem_eigenspace_iff.mp x.property,map_smul,h₁] at h₂
  have hz : (ζ-ξ) • cubicProjection D ζ x.val = 0 := by rw [sub_smul,h₂,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

private theorem sum_cubic_projections (D : Module.End ℂ V) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    (∑ i : Fin 3, cubicProjection D (ω^(i:ℕ))) = 1 := by
  have hω₁ : ω ≠ 1 := by
    intro h
    have he := hω.pow_inj (show 1 < 3 by decide) (show 0 < 3 by decide)
      (show ω^1=ω^0 by simp [h])
    omega
  have hrel : ω^2+ω+1=0 :=
    (mul_eq_zero.mp (show (ω-1)*(ω^2+ω+1)=0 by
      linear_combination hω.pow_eq_one)).resolve_left (sub_ne_zero.mpr hω₁)
  have hω₄ : (ω^2)^2 = ω := by
    rw [← pow_mul,show (2:ℕ)*2=3+1 by decide,pow_succ,hω.pow_eq_one,one_mul]
  have hsum : (∑ i : Fin 3, ω^(i:ℕ)) = 0 := by
    rw [Fin.sum_univ_three]
    change ω^0+ω^1+ω^2=0
    rw [pow_zero,pow_one]
    linear_combination hrel
  have hsum₂ : (∑ i : Fin 3, (ω^(i:ℕ))^2) = 0 := by
    rw [Fin.sum_univ_three]
    change (ω^0)^2+(ω^1)^2+(ω^2)^2=0
    rw [pow_zero,pow_one,one_pow,hω₄]
    linear_combination hrel
  have hConst : (∑ _ : Fin 3, (1 : Module.End ℂ V)) = (3:ℂ) • 1 := by
    rw [Fin.sum_univ_three,show (3:ℂ)=1+1+1 by norm_num]
    simp only [add_smul,one_smul]
  simp only [cubicProjection,← Finset.smul_sum,Finset.sum_add_distrib,← Finset.sum_smul,
    hConst,hsum,hsum₂,zero_smul,add_zero,smul_smul,
    inv_mul_cancel₀ (by norm_num : (3:ℂ) ≠ 0),one_smul]

/-- Fourier coordinates are an exact ordinary equivalence onto the
three eigenspaces of the given cubic endomorphism. -/
def cubicChargeFourierEquiv (D : Module.End ℂ V) (hD : D^3=1) (ω : ℂ)
    (hω : IsPrimitiveRoot ω 3) : V ≃ₗ[ℂ] ((i : Fin 3) → D.eigenspace (ω^(i:ℕ))) where
  toFun x i := ⟨cubicProjection D (ω^(i:ℕ)) x,
    (cubicProjection_isProj D _ hD (cubic_root_pow ω hω i)).map_mem x⟩
  invFun x := ∑ i, (x i).val
  left_inv x := by
    change (∑ i : Fin 3, cubicProjection D (ω^(i:ℕ)) x) = x
    rw [← LinearMap.sum_apply,sum_cubic_projections D ω hω] <;> rfl
  right_inv x := by
    classical
    funext i
    apply Subtype.ext
    change cubicProjection D (ω^(i:ℕ)) (∑ j : Fin 3, (x j).val) = (x i).val
    rw [map_sum,Finset.sum_eq_single i]
    · rw [cubic_projection_of_eigenvector D hD (cubic_root_pow ω hω i),if_pos rfl]
    · intro j _ hji
      rw [cubic_projection_of_eigenvector D hD (cubic_root_pow ω hω i)]
      apply if_neg
      intro he
      exact hji (Fin.ext (hω.pow_inj i.isLt j.isLt he)).symm
    · simp
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact (cubicProjection D (ω^(i:ℕ))).map_add x y
  map_smul' c x := by
    funext i
    apply Subtype.ext
    exact (cubicProjection D (ω^(i:ℕ))).map_smul c x

private theorem cubicChargeFourierEquiv_map_representation {Γ : Type} [Group Γ]
    (σ : Representation ℂ Γ V) (D : Module.End ℂ V) (hD : D^3=1)
    (hσ : ∀ g, Commute D (σ g)) (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (g : Γ) (x : V) (i : Fin 3) :
    cubicChargeFourierEquiv D hD ω hω (σ g x) i =
      (eigenspaceSubrepresentation σ D hσ (ω^(i:ℕ))).toRepresentation g
        (cubicChargeFourierEquiv D hD ω hω x i) := by
  apply Subtype.ext
  exact congrArg (fun T : Module.End ℂ V => T x)
    (commute_cubic_projection (hσ g).symm (ω^(i:ℕ))).eq.symm

private theorem cubicChargeFourierEquiv_map_cubic (D : Module.End ℂ V) (hD : D^3=1)
    (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (x : V) (i : Fin 3) :
    cubicChargeFourierEquiv D hD ω hω (D x) i =
      ω^(i:ℕ) • cubicChargeFourierEquiv D hD ω hω x i := by
  apply Subtype.ext
  have h := congrArg (fun T : Module.End ℂ V => T x)
    (commute_cubic_projection (Commute.refl D) (ω^(i:ℕ))).eq.symm
  exact h.trans (congrArg (fun T : Module.End ℂ V => T x)
    (mul_cubicProjection D _ hD (cubic_root_pow ω hω i)))

/-- Ordinary sector intertwiners, including the identity charge,
yield a single invertible ordinary intertwiner preserving the cubic. -/
theorem exists_cubic_charge_intertwiner {Γ : Type} [Group Γ]
    (σ ρ : Representation ℂ Γ V) (D : Module.End ℂ V) (hD : D^3=1)
    (hσ : ∀ g, Commute D (σ g)) (hρ : ∀ g, Commute D (ρ g))
    (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      (eigenspaceSubrepresentation σ D hσ (ω^(i:ℕ))).toRepresentation
      (eigenspaceSubrepresentation ρ D hρ (ω^(i:ℕ))).toRepresentation)) :
    ∃ C : V ≃ₗ[ℂ] V, (∀ x, C (D x) = D (C x)) ∧
      ∀ g x, C (σ g x) = ρ g (C x) := by
  classical
  let e (i : Fin 3) := (h i).some
  let B := cubicChargeFourierEquiv D hD ω hω
  let E := LinearEquiv.piCongrRight (fun i => (e i).toLinearEquiv)
  let C := (B.trans E).trans B.symm
  have hC (i : Fin 3) (x : V) : B (C x) i = e i (B x i) := by
    change B (B.symm (E (B x))) i = _
    rw [B.apply_symm_apply] <;> rfl
  refine ⟨C,?_,?_⟩
  · intro x
    apply B.injective
    funext i
    rw [hC,cubicChargeFourierEquiv_map_cubic D hD ω hω,
      cubicChargeFourierEquiv_map_cubic D hD ω hω,hC,map_smul]
  · intro g x
    apply B.injective
    funext i
    rw [hC,cubicChargeFourierEquiv_map_representation σ D hD hσ ω hω,
      cubicChargeFourierEquiv_map_representation ρ D hD hρ ω hω,hC]
    exact congrArg (fun T => T (B x i)) ((e i).toIntertwiningMap.isIntertwining' g)

private def ordinaryUnitMatrixAction (n : ℕ) : AmbientGroup n →* Module.End ℂ (State n) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)

/-- The actual ordinary charge action of an ordinary unit-valued representation. -/
abbrev actualCubicChargeAction {Γ : Type} [Group Γ] {n : ℕ}
    (ρ : Γ →* AmbientGroup n)
    (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (ζ : ℂ) :=
  (eigenspaceSubrepresentation ((ordinaryUnitMatrixAction n).comp ρ)
    (collectiveOperator canonicalCubicUnary n)
    (fun g => (hρ g).map (ordinaryUnitMatrixAction n)) ζ).toRepresentation

/-- Projective conjugacy in the fixed matrix coordinates is precisely a
projective intertwiner on the actual eigenspace. -/
theorem projective_charge_match_of_coordinate_conjugacy {Γ : Type} [Group Γ] {n : ℕ}
    (σ ρ : Γ →* AmbientGroup n)
    (hσ : ∀ g, Commute (cubicChargeUnit n) (σ g))
    (hρ : ∀ g, Commute (cubicChargeUnit n) (ρ g))
    (ζ : ℂ) (C : MatUnit (cubicChargeIndex n ζ))
    (he : ∀ g, project (C * cubicChargeRestrictionUnit n ζ
      (cubicChargeCentralizingUnit (σ g) (hσ g)) * C⁻¹) =
      project (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g)))) :
    ∃ E : cubicChargeEigenspace n ζ ≃ₗ[ℂ] cubicChargeEigenspace n ζ,
      ∀ g : Γ, ∃ c : ℂˣ, ∀ x : cubicChargeEigenspace n ζ,
        E (actualCubicChargeAction σ hσ ζ g x) = (c:ℂ) • actualCubicChargeAction ρ hρ ζ g (E x) := by
  let D := cubicChargeEigenspace n ζ
  let M := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ D)).symm
  let E : D ≃ₗ[ℂ] D :=
    { toFun := M C.val
      invFun := M C.inv
      left_inv := fun x => by
        change (M C.inv * M C.val) x = x
        rw [← map_mul,C.inv_val,map_one]
        rfl
      right_inv := fun x => by
        change (M C.val * M C.inv) x = x
        rw [← map_mul,C.val_inv,map_one]
        rfl
      map_add' := map_add (M C.val)
      map_smul' := map_smul (M C.val) }
  refine ⟨E,fun g => ?_⟩
  let A := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (σ g) (hσ g))
  let B := cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g))
  obtain ⟨c,hc⟩ : ∃ c : ℂˣ, C*A*C⁻¹=scalarHom c*B := by
    rcases isEmpty_or_nonempty (cubicChargeIndex n ζ) with hι | hι
    · letI := hι
      refine ⟨1, ?_⟩
      apply Units.ext
      funext i
      exact isEmptyElim i
    · letI := hι
      exact (project_eq_iff (C*A*C⁻¹) B).mp (he g)
  have hmul : C*A = (scalarHom c * B)*C := by
    rw [← hc]
    group
  have hm := congrArg (fun T : MatUnit (cubicChargeIndex n ζ) => M T.val) hmul
  change M (C.val*A.val) = M ((((c:ℂ) • 1)*B.val)*C.val) at hm
  rw [map_mul,map_mul,map_mul,map_smul,map_one,smul_mul_assoc,one_mul,smul_mul_assoc] at hm
  have hA : M A.val = actualCubicChargeAction σ hσ ζ g := by
    change M (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (σ g) (hσ g))).val = _
    rw [cubicChargeRestrictionUnit_val] <;> exact M.apply_symm_apply _
  have hB : M B.val = actualCubicChargeAction ρ hρ ζ g := by
    change M (cubicChargeRestrictionUnit n ζ (cubicChargeCentralizingUnit (ρ g) (hρ g))).val = _
    rw [cubicChargeRestrictionUnit_val] <;> exact M.apply_symm_apply _
  rw [hA,hB] at hm
  exact ⟨c,fun x => congrArg (fun T : Module.End ℂ D => T x) hm⟩

/-- Glue the three actual ordinary charge matches into the exact
physical input required by the canonical cubic Clifford descent. -/
theorem exists_ordinary_cubic_physical_intertwiner {Γ : Type} [Group Γ] {n : ℕ}
    (σ ρ : Γ →* AmbientGroup n)
    (hσ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (σ g))
    (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      (actualCubicChargeAction σ hσ (ω^(i:ℕ))) (actualCubicChargeAction ρ hρ (ω^(i:ℕ))))) :
    ∃ A : AmbientGroup n, Commute A (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) ∧
      ∀ g, A*σ g = ρ g*A := by
  let M : QubitMatrix n ≃ₐ[ℂ] Module.End ℂ (State n) := Matrix.toLinAlgEquiv'
  let D := collectiveOperator canonicalCubicUnary n
  have hD : D^3=1 := by
    dsimp [D]
    rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  obtain ⟨C,hCD,hC⟩ := exists_cubic_charge_intertwiner
    ((ordinaryUnitMatrixAction n).comp σ) ((ordinaryUnitMatrixAction n).comp ρ) D hD
    (fun g => (hσ g).map (ordinaryUnitMatrixAction n)) (fun g => (hρ g).map (ordinaryUnitMatrixAction n))
    ω hω h
  let U : (Module.End ℂ (State n))ˣ :=
    { val := C.toLinearMap
      inv := C.symm.toLinearMap
      val_inv := LinearMap.ext C.apply_symm_apply
      inv_val := LinearMap.ext C.symm_apply_apply }
  let A := Units.map M.symm.toMonoidHom U
  have hA : M A.val = C.toLinearMap := M.apply_symm_apply _
  refine ⟨A,?_,?_⟩
  · apply Units.ext
    apply M.injective
    change M (A.val * (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary).val) =
      M ((collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary).val * A.val)
    rw [map_mul,map_mul,hA]
    exact LinearMap.ext hCD
  · intro g
    apply Units.ext
    apply M.injective
    change M (A.val * (σ g).val) = M ((ρ g).val * A.val)
    rw [map_mul,map_mul,hA]
    exact LinearMap.ext (hC g)

/-- A projective match on one actual charge of a perfect ordinary core
has no scalar twist. -/
theorem ordinary_equiv_of_perfect_projective_match
    {Γ W : Type} [Group Γ] [Group.IsPerfect Γ] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ Γ V) (ρ : Representation ℂ Γ W) (E : V ≃ₗ[ℂ] W)
    (h : ∀ g : Γ, ∃ c : ℂˣ, ∀ x : V, E (σ g x) = (c:ℂ) • ρ g (E x)) :
    Nonempty (Representation.Equiv σ ρ) := by
  let τ := (E.conjAlgEquiv ℂ).toMonoidHom.comp σ
  let S := NativeWeilFusionCapacity.multiplicityScalars W
  let q := QuotientGroup.mk' S
  have hZ : q.ker ≤ Subgroup.center (Module.End ℂ W)ˣ := by
    intro u hu
    obtain ⟨c,rfl⟩ := (QuotientGroup.eq_one_iff (N := S) u).mp (show q u = 1 from hu)
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply Units.ext
    exact (Algebra.commutes (c:ℂ) (v:Module.End ℂ W)).symm
  have hEq : q.comp τ.toHomUnits = q.comp ρ.toHomUnits := by
    apply MonoidHom.ext
    intro g
    obtain ⟨c,hc⟩ := h g
    let C := Units.map (algebraMap ℂ (Module.End ℂ W)).toMonoidHom c
    have hQc : q C = 1 := (QuotientGroup.eq_one_iff (N := S) C).mpr ⟨c,rfl⟩
    have hA : τ.toHomUnits g = C * ρ.toHomUnits g := by
      apply Units.ext
      change τ g = algebraMap ℂ (Module.End ℂ W) (c:ℂ) * ρ g
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := E.surjective y
      change E (σ g (E.symm (E x))) = (c:ℂ) • ρ g (E x)
      rw [E.symm_apply_apply]
      exact hc x
    change q (τ.toHomUnits g) = q (ρ.toHomUnits g)
    rw [hA,map_mul,hQc,one_mul]
  have hL : τ.toHomUnits = ρ.toHomUnits :=
    CFSG.LieType.Steinberg.eq_of_comp_eq_of_isPerfect hZ hEq
  refine ⟨{ toLinearEquiv := E, isIntertwining' := fun g => ?_ }⟩
  apply LinearMap.ext
  intro x
  have hA := congrArg (fun A : Γ →* (Module.End ℂ W)ˣ => (A g : Module.End ℂ W) (E x)) hL
  change E (σ g (E.symm (E x))) = ρ g (E x) at hA
  rwa [E.symm_apply_apply] at hA

/-- Projective matches on the three literal charges of a perfect core
already supply the exact ordinary physical intertwiner. -/
theorem exists_ordinary_cubic_physical_intertwiner_of_projective_charges
    {Γ : Type} [Group Γ] [Group.IsPerfect Γ] {n : ℕ}
    (σ ρ : Γ →* AmbientGroup n)
    (hσ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (σ g))
    (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (h : ∀ i : Fin 3,
      let ζ := ω^(i:ℕ)
      let D := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
      ∃ E : D ≃ₗ[ℂ] D, ∀ g : Γ, ∃ c : ℂˣ,
        ∀ x : D, E (actualCubicChargeAction σ hσ ζ g x) =
          (c:ℂ) • actualCubicChargeAction ρ hρ ζ g (E x)) :
    ∃ A : AmbientGroup n, Commute A (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) ∧
      ∀ g, A*σ g = ρ g*A := by
  apply exists_ordinary_cubic_physical_intertwiner σ ρ hσ hρ ω hω
  intro i
  obtain ⟨E,hE⟩ := h i
  exact ordinary_equiv_of_perfect_projective_match _ _ E hE


end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
