import AdditiveDichotomyRebuild.NativeResidualTensorFactorsLifts
import AdditiveDichotomyRebuild.NativeSocleSimpleFactorsOrbit

/-! Naturality of actual factor lifts and their derived subgroups. Compatible
automorphisms of an extension and its quotient induce a genuine permutation
of the actual minimal normal factors, including ambient conjugation of full
preimages in the original center quotient. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorFactorsPermutation
open NativeResidualTensorFactorsCentral NativeResidualTensorFactorsLifts
open NativeSocleSimpleFactorsBasic NativeSocleSimpleFactorsProduct
open NativePrimitiveNormalRestrictionPreimage
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {M N : Type*} [Group M] [Group N]

/-- A commuting square of actual group automorphisms transports full
preimages. No surjectivity or central-kernel premise is necessary here. -/
theorem map_lift (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (T : Subgroup N) :
    (lift f T).map a.toMonoidHom = lift f (T.map b.toMonoidHom) := by
  have hc (x : M) : f (a x) = b (f x) := DFunLike.congr_fun hab x
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change f (a y) ∈ T.map b.toMonoidHom
    exact ⟨f y, hy, (hc y).symm⟩
  · intro hx
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨a.symm x, ?_, a.apply_symm_apply x⟩
    change f (a.symm x) ∈ T
    have he : b (f (a.symm x)) = b n := by
      rw [← hc, a.apply_symm_apply]
      exact hnx.symm
    rw [b.injective he]
    exact hn

/-- Derived subgroups are transported by the actual automorphism, so the
factor construction is equivariant rather than merely abstractly isomorphic. -/
theorem map_derivedLift (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (T : Subgroup N) :
    (derivedLift f T).map a.toMonoidHom = derivedLift f (T.map b.toMonoidHom) := by
  rw [derivedLift, Subgroup.map_commutator, map_lift f a b hab, derivedLift]

theorem map_factorLift_of_factor_map (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (i j : Factor N)
    (hij : i.val.map b.toMonoidHom = j.val) :
    (factorLift f i).map a.toMonoidHom = factorLift f j := by
  change (derivedLift f i.val).map a.toMonoidHom = derivedLift f j.val
  rw [map_derivedLift f a b hab, hij]

/-- Every quotient automorphism gives an actual bijection of the intrinsic
minimal-normal-factor index, even without a finiteness hypothesis. -/
def factorPermutation (b : N ≃* N) : Equiv.Perm (Factor N) where
  toFun i := ⟨i.val.map b.toMonoidHom, minimalNormal_map i.val i.property b⟩
  invFun i := ⟨i.val.map b.symm.toMonoidHom, minimalNormal_map i.val i.property b.symm⟩
  left_inv i := Subtype.ext ((MulEquiv.mapSubgroup b).symm_apply_apply i.val)
  right_inv i := Subtype.ext ((MulEquiv.mapSubgroup b).apply_symm_apply i.val)

@[simp] theorem factorPermutation_val (b : N ≃* N) (i : Factor N) :
    (factorPermutation b i).val = i.val.map b.toMonoidHom := rfl

theorem map_factorLift (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (i : Factor N) :
    (factorLift f i).map a.toMonoidHom = factorLift f (factorPermutation b i) :=
  map_factorLift_of_factor_map f a b hab i (factorPermutation b i) rfl

/-- Restrict the original automorphism itself to the two actual factor
subgroups, with the equality of the target subgroup proved internally. -/
def factorLiftEquiv (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (i : Factor N) :
    factorLift f i ≃* factorLift f (factorPermutation b i) :=
  (a.subgroupMap (factorLift f i)).trans (MulEquiv.subgroupCongr (map_factorLift f a b hab i))

@[simp] theorem factorLiftEquiv_apply (f : M →* N) (a : M ≃* M) (b : N ≃* N)
    (hab : f.comp a.toMonoidHom = b.toMonoidHom.comp f) (i : Factor N) (x : factorLift f i) :
    (factorLiftEquiv f a b hab i x).val = a x.val := rfl

section Ambient
variable {G : Type*} [Group G] (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]

/-- Conjugation in the original group and in its actual center quotient
intertwines the restricted quotient map of the full preimage. -/
theorem ambient_projection_intertwines (g : G) :
    (preimageProjection T).comp (MulAut.conjNormal (H := fullPreimage T) g).toMonoidHom =
      (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g)).toMonoidHom.comp
        (preimageProjection T) := by
  ext x
  change QuotientGroup.mk' (Subgroup.center G) (g * x.val * g⁻¹) =
    QuotientGroup.mk' (Subgroup.center G) g * QuotientGroup.mk' (Subgroup.center G) x.val *
      (QuotientGroup.mk' (Subgroup.center G) g)⁻¹
  simp

def ambientFactorPermutation (g : G) : Equiv.Perm (Factor T) :=
  factorPermutation (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g))

/-- Actual ambient conjugation permutes the actual derived lifts. These
factors need not individually be normal in the original ambient group. -/
theorem ambient_conjugation_factorLift (g : G) (i : Factor T) :
    (factorLift (preimageProjection T) i).map
        (MulAut.conjNormal (H := fullPreimage T) g).toMonoidHom =
      factorLift (preimageProjection T) (ambientFactorPermutation T g i) :=
  map_factorLift (preimageProjection T) (MulAut.conjNormal (H := fullPreimage T) g)
    (MulAut.conjNormal (H := T) (QuotientGroup.mk' (Subgroup.center G) g))
    (ambient_projection_intertwines T g) i

end Ambient
end
end AdditiveDichotomyRebuild.NativeResidualTensorFactorsPermutation
