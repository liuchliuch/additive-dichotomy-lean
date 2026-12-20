import AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsLifts

/-! The actual perfect lift of an actual simple socle factor has an
internally constructed central surjection onto that factor. These data
are the inputs of the existing CFSG perfect-central-quotient and outer
embedding theorems. -/
namespace AdditiveDichotomyRebuild.NativeSocleCFSGPerfectLifts
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct
open NativeResidualTensorFactorsCentral NativeResidualTensorFactorsLifts
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type*} [Group M] [Group N]

/-- Perfectness of each actual nonabelian simple factor follows from the
already constructed source factorization. -/
theorem factor_perfect_of_factorization (h : Factorization N) (i : Factor N) :
    Group.IsPerfect i.val := by
  letI : IsSimpleGroup i.val := (h.2.1 i).2.1
  exact simple_perfect i.val (h.2.1 i).2.2

/-- Each actual simple factor has trivial center. -/
theorem factor_center_eq_bot (h : Factorization N) (i : Factor N) :
    Subgroup.center i.val = ⊥ := by
  letI : IsSimpleGroup i.val := (h.2.1 i).2.1
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center i.val) with hb | ht
  · exact hb
  · exact False.elim ((h.2.1 i).2.2 (Subgroup.center_eq_top_iff.mp ht))

/-- Restrict the actual quotient projection to the actual derived lift,
with codomain the actual simple factor rather than an abstract copy. -/
def factorProjection (f : M →* N) (hf : Function.Surjective f)
    (h : Factorization N) (i : Factor N) : factorLift f i →* i.val := by
  letI : Group.IsPerfect i.val := factor_perfect_of_factorization h i
  have himage : (factorLift f i).map f = i.val := map_derivedLift f hf i.val
  exact
    { toFun := fun x => ⟨f x.val, himage ▸ ⟨x.val,x.property,rfl⟩⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul x.val y.val) }

@[simp] theorem factorProjection_apply (f : M →* N) (hf : Function.Surjective f)
    (h : Factorization N) (i : Factor N) (x : factorLift f i) :
    (factorProjection f hf h i x).val = f x.val := rfl

/-- Surjectivity follows from the already proved exact image of the
actual derived lift. -/
theorem factorProjection_surjective (f : M →* N) (hf : Function.Surjective f)
    (h : Factorization N) (i : Factor N) : Function.Surjective (factorProjection f hf h i) := by
  letI : Group.IsPerfect i.val := factor_perfect_of_factorization h i
  intro y
  have hy : y.val ∈ (factorLift f i).map f := by
    rw [map_derivedLift f hf i.val]
    exact y.property
  obtain ⟨x,hx,hxy⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

/-- The kernel of the actual restricted projection is central in the
actual perfect lift, inherited from the original central extension. -/
theorem factorProjection_ker_central (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    (factorProjection f hf h i).ker ≤ Subgroup.center (factorLift f i) := by
  intro x hx
  have hfx : f x.val = 1 := congrArg Subtype.val hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact Subtype.ext (Subgroup.mem_center_iff.mp (hk hfx) y.val)

/-- Perfectness of the actual lift is supplied internally from the source
factorization and the actual central quotient map. -/
theorem factorLift_perfect_of_factorization (f : M →* N) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center M) (h : Factorization N) (i : Factor N) :
    Group.IsPerfect (factorLift f i) := by
  letI : Group.IsPerfect i.val := factor_perfect_of_factorization h i
  letI : i.val.Normal := (h.2.1 i).1
  exact derivedLift_perfect f hf hk i.val

end
end AdditiveDichotomyRebuild.NativeSocleCFSGPerfectLifts
