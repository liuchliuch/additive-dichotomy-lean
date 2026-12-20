import AdditiveDichotomyRebuild.NativeNormalPRestrictionIsotypic

/-! Dimension facts closing the actual homogeneous restriction argument:
a faithful nonabelian simple type has dimension at least two, and a
one-dimensional actual multiplicity space makes the restriction irreducible. -/
namespace AdditiveDichotomyRebuild.NativeNormalPRestrictionDimension
open Representation NativeFiniteIrreducibleTypes
open scoped MonoidAlgebra TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {P V H : Type*} [Group P]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- A faithful representation on one complex dimension forces the actual
group to commute, by scalarity of its full endomorphism algebra. -/
theorem isMulCommutative_of_faithful_finrank_one
    (τ : Representation ℂ P V) (hf : Function.Injective τ)
    (hd : Module.finrank ℂ V = 1) : IsMulCommutative P := by
  have he : Module.finrank ℂ (Module.End ℂ V) = 1 := by
    simp [Module.finrank_linearMap,hd]
  have hs : Function.Surjective (algebraMap ℂ (Module.End ℂ V)) :=
    (Module.Free.bijective_algebraMap_of_finrank_eq_one he).2
  refine ⟨⟨?_⟩⟩
  intro a b
  apply hf
  rw [map_mul,map_mul]
  obtain ⟨c,hc⟩ := hs (τ a)
  obtain ⟨d,hd⟩ := hs (τ b)
  simpa only [map_mul,hc,hd] using congrArg (algebraMap ℂ (Module.End ℂ V)) (mul_comm c d)

/-- The chosen faithful simple type for a nonabelian subgroup cannot be
a scalar one-dimensional factor. -/
theorem faithful_irreducible_finrank_ge_two
    (τ : Representation ℂ P V) [IsIrreducible τ]
    (hf : Function.Injective τ) (hn : ¬ IsMulCommutative P) : 2 ≤ Module.finrank ℂ V := by
  have : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[P] τ.asModule
  have : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  have hp : 0 < Module.finrank ℂ V := Module.finrank_pos
  by_contra h
  have hd : Module.finrank ℂ V = 1 := by omega
  exact hn (isMulCommutative_of_faithful_finrank_one τ hf hd)

/-- A nonzero actual ambient representation has nonzero multiplicity in
any evaluation equivalence with one type. -/
theorem multiplicity_pos_of_tensor_equiv [Nontrivial H]
    (τ : Representation ℂ P V) (σ : Representation ℂ P H)
    (e : Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) σ) :
    0 < Module.finrank ℂ (IntertwiningMap τ σ) := by
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct] at he
  have hp : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hm : 0 < Module.finrank ℂ V * Module.finrank ℂ (IntertwiningMap τ σ) := by omega
  by_contra h
  have hz : Module.finrank ℂ (IntertwiningMap τ σ) = 0 := by omega
  rw [hz,mul_zero] at hm
  omega

/-- Multiplicity one produces a nonzero actual intertwiner of equal
finite-dimensional carriers, hence an actual representation equivalence. -/
theorem equiv_of_tensor_equiv_multiplicity_one
    (τ : Representation ℂ P V) [IsIrreducible τ] (σ : Representation ℂ P H)
    (e : Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) σ)
    (hm : Module.finrank ℂ (IntertwiningMap τ σ) = 1) :
    Nonempty (Representation.Equiv τ σ) := by
  have : Nontrivial (IntertwiningMap τ σ) := Module.nontrivial_of_finrank_pos
    (R := ℂ) (M := IntertwiningMap τ σ) (by rw [hm]; decide)
  obtain ⟨f,hf⟩ := exists_ne (0 : IntertwiningMap τ σ)
  have hi : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hd : Module.finrank ℂ V = Module.finrank ℂ H := by
    simpa only [Module.finrank_tensorProduct,hm,mul_one] using e.toLinearEquiv.finrank_eq
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨f.ofBijective ⟨hi,hs⟩⟩

/-- Irreducibility of the actual restriction follows when tensor
indecomposability has forced its actual multiplicity dimension to one. -/
theorem irreducible_of_tensor_equiv_multiplicity_one
    (τ : Representation ℂ P V) [IsIrreducible τ] (σ : Representation ℂ P H)
    (e : Representation.Equiv
      (τ.tprod (Representation.trivial ℂ P (IntertwiningMap τ σ))) σ)
    (hm : Module.finrank ℂ (IntertwiningMap τ σ) = 1) : IsIrreducible σ := by
  obtain ⟨f⟩ := equiv_of_tensor_equiv_multiplicity_one τ σ e hm
  apply (irreducible_iff_isSimpleModule_asModule σ).mpr
  exact IsSimpleModule.congr (asModuleEquivOfRepresentationEquiv f).symm

end
end AdditiveDichotomyRebuild.NativeNormalPRestrictionDimension
