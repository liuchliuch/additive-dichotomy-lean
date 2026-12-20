import AdditiveDichotomyRebuild.NativeResidualTensorFactorsIsotypic
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsDimension
import AdditiveDichotomyRebuild.MutualCommutantMultiplicity

/-! The recursive ordinary tensor step for an actual irreducible action of
an external product.  The simple type and the remaining irreducible Hom
action are constructed internally. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesBinary
open Representation NativeResidualTensorFactorsIsotypic NativeNormalPRestrictionTensor
open MutualCommutantMultiplicity NativeNormalPRestrictionDimension
open scoped TensorProduct MonoidAlgebra
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G H V : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev leftSubgroup (G H : Type*) [Group G] [Group H] : Subgroup (G × H) :=
  (MonoidHom.snd G H).ker

def leftEquiv : G ≃* leftSubgroup G H where
  toFun g := ⟨(g,1), rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext rfl (by simpa using x.property.symm)
  map_mul' _ _ := by ext <;> simp

theorem left_sup_centralizer : leftSubgroup G H ⊔
    Subgroup.centralizer (leftSubgroup G H : Set (G × H)) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  have h1 : (x.1, (1 : H)) ∈ leftSubgroup G H := rfl
  have h2 : ((1 : G), x.2) ∈
      Subgroup.centralizer (leftSubgroup G H : Set (G × H)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy2 : y.2 = 1 := hy
    exact Prod.ext (by simp) (by simp [hy2])
  simpa using (leftSubgroup G H ⊔
    Subgroup.centralizer (leftSubgroup G H : Set (G × H))).mul_mem
      ((show leftSubgroup G H ≤ leftSubgroup G H ⊔
        Subgroup.centralizer (leftSubgroup G H : Set (G × H)) from le_sup_left) h1)
      ((show Subgroup.centralizer (leftSubgroup G H : Set (G × H)) ≤
        leftSubgroup G H ⊔ Subgroup.centralizer (leftSubgroup G H : Set (G × H))
          from le_sup_right) h2)

theorem rightCommutes (ρ : Representation ℂ (G × H) V) :
    ActionsCommute (ρ.comp (MonoidHom.inr G H))
      (ρ.comp (leftSubgroup G H).subtype) := by
  intro h p
  change ρ (1,h) * ρ p.val = ρ p.val * ρ (1,h)
  rw [← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (by have hp : p.val.2 = 1 := p.property; simp [hp])

variable (ρ : Representation ℂ (G × H) V)
variable (S : Subrepresentation (ρ.comp (leftSubgroup G H).subtype))

abbrev multiplicity := IntertwiningMap S.toRepresentation
  (ρ.comp (leftSubgroup G H).subtype)

abbrev rightMultiplicity : Representation ℂ H (multiplicity ρ S) :=
  multiplicityRepresentation (ρ.comp (MonoidHom.inr G H))
    (ρ.comp (leftSubgroup G H).subtype) (rightCommutes ρ) S.toRepresentation

abbrev leftSimple : Representation ℂ G S.toSubmodule :=
  S.toRepresentation.comp (leftEquiv (G := G) (H := H)).toMonoidHom

/-- The simultaneous product action on the very same evaluation tensor. -/
def externalTensor : Representation ℂ (G × H)
    (S.toSubmodule ⊗[ℂ] multiplicity ρ S) :=
  Representation.tprod ((leftSimple ρ S).comp (MonoidHom.fst G H))
    ((rightMultiplicity ρ S).comp (MonoidHom.snd G H))

theorem evaluate_external (g : G) (h : H) (v : S.toSubmodule)
    (f : multiplicity ρ S) :
    ((rightMultiplicity ρ S h) f) ((leftSimple ρ S g) v) = ρ (g,h) (f v) := by
  change ρ (1,h) (f (S.toRepresentation (leftEquiv g) v)) = _
  rw [show f (S.toRepresentation (leftEquiv g) v) = ρ (g,1) (f v) from
    congrArg (fun A : S.toSubmodule →ₗ[ℂ] V => A v) (f.isIntertwining' (leftEquiv g))]
  change (ρ (1,h) * ρ (g,1)) (f v) = _
  rw [← map_mul]
  simp

/-- Joint irreducibility forces the actual postcomposition action on the
remaining Hom space to be irreducible. No multiplicity certificate is used. -/
theorem rightMultiplicity_irreducible [IsIrreducible ρ]
    [IsIrreducible S.toRepresentation]
    (E : Representation.Equiv
      (S.toRepresentation.tprod (Representation.trivial ℂ (leftSubgroup G H)
        (multiplicity ρ S))) (ρ.comp (leftSubgroup G H).subtype))
    (hE : ∀ v f, E (v ⊗ₜ[ℂ] f) = f v) :
    IsIrreducible (rightMultiplicity ρ S) := by
  classical
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G × H] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial S.toRepresentation.asModule :=
    IsSimpleModule.nontrivial ℂ[leftSubgroup G H] S.toRepresentation.asModule
  have : Nontrivial S.toSubmodule := S.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
  have hp := multiplicity_pos_of_tensor_equiv S.toRepresentation
    (ρ.comp (leftSubgroup G H).subtype) E
  have : Nontrivial (multiplicity ρ S) := Module.finrank_pos_iff.mp hp
  have hbt : (⊥ : Subrepresentation (rightMultiplicity ρ S)) ≠ ⊤ := by
    intro he
    obtain ⟨f,hf⟩ := exists_ne (0 : multiplicity ρ S)
    have hm : f ∈ (⊥ : Subrepresentation (rightMultiplicity ρ S)) := by rw [he]; trivial
    exact hf hm
  have : Nontrivial (Subrepresentation (rightMultiplicity ρ S)) := ⟨⟨⊥,⊤,hbt⟩⟩
  refine ⟨?_⟩
  intro T
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  let R : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {y | ∃ f ∈ T, ∃ v, f v = y}
      apply_mem_toSubmodule := by
        rintro ⟨g,h⟩ y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨f,hf,v,rfl⟩ := hy
          apply Submodule.subset_span
          exact ⟨rightMultiplicity ρ S h f,T.apply_mem_toSubmodule h hf,
            leftSimple ρ S g v,evaluate_external ρ S g h v f⟩
        | zero => simp
        | add x y hx hy ix iy => simpa using add_mem ix iy
        | smul c x hx ih => simpa using Submodule.smul_mem _ c ih }
  have hR : R ≠ ⊥ := by
    intro hz
    apply hT
    apply le_bot_iff.mp
    intro f hf
    change f = 0
    ext v
    have hv : f v ∈ R := Submodule.subset_span ⟨f,hf,v,rfl⟩
    rw [hz] at hv
    exact hv
  have htop : R = ⊤ := (eq_bot_or_eq_top R).resolve_left hR
  obtain ⟨v₀,hv₀⟩ := exists_ne (0 : S.toSubmodule)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
  let C : (S.toSubmodule ⊗[ℂ] multiplicity ρ S) →ₗ[ℂ] multiplicity ρ S :=
    (TensorProduct.lid ℂ (multiplicity ρ S)).toLinearMap ∘ₗ
      TensorProduct.map φ LinearMap.id
  let F : V →ₗ[ℂ] multiplicity ρ S := C ∘ₗ E.toLinearEquiv.symm.toLinearMap
  have hF (v : S.toSubmodule) (f : multiplicity ρ S) : F (f v) = φ v • f := by
    change C (E.toLinearEquiv.symm (f v)) = _
    rw [← hE v f]
    change C (E.toLinearEquiv.symm (E.toLinearEquiv (v ⊗ₜ[ℂ] f))) = _
    rw [E.toLinearEquiv.symm_apply_apply]
    simp [C]
  apply top_unique
  intro f _
  have hm : f v₀ ∈ R.toSubmodule := by change f v₀ ∈ R; rw [htop]; trivial
  have hspan : ∀ y ∈ R.toSubmodule, F y ∈ T.toSubmodule := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,hg,v,rfl⟩ := hy
      rw [hF]
      exact T.toSubmodule.smul_mem _ hg
    | zero => simpa using T.toSubmodule.zero_mem
    | add x y hx hy ix iy => simpa using T.toSubmodule.add_mem ix iy
    | smul c x hx ih => simpa using T.toSubmodule.smul_mem c ih
  change f ∈ T.toSubmodule
  simpa [hF,hφ] using hspan (f v₀) hm

/-- The ordinary product decomposition, including irreducibility of both
internally constructed actions and literal tensor evaluation. -/
theorem exists_binary_tensor [Fintype G] [Fintype H] [IsIrreducible ρ] :
    ∃ S : Subrepresentation (ρ.comp (leftSubgroup G H).subtype),
      IsIrreducible S.toRepresentation ∧ IsIrreducible (rightMultiplicity ρ S) ∧
      ∃ E : Representation.Equiv (externalTensor ρ S) ρ,
        ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  classical
  let P := leftSubgroup G H
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G × H] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have : Nontrivial (Representation.asModule (ρ.comp P.subtype)) :=
    (Representation.asModuleEquiv (ρ.comp P.subtype)).symm.injective.nontrivial
  have : NeZero (Nat.card P : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := P)).ne'⟩
  obtain ⟨T,hT⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[P]
    (Representation.asModule (ρ.comp P.subtype))
  let S := Subrepresentation.ofSubmodule' T
  have hS : IsIrreducible S.toRepresentation :=
    CompleteMultiplicityTypes.irreducible_of_simple_submodule (ρ.comp P.subtype) T
  have := hS
  let E := tensorEvaluationEquiv S.toRepresentation (ρ.comp P.subtype)
    (fun Q hQ => central_product_constituents_equiv P ρ left_sup_centralizer S Q hS hQ)
  have hEval : ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by intros; rfl
  refine ⟨S,hS,rightMultiplicity_irreducible ρ S E hEval,?_,?_⟩
  · exact
      { toLinearEquiv := E.toLinearEquiv
        isIntertwining' := by
          rintro ⟨g,h⟩
          apply TensorProduct.ext
          ext v f
          exact evaluate_external ρ S g h v f }
  · exact hEval

end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesBinary
