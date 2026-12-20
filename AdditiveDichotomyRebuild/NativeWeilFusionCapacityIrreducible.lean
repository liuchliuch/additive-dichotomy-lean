import AdditiveDichotomyRebuild.NativeWeilFusionCapacityModule

/-! A simple module for a product with two visible factors has room for
two copies of a nontrivial simple module for the first factor. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation
open scoped MonoidAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {k A B : Type*} [Field k] [Finite k] [Group A] [Group B]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def reprSubmoduleEquiv {ρ : Representation k A V} (S : Subrepresentation ρ) :
    S.toRepresentation.asModule ≃ₗ[k[A]] S.asSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    let i : S.toRepresentation.IntertwiningMap ρ :=
      ⟨S.toSubmodule.subtype, fun _ => rfl⟩
    apply Subtype.ext
    exact (IntertwiningMap.equivLinearMapAsModule S.toRepresentation ρ i).map_smul a x

/-- No simplicity of a restricted module is assumed. Its simple submodule
is chosen using finite dimensionality and transported by the other factor. -/
theorem irreducible_product_finrank_ge [Group.IsPerfect B] {m : ℕ}
    (hdegree : ∀ {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k A W) [σ.IsIrreducible], (∃ a, σ a ≠ 1) → m ≤ Module.finrank k W)
    (ρ : Representation k (A × B) V) [ρ.IsIrreducible]
    (hA : ∃ a : A, ρ (a, 1) ≠ 1) (hB : ∃ b : B, ρ (1, b) ≠ 1) :
    2 * m ≤ Module.finrank k V := by
  classical
  by_contra! hd
  let left : Representation k A V := ρ.comp (MonoidHom.inl A B)
  let right : Representation k B V := ρ.comp (MonoidHom.inr A B)
  have hcomm (a : A) (b : B) : Commute (left a) (right b) := by
    change ρ (a, 1) * ρ (1, b) = ρ (1, b) * ρ (a, 1)
    rw [← ρ.map_mul, ← ρ.map_mul]
    simp
  let hV : Nontrivial V := IsSimpleModule.nontrivial k[A × B] ρ.asModule
  let : Nontrivial left.asModule := hV
  let : IsArtinian k[A] left.asModule := isArtinian_of_tower k (by infer_instance)
  obtain ⟨Q, hQ⟩ := IsAtomic.exists_atom (Submodule k[A] left.asModule)
  let S := Subrepresentation.ofSubmodule' Q
  have hS : IsAtom S := (Subrepresentation.subrepresentationSubmoduleOrderIso.isAtom_iff S).mp hQ
  let : IsSimpleModule k[A] S.asSubmodule := isSimpleModule_iff_isAtom.mpr hQ
  let : S.toRepresentation.IsIrreducible :=
    (irreducible_iff_isSimpleModule_asModule S.toRepresentation).mpr
      (IsSimpleModule.congr (reprSubmoduleEquiv S))

  let fixed : Subrepresentation ρ :=
    { toSubmodule := left.invariants
      apply_mem_toSubmodule := by
        intro x v hv a
        change ρ (a, 1) (ρ x v) = ρ x v
        have hx : (a, (1 : B)) * x = x * (x.1⁻¹ * a * x.1, 1) := by
          ext <;> simp [← mul_assoc]
        rw [← Module.End.mul_apply, ← ρ.map_mul, hx, ρ.map_mul, Module.End.mul_apply]
        exact congrArg (ρ x) (hv (x.1⁻¹ * a * x.1)) }
  have hSn : ∃ a, S.toRepresentation a ≠ 1 := by
    by_contra! htriv
    have hle : S.toSubmodule ≤ fixed.toSubmodule := by
      intro v hv a
      exact congrArg Subtype.val
        (congrArg (fun f : Module.End k S.toSubmodule => f ⟨v, hv⟩) (htriv a))
    have hnf : fixed ≠ ⊥ := by
      intro hf
      apply hS.1
      apply Subrepresentation.toSubmodule_injective
      exact le_bot_iff.mp (by simpa [hf] using hle)
    have hf : fixed = ⊤ := (eq_bot_or_eq_top fixed).resolve_left hnf
    obtain ⟨a, ha⟩ := hA
    apply ha
    apply LinearMap.ext
    intro v
    have hv : v ∈ fixed.toSubmodule := by rw [hf]; trivial
    exact hv a
  have hSdim := hdegree S.toRepresentation hSn

  let image (b : B) : Subrepresentation left :=
    { toSubmodule := S.toSubmodule.map (right b)
      apply_mem_toSubmodule := by
        intro a v hv
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
        exact Submodule.mem_map.mpr ⟨left a w, S.apply_mem_toSubmodule a hw,
          DFunLike.congr_fun (hcomm a b).symm.eq w⟩ }
  have hdim (b : B) : Module.finrank k (image b).toSubmodule = Module.finrank k S.toSubmodule := by
    have hb : Function.Injective (right b) := (LinearMap.GeneralLinearGroup.toLinearEquiv (right.asGroupHom b)).injective
    exact (S.toSubmodule.equivMapOfInjective _ hb).finrank_eq.symm
  have himage (b : B) : image b = S := by
    by_contra hn
    have hlt : S ⊓ image b < S := lt_of_le_of_ne inf_le_left (fun h => by
      apply hn
      apply Subrepresentation.toSubmodule_injective
      have hle : S ≤ image b := inf_eq_left.mp h
      exact (Submodule.eq_of_le_of_finrank_eq hle (hdim b).symm).symm)
    have hdis : Disjoint S.toSubmodule (image b).toSubmodule := by
      rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule (hS.2 _ hlt)
    have he := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule (image b).toSubmodule
    rw [hdis.eq_bot, finrank_bot, add_zero, hdim] at he
    have hu := Submodule.finrank_le (S.toSubmodule ⊔ (image b).toSubmodule)
    omega
  let T : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := by
        rintro ⟨a, b⟩ v hv
        have he : ρ (a, b) = left a * right b := by
          change ρ (a, b) = ρ (a, 1) * ρ (1, b)
          rw [← ρ.map_mul]
          simp
        rw [he, Module.End.mul_apply]
        apply S.apply_mem_toSubmodule a
        have hm : right b v ∈ (image b).toSubmodule := Submodule.mem_map_of_mem hv
        rwa [himage] at hm }
  have hnt : T ≠ ⊥ := fun ht => hS.1
    (Subrepresentation.toSubmodule_injective (congrArg (fun X : Subrepresentation ρ => X.toSubmodule) ht))
  have htop : S = ⊤ := Subrepresentation.toSubmodule_injective
    (congrArg (fun X : Subrepresentation ρ => X.toSubmodule) ((eq_bot_or_eq_top T).resolve_left hnt))
  let : left.IsIrreducible := isSimpleOrder_iff_isAtom_top.mpr (htop ▸ hS)

  let act : B →* left.IntertwiningMap left :=
    { toFun := fun b => ⟨right b, fun a => (hcomm a b).symm.eq⟩
      map_one' := IntertwiningMap.ext (right.map_one)
      map_mul' x y := IntertwiningMap.ext (right.map_mul x y) }
  let D := Module.End k[A] left.asModule
  let : Finite V := Module.finite_of_finite k
  let : Finite left.asModule := inferInstanceAs (Finite V)
  let : Finite D := Finite.of_injective (fun f : D => (f : left.asModule → left.asModule))
    DFunLike.coe_injective
  let : DivisionRing D := Module.End.instDivisionRing
  let : Field D := littleWedderburn D
  let E : left.IntertwiningMap left ≃ₐ[k] D := IntertwiningMap.equivAlgEnd left
  obtain ⟨b, hb⟩ := hB
  apply hb
  have hact := perfect_eq_one_of_commute act (fun x y => E.injective (by
    rw [map_mul, map_mul, mul_comm])) b
  exact congrArg IntertwiningMap.toLinearMap hact

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
