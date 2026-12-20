import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary

/-! At doubled natural rank, three visible binary special unitary
factors exceed the defining-characteristic dimension. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeCFSGUnitaryModularDegrees
open CFSG.LieType.Universal.Unitary
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u

variable {K : Type} [Field K] [Finite K] [CharP K 2]
variable {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {r : ℕ}

/-- A visible normal factor remains visible on every nonzero slice
for any subgroup containing it, when the full module is irreducible. -/
private theorem normal_factor_visible_on_slice
    {A B C : Type} [Group A] [Group B] [Group C]
    (ρ : Representation K B V) [ρ.IsIrreducible]
    (i : A →* B) (j : C →* A) (S : Subrepresentation (ρ.comp i)) (hS : S ≠ ⊥)
    (hnormal : ∀ a : C, ∀ x : B, ∃ b : C, i (j a) * x = x * i (j b))
    (h : ∃ a : C, ρ (i (j a)) ≠ 1) :
    ∃ a : C, S.toRepresentation (j a) ≠ 1 := by
  by_contra! ht
  let fixed : Subrepresentation ρ :=
    { toSubmodule := Representation.invariants (ρ.comp (i.comp j))
      apply_mem_toSubmodule := by
        intro x v hv a
        change ρ (i (j a)) (ρ x v) = ρ x v
        obtain ⟨b,hb⟩ := hnormal a x
        rw [← Module.End.mul_apply,← ρ.map_mul,hb,ρ.map_mul,Module.End.mul_apply]
        exact congrArg (ρ x) (hv b) }
  have hle : S.toSubmodule ≤ fixed.toSubmodule := by
    intro v hv a
    exact congrArg Subtype.val
      (congrArg (fun f : Module.End K S.toSubmodule => f ⟨v,hv⟩) (ht a))
  have hfixed₀ : fixed ≠ ⊥ := by
    intro hbot
    apply hS
    apply Subrepresentation.toSubmodule_injective
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  have htop : fixed = ⊤ := (eq_bot_or_eq_top fixed).resolve_left hfixed₀
  obtain ⟨a,ha⟩ := h
  apply ha
  apply LinearMap.ext
  intro v
  have hv : v ∈ fixed.toSubmodule := by rw [htop]; trivial
  exact hv a

private theorem irreducible_triple_finrank_gt (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K ((StandardSU K r × StandardSU K r) × StandardSU K r) V)
    [ρ.IsIrreducible]
    (h₁ : ∃ a, ρ ((a,1),1) ≠ 1) (h₂ : ∃ a, ρ ((1,a),1) ≠ 1)
    (h₃ : ∃ a, ρ ((1,1),a) ≠ 1) :
    2*r < Module.finrank K V := by
  classical
  by_contra! hdim
  let G := StandardSU K r
  letI : Group.IsPerfect G := standardSU_perfect hK hr
  let i := MonoidHom.inl (G × G) G
  let left : Representation K (G × G) V := ρ.comp i
  let right : Representation K G V := ρ.comp (MonoidHom.inr (G × G) G)
  letI : Nontrivial V := IsSimpleModule.nontrivial K[(G × G) × G] ρ.asModule
  letI : Nontrivial left.asModule := inferInstanceAs (Nontrivial V)
  letI : IsArtinian K[G × G] left.asModule := isArtinian_of_tower K (by infer_instance)
  obtain ⟨Q,hQ⟩ := IsAtomic.exists_atom (Submodule K[G × G] left.asModule)
  let S := Subrepresentation.ofSubmodule' Q
  have hS : IsAtom S := (Subrepresentation.subrepresentationSubmoduleOrderIso.isAtom_iff S).mp hQ
  have hnorm₁ (a : G) (x : (G × G) × G) :
      ∃ b : G, i (MonoidHom.inl G G a) * x = x * i (MonoidHom.inl G G b) := by
    rcases x with ⟨⟨x,y⟩,z⟩
    refine ⟨x⁻¹*a*x,?_⟩
    change ((a*x,1*y),1*z) = ((x*(x⁻¹*a*x),y*1),z*1)
    simp [← mul_assoc]
  have hnorm₂ (a : G) (x : (G × G) × G) :
      ∃ b : G, i (MonoidHom.inr G G a) * x = x * i (MonoidHom.inr G G b) := by
    rcases x with ⟨⟨x,y⟩,z⟩
    refine ⟨y⁻¹*a*y,?_⟩
    change ((1*x,a*y),1*z) = ((x*1,y*(y⁻¹*a*y)),z*1)
    simp [← mul_assoc]
  have h₁S : ∃ a : G, S.toRepresentation (a,1) ≠ 1 :=
    normal_factor_visible_on_slice ρ i (MonoidHom.inl G G) S hS.1 hnorm₁ h₁
  have h₂S : ∃ a : G, S.toRepresentation (1,a) ≠ 1 :=
    normal_factor_visible_on_slice ρ i (MonoidHom.inr G G) S hS.1 hnorm₂ h₂
  have hSdim := unitary_product_finrank_ge hK hr S.toRepresentation h₁S h₂S
  have hSt : S = ⊤ := by
    by_contra hne
    have hsub : S.toSubmodule ≠ ⊤ := fun h => hne (Subrepresentation.toSubmodule_injective h)
    have hlt := Submodule.finrank_lt hsub
    omega
  letI : left.IsIrreducible := isSimpleOrder_iff_isAtom_top.mpr (hSt ▸ hS)
  have hcomm (a : G × G) (b : G) : Commute (left a) (right b) := by
    change ρ (a,1) * ρ (1,b) = ρ (1,b) * ρ (a,1)
    rw [← ρ.map_mul,← ρ.map_mul]
    simp
  let act : G →* left.IntertwiningMap left :=
    { toFun := fun b => ⟨right b,fun a => (hcomm a b).symm.eq⟩
      map_one' := IntertwiningMap.ext (right.map_one)
      map_mul' x y := IntertwiningMap.ext (right.map_mul x y) }
  let D := Module.End K[G × G] left.asModule
  letI : Finite V := Module.finite_of_finite K
  letI : Finite left.asModule := inferInstanceAs (Finite V)
  letI : Finite D := Finite.of_injective (fun f : D => (f : left.asModule → left.asModule))
    DFunLike.coe_injective
  letI : DivisionRing D := Module.End.instDivisionRing
  letI : Field D := littleWedderburn D
  let E : left.IntertwiningMap left ≃ₐ[K] D := IntertwiningMap.equivAlgEnd left
  obtain ⟨b,hb⟩ := h₃
  apply hb
  have hact := perfect_eq_one_of_commute act (fun x y => E.injective (by
    rw [map_mul,map_mul,mul_comm])) b
  exact congrArg IntertwiningMap.toLinearMap hact

/-- Three visible factors cannot act on a natural module of twice
their rank, even when the module is reducible in characteristic two. -/
theorem unitary_triple_finrank_gt (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K ((StandardSU K r × StandardSU K r) × StandardSU K r) V)
    (h₁ : ∃ a, ρ ((a,1),1) ≠ 1) (h₂ : ∃ a, ρ ((1,a),1) ≠ 1)
    (h₃ : ∃ a, ρ ((1,1),a) ≠ 1) :
    2*r < Module.finrank K V := by
  classical
  let G := StandardSU K r
  letI : Group.IsPerfect G := standardSU_perfect hK hr
  by_cases hirr : ρ.IsIrreducible
  · letI := hirr
    exact irreducible_triple_finrank_gt hK hr ρ h₁ h₂ h₃
  have hnontrivial : Nontrivial V := by
    by_contra h
    letI : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    obtain ⟨a,ha⟩ := h₁
    exact ha (LinearMap.ext fun _ => Subsingleton.elim _ _)
  letI := hnontrivial
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    intro he
    have hsub : (⊥ : Submodule K V) = ⊤ := congrArg Subrepresentation.toSubmodule he
    have hmem : v ∈ (⊥ : Submodule K V) := by rw [hsub]; trivial
    exact hv (by simpa using hmem)
  letI : Nontrivial (Subrepresentation ρ) := ⟨⊥,⊤,hbt⟩
  obtain ⟨S,hSb,hSt⟩ : ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
    by_contra! hnone
    exact hirr ⟨fun S => by
      by_cases h : S = ⊥
      · exact Or.inl h
      · exact Or.inr (hnone S h)⟩
  have hSlt : Module.finrank K S.toSubmodule < Module.finrank K V :=
    Submodule.finrank_lt (fun h => hSt (Subrepresentation.toSubmodule_injective h))
  have hQlt : Module.finrank K (V ⧸ S.toSubmodule) < Module.finrank K V := by
    letI : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
      (fun h => hSb (Subrepresentation.toSubmodule_injective h))
    have hpos : 0 < Module.finrank K S.toSubmodule := Module.finrank_pos
    have hdim := S.toSubmodule.finrank_quotient_add_finrank
    omega
  let i₁ := (MonoidHom.inl (G × G) G).comp (MonoidHom.inl G G)
  let i₂ := (MonoidHom.inl (G × G) G).comp (MonoidHom.inr G G)
  let i₃ := MonoidHom.inr (G × G) G
  let p₁₃ := ((MonoidHom.inl G G).comp (MonoidHom.fst G G)).prod (MonoidHom.snd G G)
  let p₂₃ := ((MonoidHom.inr G G).comp (MonoidHom.fst G G)).prod (MonoidHom.snd G G)
  rcases detects_sub_or_quotient ρ S i₁ h₁ with h₁S | h₁Q
  · rcases detects_sub_or_quotient ρ S i₂ h₂ with h₂S | h₂Q
    · exact (unitary_product_finrank_ge hK hr
        (S.toRepresentation.comp (MonoidHom.inl (G × G) G)) h₁S h₂S).trans_lt hSlt
    · rcases detects_sub_or_quotient ρ S i₃ h₃ with h₃S | h₃Q
      · exact (unitary_product_finrank_ge hK hr (S.toRepresentation.comp p₁₃) h₁S h₃S).trans_lt hSlt
      · exact (unitary_product_finrank_ge hK hr (S.quotient.comp p₂₃) h₂Q h₃Q).trans_lt hQlt
  · rcases detects_sub_or_quotient ρ S i₂ h₂ with h₂S | h₂Q
    · rcases detects_sub_or_quotient ρ S i₃ h₃ with h₃S | h₃Q
      · exact (unitary_product_finrank_ge hK hr (S.toRepresentation.comp p₂₃) h₂S h₃S).trans_lt hSlt
      · exact (unitary_product_finrank_ge hK hr (S.quotient.comp p₁₃) h₁Q h₃Q).trans_lt hQlt
    · exact (unitary_product_finrank_ge hK hr
        (S.quotient.comp (MonoidHom.inl (G × G) G)) h₁Q h₂Q).trans_lt hQlt

/-- Apply the same bound to two independent cores in each of the two
physical blocks, using three of the four visible copies. -/
theorem unitary_four_finrank_gt (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K ((StandardSU K r × StandardSU K r) ×
      (StandardSU K r × StandardSU K r)) V)
    (h₁ : ∃ a, ρ ((a,1),(1,1)) ≠ 1) (h₂ : ∃ a, ρ ((1,a),(1,1)) ≠ 1)
    (h₃ : ∃ a, ρ ((1,1),(a,1)) ≠ 1) :
    2*r < Module.finrank K V := by
  let G := StandardSU K r
  let f := (MonoidHom.fst (G × G) G).prod
    ((MonoidHom.inl G G).comp (MonoidHom.snd (G × G) G))
  exact unitary_triple_finrank_gt hK hr (ρ.comp f) h₁ h₂ h₃

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
