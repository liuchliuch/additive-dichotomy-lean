import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Four visible defining-characteristic factors require four copies of the
minimum degree. The multiplicity of an irreducible restriction is measured
over its finite Schur field. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCapacity

open Representation NativeCFSGModularSections NativeCFSGUnitaryModularDegrees
open CFSG.LieType.Universal.Unitary
open scoped MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [Finite K] [CharP K 2]
variable {r : ℕ}

private theorem extension_unitary_module_finrank_ge
    {D W : Type} [Field D] [CharP D 2] [Algebra K D]
    [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (σ : Representation D (StandardSU K r) W) (hσ : ∃ g, σ g ≠ 1) :
    r ≤ Module.finrank D W := by
  letI := standardSU_perfect hK hr
  have hnt : ¬ σ.IsTrivial := fun h => by
    obtain ⟨g,hg⟩ := hσ
    exact hg (isTrivial_def σ g)
  obtain ⟨S⟩ := perfect_nontrivial_action_has_irreducible_section σ hnt
  letI := S.irreducible
  have hS : HasNontrivialAction S.action := by
    unfold HasNontrivialAction
    by_contra! ht
    apply S.nontrivial
    exact ⟨fun g => LinearMap.ext (ht g)⟩
  exact (irreducible_finrank_ge_n hK hr S.action hS).trans S.dimension_le

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private abbrev coordinate (G : Type) [Group G] (i : ι) : G →* (ι → G) :=
  MonoidHom.mulSingle (fun _ : ι => G) i

private def eraseCoordinate (G : Type) [Group G] (i : ι) : (ι → G) →* (ι → G) where
  toFun x j := if j = i then 1 else x j
  map_one' := by funext j; by_cases h : j = i <;> simp [h]
  map_mul' x y := by funext j; by_cases h : j = i <;> simp [h]

/-- An irreducible module visible on two coordinates has multiplicative degree
at least the square of the minimum simple degree. -/
theorem irreducible_coordinate_finrank_ge_sq
    (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K (ι → StandardSU K r) V) [ρ.IsIrreducible]
    {i j : ι} (hij : i ≠ j)
    (hi : ∃ a, ρ (coordinate (StandardSU K r) i a) ≠ 1)
    (hj : ∃ a, ρ (coordinate (StandardSU K r) j a) ≠ 1) :
    r * r ≤ Module.finrank K V := by
  classical
  let G := StandardSU K r
  let R := K[G]
  let I := coordinate G i
  let J := coordinate G j
  let C := eraseCoordinate G i
  let left : Representation K G V := ρ.comp I
  let eV := left.asModuleEquiv
  have hsplit (x : ι → G) : I (x i) * C x = x := by
    funext l
    by_cases h : l = i
    · subst l
      simp [I,C,coordinate,eraseCoordinate,Pi.mul_apply]
    · simp [I,C,coordinate,eraseCoordinate,Pi.mul_apply,h,Ne.symm h]
  have hcomm (x : ι → G) (a : G) : Commute (ρ (C x)) (left a) := by
    change ρ (C x) * ρ (I a) = ρ (I a) * ρ (C x)
    rw [← ρ.map_mul,← ρ.map_mul]
    apply congrArg ρ
    funext l
    by_cases h : l = i
    · subst l
      simp [I,C,coordinate,eraseCoordinate,Pi.mul_apply]
    · simp [I,C,coordinate,eraseCoordinate,Pi.mul_apply,h,Ne.symm h]
  let act : (ι → G) →* left.IntertwiningMap left :=
    { toFun := fun x => ⟨ρ (C x),fun a => (hcomm x a).eq⟩
      map_one' := IntertwiningMap.ext ((ρ.comp C).map_one)
      map_mul' x y := IntertwiningMap.ext ((ρ.comp C).map_mul x y) }
  let op : (ι → G) →* Module.End R left.asModule :=
    (IntertwiningMap.equivAlgEnd (ρ := left)).toMonoidHom.comp act
  have hop (x : ι → G) (v : left.asModule) :
      eV (op x v) = ρ (C x) (eV v) := rfl
  letI : Nontrivial V := IsSimpleModule.nontrivial K[ι → G] ρ.asModule
  letI : Nontrivial left.asModule := inferInstanceAs (Nontrivial V)
  letI : IsArtinian R left.asModule := isArtinian_of_tower K (by infer_instance)
  obtain ⟨Q,hQ⟩ := IsAtomic.exists_atom (Submodule R left.asModule)
  letI : IsSimpleModule R Q := isSimpleModule_iff_isAtom.mpr hQ
  let T := isotypicComponent R left.asModule Q
  let S : Subrepresentation ρ :=
    { toSubmodule := (T.restrictScalars K).map eV.toLinearMap
      apply_mem_toSubmodule := by
        intro x v hv
        obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
        have hCu : op x u ∈ T :=
          (Submodule.IsFullyInvariant.isotypicComponent R left.asModule Q) (op x) hu
        refine Submodule.mem_map.mpr
          ⟨MonoidAlgebra.of K G (x i) • op x u,T.smul_mem _ hCu,?_⟩
        change eV (MonoidAlgebra.of K G (x i) • op x u) = ρ x (eV u)
        rw [left.asModuleEquiv_map_smul,left.asAlgebraHom_of,hop]
        change ρ (I (x i)) (ρ (C x) (eV u)) = ρ x (eV u)
        rw [← Module.End.mul_apply,← ρ.map_mul,hsplit] }
  have hSb : S ≠ ⊥ := by
    intro hb
    obtain ⟨u,hu,hun⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.ne_bot
    have huT : u ∈ T := Q.le_isotypicComponent hu
    have huS : eV u ∈ S.toSubmodule := Submodule.mem_map_of_mem huT
    rw [hb] at huS
    change eV u ∈ (⊥ : Submodule K V) at huS
    exact hun (eV.injective (by simpa using huS))
  have hSt : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hSb
  have hTt : T = ⊤ := by
    apply top_unique
    intro v _
    have hv : eV v ∈ S.toSubmodule := by rw [hSt]; trivial
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
    exact (eV.injective he) ▸ hu
  letI : Finite V := Module.finite_of_finite K
  letI : Finite left.asModule := inferInstanceAs (Finite V)
  letI : Finite Q := Finite.of_injective (fun u : Q => u.val) Subtype.val_injective
  letI : Module.Finite K Q := Module.Finite.of_finite
  letI : Finite T := Finite.of_injective (fun u : T => u.val) Subtype.val_injective
  letI : Module.Finite R T := Module.Finite.of_finite
  obtain ⟨m,⟨eT⟩⟩ :=
    (IsIsotypicOfType.isotypicComponent R left.asModule Q).linearEquiv_fun
  let e : left.asModule ≃ₗ[R] (Fin m → Q) :=
    (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hTt.symm)).trans eT
  let D := Module.End R Q
  letI : Finite D :=
    Finite.of_injective (fun f : D => (f : Q → Q)) DFunLike.coe_injective
  letI : DivisionRing D := Module.End.instDivisionRing
  letI : Field D := littleWedderburn D
  letI : Algebra K D := inferInstance
  letI : CharP D 2 := charP_of_injective_algebraMap (algebraMap K D).injective 2
  letI : Module.Finite D (Fin m → D) := Module.Finite.of_finite
  let z : Module.End R left.asModule ≃+* Module.End D (Fin m → D) :=
    e.conjRingEquiv.trans ((endVecRingEquivMatrixEnd (Fin m) R Q).trans
      ((Matrix.toLinAlgEquiv' (n := Fin m) (R := D)).toRingEquiv))
  let other : Representation D G (Fin m → D) := z.toMonoidHom.comp (op.comp J)
  have hCj (a : G) : C (J a) = J a := by
    funext l
    by_cases h : l = i
    · subst l
      simp [C,J,coordinate,eraseCoordinate,hij,Ne.symm hij]
    · simp [C,eraseCoordinate,h]
  obtain ⟨b,hb⟩ := hj
  have hother : other b ≠ 1 := by
    intro ho
    have he : op (J b) = 1 := z.injective (ho.trans z.map_one.symm)
    apply hb
    apply LinearMap.ext
    intro v
    have hv := hop (J b) (eV.symm v)
    rw [he,hCj,eV.apply_symm_apply] at hv
    exact hv.symm
  have hm := extension_unitary_module_finrank_ge hK hr other ⟨b,hother⟩
  rw [Module.finrank_pi,Fintype.card_fin] at hm

  let q : Representation K G (RestrictScalars K R Q) :=
    Representation.ofModule (k := K) (G := G) Q
  letI : q.IsIrreducible :=
    (Representation.isSimpleModule_iff_irreducible_ofModule (k := K) (G := G) Q).mp inferInstance
  let eQ : RestrictScalars K R Q ≃ₗ[K] Q :=
    { RestrictScalars.addEquiv K R Q with
      map_smul' := by
        intro a v
        change algebraMap K R a • RestrictScalars.addEquiv K R Q v =
          a • RestrictScalars.addEquiv K R Q v
        exact IsScalarTower.algebraMap_smul R a _ }
  have hqAction (a : G) (v : RestrictScalars K R Q) :
      eQ (q a v) = MonoidAlgebra.of K G a • eQ v := by
    rfl
  have hq : HasNontrivialAction q := by
    unfold HasNontrivialAction
    by_contra! ht
    obtain ⟨a,ha⟩ := hi
    apply ha
    apply LinearMap.ext
    intro v
    change left a v = v
    apply eV.symm.injective
    apply e.injective
    rw [left.asModuleEquiv_symm_map_rho,map_smul]
    funext l
    have hv := hqAction a (eQ.symm (e (eV.symm v) l))
    rw [ht a,eQ.apply_symm_apply] at hv
    exact hv.symm
  have hqdim := irreducible_finrank_ge_n hK hr q hq
  rw [eQ.finrank_eq] at hqdim
  have hdim : Module.finrank K V = m * Module.finrank K Q := by
    calc
      _ = Module.finrank K left.asModule := eV.finrank_eq.symm
      _ = Module.finrank K (Fin m → Q) := (e.restrictScalars K).finrank_eq
      _ = _ := by simp [Module.finrank_pi_fintype]
  rw [hdim]
  exact Nat.mul_le_mul hm hqdim

/-- Every selected visible factor contributes its minimum degree. For at
most four factors the irreducible case with two visible factors uses the
multiplicative bound, and invariant subquotients split the count. -/
private theorem visible_coordinate_finrank_ge (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K (ι → StandardSU K r) V)
    (s : Finset ι) (hs : s.card ≤ 4)
    (hvis : ∀ i ∈ s, ∃ a, ρ (coordinate (StandardSU K r) i a) ≠ 1) :
    s.card * r ≤ Module.finrank K V := by
  classical
  let G := StandardSU K r
  letI : Group.IsPerfect G := standardSU_perfect hK hr
  suffices main : ∀ d : ℕ, ∀ {W : Type} [AddCommGroup W] [Module K W]
      [FiniteDimensional K W] (σ : Representation K (ι → G) W),
      Module.finrank K W = d → ∀ t : Finset ι, t.card ≤ 4 →
      (∀ i ∈ t, ∃ a, σ (coordinate G i a) ≠ 1) → t.card * r ≤ d by
    exact main _ ρ rfl s hs hvis
  intro d
  induction d using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ σ hn t ht hseen
    by_cases hz : t.card = 0
    · simp [hz]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    by_cases hone : t.card = 1
    · have hd := unitary_module_finrank_ge hK hr (σ.comp (coordinate G i)) (hseen i hi)
      simpa [hone,hn] using hd
    by_cases hirr : σ.IsIrreducible
    · letI := hirr
      obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
      have hd := irreducible_coordinate_finrank_ge_sq hK hr σ hij (hseen i hi) (hseen j hj)
      exact (Nat.mul_le_mul_right r (show t.card ≤ r by omega)).trans (hd.trans_eq hn)
    have hnt : Nontrivial W := by
      by_contra h
      letI : Subsingleton W := not_nontrivial_iff_subsingleton.mp h
      obtain ⟨a,ha⟩ := hseen i hi
      exact ha (LinearMap.ext fun _ => Subsingleton.elim _ _)
    letI := hnt
    have hbt : (⊥ : Subrepresentation σ) ≠ ⊤ := by
      obtain ⟨v,hv⟩ := exists_ne (0 : W)
      intro he
      have he' : (⊥ : Submodule K W) = ⊤ := congrArg Subrepresentation.toSubmodule he
      have hm : v ∈ (⊥ : Submodule K W) := he'.symm ▸ Submodule.mem_top
      exact hv (by simpa using hm)
    letI : Nontrivial (Subrepresentation σ) := ⟨⊥,⊤,hbt⟩
    obtain ⟨S,hSb,hSt⟩ : ∃ S : Subrepresentation σ, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! hnone
      exact hirr ⟨fun S => by
        by_cases hb : S = ⊥
        · exact Or.inl hb
        · exact Or.inr (hnone S hb)⟩
    have hdim := S.toSubmodule.finrank_quotient_add_finrank
    have hSlt : Module.finrank K S.toSubmodule < n := by
      rw [← hn]
      exact Submodule.finrank_lt (fun h => hSt (Subrepresentation.toSubmodule_injective h))
    have hQlt : Module.finrank K (W ⧸ S.toSubmodule) < n := by
      letI : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
        (fun h => hSb (Subrepresentation.toSubmodule_injective h))
      have hp : 0 < Module.finrank K S.toSubmodule := Module.finrank_pos
      omega
    let seenS (i : ι) := ∃ a, S.toRepresentation (coordinate G i a) ≠ 1
    let tS := t.filter seenS
    let tQ := t.filter fun i => ¬ seenS i
    have hcard : tS.card + tQ.card = t.card :=
      Finset.card_filter_add_card_filter_not (s := t) seenS
    have hSseen (i : ι) (hi : i ∈ tS) : seenS i := (Finset.mem_filter.mp hi).2
    have hQseen (i : ι) (hi : i ∈ tQ) : ∃ a, S.quotient (coordinate G i a) ≠ 1 := by
      have hh := Finset.mem_filter.mp hi
      exact (detects_sub_or_quotient σ S (coordinate G i) (hseen i hh.1)).resolve_left hh.2
    have hl := ih _ hSlt S.toRepresentation rfl tS
      ((Finset.card_le_card (Finset.filter_subset seenS t)).trans ht) hSseen
    have hq := ih _ hQlt S.quotient rfl tQ
      ((Finset.card_le_card (Finset.filter_subset (fun i => ¬seenS i) t)).trans ht) hQseen
    rw [← hcard,Nat.add_mul]
    omega

/-- Four visible factors in two paired blocks require natural degree at
least four times their common rank. -/
theorem unitary_four_finrank_ge (hK : Nat.card K = 4) (hr : 5 ≤ r)
    (ρ : Representation K ((StandardSU K r × StandardSU K r) ×
      (StandardSU K r × StandardSU K r)) V)
    (h₁ : ∃ a, ρ ((a,1),(1,1)) ≠ 1) (h₂ : ∃ a, ρ ((1,a),(1,1)) ≠ 1)
    (h₃ : ∃ a, ρ ((1,1),(a,1)) ≠ 1) (h₄ : ∃ a, ρ ((1,1),(1,a)) ≠ 1) :
    4*r ≤ Module.finrank K V := by
  let G := StandardSU K r
  let f : (Fin 4 → G) →* ((G × G) × (G × G)) :=
    { toFun := fun x => ((x 0,x 1),(x 2,x 3))
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hv (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) :
      ∃ a, (ρ.comp f) (coordinate G i a) ≠ 1 := by
    fin_cases i
    · obtain ⟨a,ha⟩ := h₁
      refine ⟨a,?_⟩
      change ρ (((coordinate G (0 : Fin 4) a) 0,(coordinate G (0 : Fin 4) a) 1),
        ((coordinate G (0 : Fin 4) a) 2,(coordinate G (0 : Fin 4) a) 3)) ≠ 1
      simpa [coordinate] using ha
    · obtain ⟨a,ha⟩ := h₂
      refine ⟨a,?_⟩
      change ρ (((coordinate G (1 : Fin 4) a) 0,(coordinate G (1 : Fin 4) a) 1),
        ((coordinate G (1 : Fin 4) a) 2,(coordinate G (1 : Fin 4) a) 3)) ≠ 1
      simpa [coordinate] using ha
    · obtain ⟨a,ha⟩ := h₃
      refine ⟨a,?_⟩
      change ρ (((coordinate G (2 : Fin 4) a) 0,(coordinate G (2 : Fin 4) a) 1),
        ((coordinate G (2 : Fin 4) a) 2,(coordinate G (2 : Fin 4) a) 3)) ≠ 1
      simpa [coordinate] using ha
    · obtain ⟨a,ha⟩ := h₄
      refine ⟨a,?_⟩
      change ρ (((coordinate G (3 : Fin 4) a) 0,(coordinate G (3 : Fin 4) a) 1),
        ((coordinate G (3 : Fin 4) a) 2,(coordinate G (3 : Fin 4) a) 3)) ≠ 1
      simpa [coordinate] using ha
  have hd := visible_coordinate_finrank_ge hK hr (ρ.comp f) Finset.univ (by simp) hv
  simpa using hd

end

end AdditiveDichotomyRebuild.NativeWeilFusionCapacity
