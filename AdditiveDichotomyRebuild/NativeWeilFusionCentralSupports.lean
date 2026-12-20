import AdditiveDichotomyRebuild.NativeWeilFusionCapacityFour
import AdditiveDichotomyRebuild.NativeCyclicWeilCentralSupport

/-! Actual moved spaces of the cubic centers of placed unitary cores
in a natural module of small dimension. -/
namespace AdditiveDichotomyRebuild.NativeWeilFusionCentralSupports

open Representation Module.End
open NativeWeilFusionCapacity NativeCyclicChargeNormalizer NativeCFSGUnitaryModularDegrees
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open scoped MonoidAlgebra BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

def cubicMoving (D : Module.End K V) : Submodule K V := (D - 1).range

private theorem cubicAverage_annihilates_moving (D : Module.End K V) (hD : D^3 = 1)
    {x : V} (hx : x ∈ cubicMoving D) : (1 + D + D^2 : Module.End K V) x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  have h : (1+D+D^2)*(D-1) = 0 := by
    calc
      _ = D^3-1 := by noncomm_ring
      _ = 0 := by rw [hD,sub_self]
  exact congrArg (fun A : Module.End K V => A y) h

theorem fixed_and_moving_cubic_disjoint (D : Module.End K V) (hD : D^3 = 1) :
    Disjoint (D.eigenspace 1) (cubicMoving D) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have hx' : D x = x := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hx
  have h := cubicAverage_annihilates_moving D hD hy
  change x + D x + (D^2) x = 0 at h
  simp only [pow_two,Module.End.mul_apply,hx'] at h
  rw [← two_smul K x,CharTwo.two_eq_zero,zero_smul,zero_add] at h
  exact h

/-- Every vector is the sum of its fixed projection and a literal
displacement of the cubic center. -/
theorem cubic_fixed_sup_moving_eq_top (D : Module.End K V) (hD : D^3 = 1) :
    D.eigenspace 1 ⊔ cubicMoving D = ⊤ := by
  apply top_unique
  intro x _
  let A : Module.End K V := 1+D+D^2
  have hAx : A x ∈ D.eigenspace 1 := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    have he : D*A = A := by
      calc
        _ = D+D^2+D^3 := by dsimp [A]; noncomm_ring
        _ = A := by rw [hD]; unfold A; abel
    exact congrArg (fun B : Module.End K V => B x) he
  have hMx : x - A x ∈ cubicMoving D := by
    refine ⟨D x,?_⟩
    have hneg (v : V) : -v = v := by
      simpa using congrArg (fun a : K => a • v) (CharTwo.neg_eq (1 : K))
    change D (D x) - D x = x - (x + D x + (D^2) x)
    rw [pow_two,Module.End.mul_apply,sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_self,zero_sub]
    simp only [sub_eq_add_neg,hneg,add_comm]
  refine Submodule.mem_sup.mpr ⟨A x,hAx,x-A x,hMx,?_⟩
  abel

variable [Finite K] [FiniteDimensional K V] {r : ℕ}
variable {I : Type} [DecidableEq I]

abbrev coreCoordinate (i : I) :
    StandardSU K r →* (I → StandardSU K r) :=
  MonoidHom.mulSingle (fun _ : I => StandardSU K r) i

private theorem coreCoordinate_cubic_central (hK : Nat.card K = 4) (h₃ : 3 ∣ r)
    (w : Kˣ) (i : I) :
    coreCoordinate (r := r) i (cubicScalarSU hK h₃ w) ∈
      Subgroup.center (I → StandardSU K r) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  funext j
  by_cases h : j = i
  · subst j
    simpa [coreCoordinate,MonoidHom.mulSingle_apply] using
      (Subgroup.mem_center_iff.mp (cubicScalarSU_central hK h₃ w) (g i))
  · simp [coreCoordinate,MonoidHom.mulSingle_apply,h,Ne.symm h]

private theorem commutes_with_cubic_center (hK : Nat.card K = 4) (h₃ : 3 ∣ r)
    (w : Kˣ) (ρ : Representation K (I → StandardSU K r) V) (i : I)
    (g : I → StandardSU K r) :
    Commute (ρ g) (ρ (coreCoordinate i (cubicScalarSU hK h₃ w))) :=
  (show Commute g (coreCoordinate i (cubicScalarSU hK h₃ w)) from
    Subgroup.mem_center_iff.mp (coreCoordinate_cubic_central hK h₃ w i) g).map ρ

omit [Finite K] [FiniteDimensional K V] in
theorem moving_stable {G : Type} [Group G]
    (ρ : Representation K G V) {D : Module.End K V}
    (hcomm : ∀ g, Commute (ρ g) D) {x : V} (hx : x ∈ cubicMoving D)
    (g : G) : ρ g x ∈ cubicMoving D := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨ρ g y,?_⟩
  change D (ρ g y) - ρ g y = ρ g (D y - y)
  rw [map_sub]
  rw [show D (ρ g y) = ρ g (D y) from
    congrArg (fun A : Module.End K V => A y) (hcomm g).symm.eq]

private theorem exists_simple_subrepresentation
    {G W : Type} [Group G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (σ : Representation K G W) [Nontrivial W] :
    ∃ S : Subrepresentation σ, S.toRepresentation.IsIrreducible := by
  letI : Nontrivial σ.asModule := inferInstanceAs (Nontrivial W)
  letI : IsArtinian K[G] σ.asModule := isArtinian_of_tower K (by infer_instance)
  obtain ⟨Q,hQ⟩ := IsAtomic.exists_atom (Submodule K[G] σ.asModule)
  let S := Subrepresentation.ofSubmodule' Q
  letI : IsSimpleModule K[G] S.asSubmodule := isSimpleModule_iff_isAtom.mpr hQ
  exact ⟨S,(irreducible_iff_isSimpleModule_asModule S.toRepresentation).mpr
    (IsSimpleModule.congr (reprSubmoduleEquiv S))⟩

/-- Below the product of two minimum degrees, two different scalar
centers have disjoint moved spaces. -/
theorem cubic_moving_spaces_disjoint (hK : Nat.card K = 4) (hr : 5 ≤ r) (h₃ : 3 ∣ r)
    (w : Kˣ) (ρ : Representation K (I → StandardSU K r) V)
    (hd : Module.finrank K V < r*r) {i j : I} (hij : i ≠ j) :
    Disjoint (cubicMoving (ρ (coreCoordinate i (cubicScalarSU hK h₃ w))))
      (cubicMoving (ρ (coreCoordinate j (cubicScalarSU hK h₃ w)))) := by
  let z := cubicScalarSU hK h₃ w
  let c (i : I) := coreCoordinate i z
  let D (i : I) := ρ (c i)
  let X (i : I) := cubicMoving (D i)
  change Disjoint (X i) (X j)
  have hD (i : I) : D i ^ 3 = 1 := by
    change ρ (coreCoordinate i z)^3 = 1
    rw [← map_pow,← map_pow,cubicScalarSU_cube,map_one,map_one]
  by_contra! h
  let Y : Subrepresentation ρ :=
    ⟨X i ⊓ X j,fun g _ hx => ⟨moving_stable ρ (commutes_with_cubic_center hK h₃ w ρ i) hx.1 g,
      moving_stable ρ (commutes_with_cubic_center hK h₃ w ρ j) hx.2 g⟩⟩
  letI : Nontrivial Y.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr (fun hY => h (disjoint_iff.mpr hY))
  obtain ⟨S,hS⟩ := exists_simple_subrepresentation Y.toRepresentation
  letI := hS
  letI : Nontrivial S.toSubmodule := IsSimpleModule.nontrivial K[I → StandardSU K r]
    S.toRepresentation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : S.toSubmodule)
  have hv₀ : v.val.val ≠ 0 := fun e => hv (Subtype.ext (Subtype.ext e))
  have hAct (l : I) (hmem : v.val.val ∈ X l) :
      ∃ a, S.toRepresentation (coreCoordinate l a) ≠ 1 := by
    refine ⟨z,fun he => ?_⟩
    have he' : D l v.val.val = v.val.val := congrArg (fun A : Module.End K S.toSubmodule =>
      (A v).val.val) he
    exact hv₀ (Submodule.disjoint_def.mp (fixed_and_moving_cubic_disjoint (D l) (hD l)) _
      (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using he')) hmem)
  have hLow := irreducible_coordinate_finrank_ge_sq hK hr S.toRepresentation hij
    (hAct i v.val.property.1) (hAct j v.val.property.2)
  exact (not_le_of_gt hd) (hLow.trans ((Submodule.finrank_le _).trans (Submodule.finrank_le _)))

private theorem cubic_action_ne_one_of_average_zero
    {W : Type} [AddCommGroup W] [Module K W] [Nontrivial W]
    (D : Module.End K W) (hD : (1+D+D^2 : Module.End K W) = 0) : D ≠ 1 := by
  intro he
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have h := congrArg (fun A : Module.End K W => A x) hD
  rw [he,one_pow] at h
  change x+x+x = 0 at h
  rw [← two_smul K x,CharTwo.two_eq_zero,zero_smul,zero_add] at h
  exact hx h

/-- Below two minimum degrees, a nonzero module on which the cubic
average vanishes has exactly the natural dimension. -/
theorem finrank_eq_of_cubic_average_zero
    {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    (hK : Nat.card K = 4) (hr : 5 ≤ r) (h₃ : 3 ∣ r) (w : Kˣ)
    (σ : Representation K (StandardSU K r) W) (hd : Module.finrank K W < 2*r)
    (hAvg : 1 + σ (cubicScalarSU hK h₃ w) + σ (cubicScalarSU hK h₃ w)^2 = 0) :
    Module.finrank K W = r := by
  letI : Group.IsPerfect (StandardSU K r) := standardSU_perfect hK hr
  let z := cubicScalarSU hK h₃ w
  have hZ := cubic_action_ne_one_of_average_zero (σ z) hAvg
  have hirr : σ.IsIrreducible := by
    refine ⟨fun S => ?_⟩
    by_cases hSb : S = ⊥
    · exact Or.inl hSb
    by_cases hSt : S = ⊤
    · exact Or.inr hSt
    letI : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
      (fun h => hSb (Subrepresentation.toSubmodule_injective h))
    obtain ⟨x,hx⟩ : ∃ x, x ∉ S.toSubmodule := by
      by_contra! h
      exact hSt (Subrepresentation.toSubmodule_injective (top_unique (fun x _ => h x)))
    let q := S.toSubmodule.mkQ
    letI : Nontrivial (W ⧸ S.toSubmodule) :=
      ⟨⟨q x,0,fun he => hx ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp he)⟩⟩
    have hS : (1 + S.toRepresentation z + (S.toRepresentation z)^2) = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact congrArg (fun A : Module.End K W => A v.val) hAvg
    have hQ : (1 + S.quotient z + (S.quotient z)^2) = 0 := by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ y =>
        have he := congrArg (fun A : Module.End K W => q (A y)) hAvg
        change q y + q (σ z y) + q (σ z (σ z y)) = 0
        simpa only [LinearMap.add_apply,Module.End.one_apply,Module.End.mul_apply,pow_two,
          LinearMap.zero_apply,map_add,map_zero] using he
    have h₁ := unitary_module_finrank_ge hK hr S.toRepresentation
      ⟨z,cubic_action_ne_one_of_average_zero _ hS⟩
    have h₂ := unitary_module_finrank_ge hK hr S.quotient
      ⟨z,cubic_action_ne_one_of_average_zero _ hQ⟩
    have hdim := S.toSubmodule.finrank_quotient_add_finrank
    omega
  have hChoose : 2*r ≤ r.choose 2 := by
    rw [Nat.choose_two_right]
    have h : 4*r ≤ r*(r-1) := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left r (show 4 ≤ r-1 by omega)
    omega
  letI := hirr
  have hAct : HasNontrivialAction σ := ⟨z,DFunLike.ne_iff.mp hZ⟩
  rcases low_dimension_digit_classification hK hr σ
      (isSimpleRep_of_irreducible σ) hAct (hd.trans_le hChoose) with hN | hD
  · obtain ⟨E,_⟩ := hN
    let e := E.trans (naturalModelEquiv (k := K) (show 2 ≤ r by omega))
    simpa using e.finrank_eq
  · obtain ⟨E,_⟩ := hD
    let e := E.trans (dualModelEquiv (k := K) (show 2 ≤ r by omega))
    simpa using e.finrank_eq

/-- At three blocks (or one spectator block), the centers give actual
rank-r moved spaces. Each factor acts trivially on its fixed space. -/
theorem cubic_centers_split_actual_supports [Fintype I]
    (hK : Nat.card K = 4) (hr : 5 ≤ r) (h₃ : 3 ∣ r) (w : Kˣ) (hw : w ≠ 1)
    (ρ : Representation K (I → StandardSU K r) V)
    (hd : Module.finrank K V < r.choose 2)
    (hCap : Module.finrank K V < (Fintype.card I + 1)*r)
    (hVisible : ∀ i, ρ (coreCoordinate i (cubicScalarSU hK h₃ w)) ≠ 1) :
    ∀ (i : I),
      let σ := ρ.comp (coreCoordinate i)
      let D := σ (cubicScalarSU hK h₃ w)
      Module.finrank K (cubicMoving D) = r ∧
        ∀ g x, D x = x → σ g x = x := by
  classical
  letI : Group.IsPerfect (StandardSU K r) := standardSU_perfect hK hr
  let z := cubicScalarSU hK h₃ w
  let σ (i : I) : Representation K (StandardSU K r) V := ρ.comp (coreCoordinate i)
  let D (i : I) : Module.End K V := σ i z
  let X (i : I) := cubicMoving (D i)
  let τ (i : I) : Representation K (StandardSU K r) (X i) :=
    (σ i).subrepresentation (X i) (fun g _ hx =>
      moving_stable ρ (commutes_with_cubic_center hK h₃ w ρ i) hx (coreCoordinate i g))
  have hPow (i : I) : D i ^ 3 = 1 := by rw [← map_pow,cubicScalarSU_cube,map_one]
  have hAvg (i : I) : 1 + τ i z + (τ i z)^2 = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact cubicAverage_annihilates_moving (D i) (hPow i) x.property
  have hX (i : I) : Nontrivial (X i) := by
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (hVisible i)
    exact ⟨⟨⟨(D i - 1) x,⟨x,rfl⟩⟩,0,
      fun h => hx (sub_eq_zero.mp (congrArg Subtype.val h))⟩⟩
  have hLower (i : I) : r ≤ Module.finrank K (X i) := by
    letI := hX i
    exact unitary_module_finrank_ge hK hr (τ i)
      ⟨z,cubic_action_ne_one_of_average_zero _ (hAvg i)⟩
  have hSq : Module.finrank K V < r*r := by
    have hC : r.choose 2 ≤ r*r := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact hd.trans_le hC
  have hCross {i j : I} (hij : i ≠ j) (x : X j) : (D i - 1) x.val = 0 := by
    have hmem : (D i-1) x.val ∈ X i := ⟨x.val,rfl⟩
    have hmem' : (D i-1) x.val ∈ X j :=
      (X j).sub_mem (moving_stable ρ (commutes_with_cubic_center hK h₃ w ρ j)
        x.property (coreCoordinate i z)) x.property
    exact Submodule.disjoint_def.mp (cubic_moving_spaces_disjoint hK hr h₃ w ρ hSq hij) _ hmem hmem'
  let L : (∀ i, X i) →ₗ[K] V := ∑ i, (X i).subtype.comp (LinearMap.proj i)
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Submodule.subtype_apply] at hx
    funext i
    apply Subtype.ext
    have hi := congrArg (fun v : V => (D i - (1 : Module.End K V)) v) hx
    rw [map_sum,map_zero,Finset.sum_eq_single i] at hi
    · apply Submodule.disjoint_def.mp (fixed_and_moving_cubic_disjoint (D i) (hPow i)) _
      · exact Module.End.mem_eigenspace_iff.mpr (by
          simpa only [Module.End.one_apply,one_smul] using (sub_eq_zero.mp hi))
      · exact (x i).property
    · intro j _ hj
      exact hCross (Ne.symm hj) (x j)
    · simp
  have hSum := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi_fintype] at hSum
  intro i
  have hdI : Module.finrank K (X i) < 2*r := by
    by_contra! hi
    have hbound : ∑ j : I, (r + if j=i then r else 0) ≤
        ∑ j : I, Module.finrank K (X j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j=i
      · subst j
        simpa [two_mul] using hi
      · simpa only [if_neg h,add_zero] using hLower j
    have hbound' : (Fintype.card I + 1)*r ≤ ∑ j : I, Module.finrank K (X j) := by
      simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,Finset.card_univ,
        if_pos (Finset.mem_univ i),nsmul_eq_mul,Nat.cast_id,add_mul,one_mul] using hbound
    exact (not_le_of_gt hCap) (hbound'.trans hSum)
  letI := hX i
  refine ⟨finrank_eq_of_cubic_average_zero hK hr h₃ w (τ i) hdI (hAvg i),?_⟩
  exact fixed_cubic_space_trivial hK hr h₃ w hw (σ i)
    ((Submodule.finrank_le _).trans_lt hd)

omit [Finite K] [FiniteDimensional K V] in
theorem displacement_span_eq_cubic_moving {G : Type} [Group G]
    (ρ : Representation K G V) (z : G) (hz : z ∈ Subgroup.center G)
    (hz₃ : z^3 = 1) (hfix : ∀ g x, ρ z x = x → ρ g x = x) :
    Submodule.span K {y | ∃ (g : G) (x : V), ρ g x - x = y} = cubicMoving (ρ z) := by
  let D : Module.End K V := ρ z
  have hD : D^3 = 1 := by rw [← map_pow,hz₃,map_one]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,x,rfl⟩
    have hx : x ∈ D.eigenspace 1 ⊔ cubicMoving D := by rw [cubic_fixed_sup_moving_eq_top D hD]; trivial
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
    have hs' : ρ z s = s := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hs
    have ht' := moving_stable ρ
      (fun g => (show Commute g z from Subgroup.mem_center_iff.mp hz g).map ρ) ht g
    rw [map_add,hfix g s hs',add_sub_add_left_eq_sub]
    exact (cubicMoving D).sub_mem ht' ht
  · rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨z,x,rfl⟩

omit [Finite K] [FiniteDimensional K V] in
/-- Isometry of the central root makes its displacement and fixed
spaces orthogonal for the actual (additive in each variable) form. -/
theorem cubic_moving_orthogonal_of_isometry
    (D : Module.End K V) (B : V →+ (V →+ K))
    (hB : ∀ x y, B (D x) (D y) = B x y) {x y : V}
    (hx : x ∈ cubicMoving D) (hy : D y = y) :
    B x y = 0 := by
  obtain ⟨v,rfl⟩ := hx
  change B (D v - v) y = 0
  rw [map_sub,AddMonoidHom.sub_apply]
  calc
    _ = B (D v) (D y) - B v y := by rw [hy]
    _ = 0 := by rw [hB,sub_self]

end
end AdditiveDichotomyRebuild.NativeWeilFusionCentralSupports
