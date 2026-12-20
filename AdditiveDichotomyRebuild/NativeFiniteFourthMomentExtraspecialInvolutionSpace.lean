import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights
import AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

/-! In a faithful action of a binary extraspecial radical, a sufficiently
small degree forces a single irreducible negative central eigenspace. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.FeitThompson Module Representation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {P V : Type*} [Group P] [Finite P] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- The action on the negative eigenspace of the literal radical center. -/
def extraspecialNegativeSpace (σ : Representation ℂ P V) (z : Subgroup.center P) :
    Subrepresentation σ :=
  NativeCanonicalWeilTypes.eigenspaceSubrepresentation σ (σ z.val)
    (fun g => by
      change σ z.val * σ g = σ g * σ z.val
      rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp z.property g).symm]) (-1)

private theorem neg_smul_ne_self {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W} (hv : v ≠ 0) : (-1:ℂ) • v ≠ v := by
  intro he
  have ht : (2:ℂ) • v = 0 := by
    rw [two_smul]
    calc
      v + v = (-1:ℂ) • v + v := congrArg (fun x => x+v) he.symm
      _ = 0 := by simp
  exact hv ((smul_eq_zero.mp ht).resolve_left (by norm_num))

private theorem subrep_center_neg {Q W : Type*} [Group Q] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ Q W) (z : Q) (hz : σ z = -1) (S : Subrepresentation σ) :
    S.toRepresentation z = -1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change σ z v.val = -v.val
  rw [hz]
  rfl

private theorem nontrivial_of_irreducible_carrier {Q W : Type*}
    [Group Q] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ Q W)
    (hir : σ.IsIrreducible) : Nontrivial W := by
  let _ : σ.IsIrreducible := hir
  have h : (⊤ : Submodule ℂ W) ≠ ⊥ :=
    fun h => (top_ne_bot : (⊤ : Subrepresentation σ) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  exact (Submodule.nontrivial_iff (M := W) ℂ).mp ⟨⟨⊤,⊥,h⟩⟩

/-- If the central involution acts by minus the identity, every irreducible
summand has the nonlinear extraspecial degree. -/
theorem extraspecial_two_degree_dvd_of_center_neg
    (hP : CFSG.IsExtraspecialPGroup 2 P) {r : ℕ} (hCard : Nat.card P = 2^(1+2*r))
    (σ : Representation ℂ P V) (z : Subgroup.center P) (hz : σ z.val = -1) :
    2^r ∣ finrank ℂ V := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m,S,hbij,hir⟩ := exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') σ
  have hd (i : Fin m) : finrank ℂ (S i).toSubmodule = 2^r := by
    apply extraspecial_irreducible_degree_of_nontrivial_center hP hCard _ (hir i) (z := z)
    intro he
    let _ := nontrivial_of_irreducible_carrier _ (hir i)
    obtain ⟨v,hv⟩ := exists_ne (0 : (S i).toSubmodule)
    have hp := (subrep_center_neg σ z.val hz (S i)).symm.trans he
    exact neg_smul_ne_self hv (by
      have hp' := LinearMap.congr_fun hp v
      simpa only [LinearMap.neg_apply,Module.End.one_apply,neg_one_smul] using hp')
  have hdim := (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun i => (S i).toSubmodule) hbij).finrank_eq
  rw [Module.finrank_directSum] at hdim
  simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hdim
  rw [← hdim]
  exact dvd_mul_left _ _

/-- The actual negative central eigenspace is irreducible and has its
precise nonlinear degree once the ambient degree is less than twice it. -/
theorem extraspecial_two_negativeSpace_exact
    (hP : CFSG.IsExtraspecialPGroup 2 P) {r : ℕ} (hCard : Nat.card P = 2^(1+2*r))
    (σ : Representation ℂ P V) (z : Subgroup.center P) (hz : z.val^2=1)
    (hnt : σ z.val ≠ 1) (hd : finrank ℂ V < 2*2^r) :
    let W := extraspecialNegativeSpace σ z
    finrank ℂ W.toSubmodule = 2^r ∧ W.toRepresentation.IsIrreducible := by
  classical
  let W := extraspecialNegativeSpace σ z
  let τ := W.toRepresentation
  have hτ : τ z.val = -1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change σ z.val v.val = -v.val
    have h := Module.End.mem_eigenspace_iff.mp v.property
    simpa only [neg_one_smul] using h
  have hz₀ (v : V) : σ z.val (σ z.val v) = v := by
    change (σ z.val*σ z.val) v = v
    rw [← map_mul,← pow_two,hz,map_one,Module.End.one_apply]
  obtain ⟨v,hv⟩ : ∃ v, σ z.val v ≠ v := by
    by_contra! he
    exact hnt (LinearMap.ext (by simpa only [Module.End.one_apply] using he))
  have hvW : σ z.val v-v ∈ W.toSubmodule := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [map_sub,hz₀,neg_one_smul,neg_sub]
  have hne : (⟨_,hvW⟩ : W.toSubmodule) ≠ 0 := fun he =>
    hv (sub_eq_zero.mp (congrArg Subtype.val he))
  let _ : Nontrivial W.toSubmodule := ⟨⟨_,0,hne⟩⟩
  have hWd := extraspecial_two_degree_dvd_of_center_neg hP hCard τ z hτ
  have hWpos := Module.finrank_pos (R := ℂ) (M := W.toSubmodule)
  have hWle := (Submodule.finrank_le W.toSubmodule).trans_lt hd
  obtain ⟨a,ha⟩ := hWd
  have ha₁ : a = 1 := by
    by_contra! ha₁
    have ha₀ : a ≠ 0 := by intro he; rw [he,mul_zero] at ha; omega
    have hle := Nat.mul_le_mul_left (2^r) (show 2 ≤ a by omega)
    omega
  have he : finrank ℂ W.toSubmodule = 2^r := by simpa only [ha₁,mul_one] using ha
  refine ⟨he,?_⟩
  let _ : Nontrivial (Subrepresentation τ) := ⟨⟨⊤,⊥,fun h =>
    top_ne_bot (congrArg Subrepresentation.toSubmodule h : (⊤ : Submodule ℂ W.toSubmodule)=⊥)⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    have hSd := extraspecial_two_degree_dvd_of_center_neg hP hCard S.toRepresentation z
      (subrep_center_neg τ z.val hτ S)
    have hSb : S.toSubmodule ≠ ⊥ := fun hb => hS (Subrepresentation.toSubmodule_injective hb)
    let _ : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hSb
    have hSp := Module.finrank_pos (R := ℂ) (M := S.toSubmodule)
    rw [he]
    exact le_antisymm (he ▸ Submodule.finrank_le S.toSubmodule) (Nat.le_of_dvd hSp hSd)

/-- The trace of an involution equals degree minus twice its negative
multiplicity, expressed directly for the original linear map. -/
theorem trace_sub_twice_finrank_negative {D : Module.End ℂ V} (hD : D^2=1) :
    LinearMap.trace ℂ V D = (finrank ℂ V:ℂ)-2*(finrank ℂ (D.eigenspace (-1)):ℂ) := by
  let q : Module.End ℂ V := (1/2:ℂ) • (1-D)
  have hD' (v : V) : D (D v) = v := by
    have he := LinearMap.congr_fun hD v
    simpa only [pow_two,Module.End.mul_apply,Module.End.one_apply] using he
  have hq : LinearMap.IsProj (D.eigenspace (-1)) q := by
    refine ⟨?_,?_⟩
    · intro v
      apply Module.End.mem_eigenspace_iff.mpr
      change D ((1/2:ℂ) • (v-D v)) = (-1:ℂ) • ((1/2:ℂ) • (v-D v))
      rw [map_smul,map_sub,hD']
      module
    · intro v hv
      change (1/2:ℂ) • (v-D v)=v
      rw [Module.End.mem_eigenspace_iff.mp hv]
      module
  have ht := hq.trace
  change LinearMap.trace ℂ V ((1/2:ℂ) • (1-D)) = _ at ht
  simp only [map_smul,map_sub,LinearMap.trace_one,smul_eq_mul] at ht
  linear_combination -2*ht

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
