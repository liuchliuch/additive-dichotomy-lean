import AdditiveDichotomyRebuild.NativeCanonicalWeilCenter
import AdditiveDichotomyRebuild.SmallMomentIrreducibility

/-! A cubic operator in a three-dimensional commutant splits the representation
into three pairwise inequivalent irreducibles when all three eigenvalues occur. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open NativeCanonicalWeilCenter FiniteMomentCommutant SmallMomentIrreducibility
open Representation
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (D : Module.End ℂ V)

/-- The action on an actual eigenspace of an operator commuting with the action. -/
def eigenspaceSubrepresentation (hD : ∀ g, Commute D (ρ g)) (ζ : ℂ) : Subrepresentation ρ where
  toSubmodule := D.eigenspace ζ
  apply_mem_toSubmodule g {v} hv := Module.End.mem_eigenspace_iff.mpr (by
    calc
      D (ρ g v) = ρ g (D v) := congrArg (fun A : Module.End ℂ V => A v) (hD g).eq
      _ = ζ • ρ g v := by rw [Module.End.mem_eigenspace_iff.mp hv, map_smul])

private theorem commute_projection {A D : Module.End ℂ V} (hA : Commute A D) (ζ : ℂ) :
    Commute A (cubicProjection D ζ) := by
  change A * cubicProjection D ζ = cubicProjection D ζ * A
  simp only [cubicProjection, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, hA.eq, (hA.pow_right 2).eq]

private theorem projection_apply_of_mem {D : Module.End ℂ V} (hD : D ^ 3 = 1)
    {ζ ξ : ℂ} (hζ : ζ ^ 3 = 1) {x : V} (hx : x ∈ D.eigenspace ξ) :
    cubicProjection D ζ x = if ζ = ξ then x else 0 := by
  classical
  by_cases hz : ζ = ξ
  · subst ξ
    simpa using (cubicProjection_isProj D ζ hD hζ).map_id x hx
  rw [ite_eq_right hz]
  have hleft := congrArg (fun A : Module.End ℂ V => A x) (mul_cubicProjection D ζ hD hζ)
  have hright := congrArg (fun A : Module.End ℂ V => A x)
    (commute_projection (Commute.refl D) ζ).eq
  change D (cubicProjection D ζ x) = ζ • cubicProjection D ζ x at hleft
  change D (cubicProjection D ζ x) = cubicProjection D ζ (D x) at hright
  rw [Module.End.mem_eigenspace_iff.mp hx, map_smul, hleft] at hright
  have hzero : (ζ - ξ) • cubicProjection D ζ x = 0 := by rw [sub_smul, hright, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz)

variable [FiniteDimensional ℂ V] [Fintype G]

/-- The cubic projections uniquely exhaust a dimension-three commutant,
so no constituent can split and no two can be equivalent. -/
theorem cubic_eigenspaces_irreducible_inequivalent
    (hD : ∀ g, Commute D (ρ g)) (hcube : D ^ 3 = 1)
    (ζ : Fin 3 → ℂ) (hζ : ∀ i, ζ i ^ 3 = 1) (hinj : Function.Injective ζ)
    (hoccurs : ∀ i, ∃ x ∈ D.eigenspace (ζ i), x ≠ 0)
    (hdim : Module.finrank ℂ (commutant ρ) = 3) :
    (∀ i, IsIrreducible (eigenspaceSubrepresentation ρ D hD (ζ i)).toRepresentation) ∧
      ∀ i j, i ≠ j → ¬ Nonempty
        (Representation.Equiv (eigenspaceSubrepresentation ρ D hD (ζ i)).toRepresentation
          (eigenspaceSubrepresentation ρ D hD (ζ j)).toRepresentation) := by
  classical
  let S := fun i => eigenspaceSubrepresentation ρ D hD (ζ i)
  let P := fun i => cubicProjection D (ζ i)
  have hp {i j : Fin 3} {x : V} (hx : x ∈ (S j).toSubmodule) :
      P i x = if i = j then x else 0 := by
    rw [projection_apply_of_mem hcube (hζ i) hx]
    simp only [hinj.eq_iff]
  have hpcomm (i : Fin 3) : P i ∈ commutant ρ := by
    apply (mem_commutant_iff ρ (P i)).mpr
    intro g
    exact (commute_projection (hD g).symm (ζ i)).eq.symm
  have hli : LinearIndependent ℂ P := by
    refine linearIndependent_iff'.mpr fun s c hsum i hi => ?_
    obtain ⟨x, hx, hx0⟩ := hoccurs i
    have he := congrArg (fun T : Module.End ℂ V => T x) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, hp (j := i) hx] at he
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by simp [hji])] at he
    exact (smul_eq_zero.mp (by simpa using he : c i • x = 0)).resolve_right hx0
  have hspan : Submodule.span ℂ (Set.range P) = commutant ρ := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hpcomm i
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hexpand {A : Module.End ℂ V} (hA : A ∈ commutant ρ) :
      ∃ c : Fin 3 → ℂ, ∀ i (x : (S i).toSubmodule), A x.val = c i • x.val := by
    rw [← hspan, ← Fintype.range_linearCombination] at hA
    obtain ⟨c, hc⟩ := hA
    refine ⟨c, fun i x => ?_⟩
    rw [← hc, Fintype.linearCombination_apply]
    simp [LinearMap.sum_apply, hp (j := i) x.property, smul_ite]
  let restrictP (i : Fin 3) : V →ₗ[ℂ] (S i).toSubmodule :=
    (P i).codRestrict _ (cubicProjection_isProj D (ζ i) hcube (hζ i)).map_mem
  have hrestrict (i : Fin 3) (x : (S i).toSubmodule) : restrictP i x.val = x :=
    Subtype.ext ((cubicProjection_isProj D (ζ i) hcube (hζ i)).map_id x.val x.property)
  have hcompare {i j : Fin 3}
      (A : IntertwiningMap (S i).toRepresentation (S j).toRepresentation) :
      ∃ c : ℂ, ∀ x : (S i).toSubmodule, (A x).val = c • x.val := by
    let E := (S j).toSubmodule.subtype.comp (A.toLinearMap.comp (restrictP i))
    have hE : E ∈ commutant ρ := by
      refine (mem_commutant_iff ρ E).mpr fun g => LinearMap.ext fun x => ?_
      have hcomm : restrictP i (ρ g x) = (S i).toRepresentation g (restrictP i x) := by
        apply Subtype.ext
        exact congrArg (fun T : Module.End ℂ V => T x) ((mem_commutant_iff ρ _).mp (hpcomm i) g)
      change (A (restrictP i (ρ g x))).val = ρ g (A (restrictP i x)).val
      rw [hcomm]
      exact congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ A g (restrictP i x))
    obtain ⟨c, hc⟩ := hexpand hE
    refine ⟨c i, fun x => ?_⟩
    simpa [E, hrestrict] using hc i x
  have hn (i : Fin 3) : Nontrivial (S i).toSubmodule := by
    obtain ⟨x,hx,hx0⟩ := hoccurs i
    exact ⟨⟨⟨x,hx⟩, 0, fun H => hx0 (congrArg Subtype.val H)⟩⟩
  constructor
  · intro i
    letI := hn i
    let τ := (S i).toRepresentation
    let I : Module.End ℂ (S i).toSubmodule := LinearMap.id
    have hI : I ∈ commutant τ := (mem_commutant_iff τ I).mpr (by simp [I])
    have hle : commutant τ ≤ ℂ ∙ I := by
      intro A hA
      let L : IntertwiningMap τ τ := ⟨A, (mem_commutant_iff τ A).mp hA⟩
      obtain ⟨c, hc⟩ := hcompare (i := i) (j := i) L
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      ext x
      exact (hc x).symm
    have heq : commutant τ = ℂ ∙ I :=
      le_antisymm hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hI))
    apply isIrreducible_of_finrank_commutant_eq_one τ
    rw [heq, finrank_span_singleton (by exact one_ne_zero : I ≠ 0)]
  · intro i j hij ⟨E⟩
    obtain ⟨c, hc⟩ := hcompare (i := i) (j := j) E.toIntertwiningMap
    have hzero (x : (S i).toSubmodule) : E x = 0 := by
      have hval := congrArg (P j) (hc x)
      change P j (E x).val = P j (c • x.val) at hval
      simp only [hp (i := j) (j := j) (E x).property, if_true,
        map_smul, hp (i := j) (j := i) x.property, ite_eq_right hij.symm, smul_zero] at hval
      exact Subtype.ext hval
    obtain ⟨x,hx,hx0⟩ := hoccurs i
    exact hx0 (congrArg Subtype.val (E.toLinearEquiv.injective
      (show E (⟨x,hx⟩ : (S i).toSubmodule) = E 0 by rw [hzero, map_zero])))

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
