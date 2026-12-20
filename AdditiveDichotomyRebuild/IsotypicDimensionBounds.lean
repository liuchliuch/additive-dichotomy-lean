import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimensions of isotypic components

For a finite-dimensional semisimple module over a complex algebra, the
isotypic decomposition and Schur's lemma express the dimension of the
endomorphism algebra as the sum of the squared multiplicities. This gives
a dimension bound for the sum of components of small simple type. In the
representation case the acting group may be infinite.
-/

open scoped BigOperators

namespace AdditiveDichotomyRebuild.IsotypicDimensionBounds

noncomputable section

variable (R M : Type*) [Ring R] [Algebra ℂ R]
  [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
  [FiniteDimensional ℂ M]

local instance finiteSubmodule (P : Submodule R M) : FiniteDimensional ℂ P :=
  Module.Finite.of_injective (P.subtype.restrictScalars ℂ) P.subtype_injective

local instance noetherian : IsNoetherian R M :=
  isNoetherian_of_tower ℂ inferInstance

local instance componentFintype : Fintype (isotypicComponents R M) :=
  Fintype.ofFinite _

/-- Schur's lemma in dimension form, for an arbitrary complex algebra. -/
theorem simple_end_finrank (S : Submodule R M) [IsSimpleModule R S] :
    Module.finrank ℂ (Module.End R S) = 1 := by
  classical
  exact Module.finrank_of_bijective_algebraMap
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))

/-- A genuine isotypic module is a finite power of its simple type. Its
endomorphism dimension is consequently the square of that multiplicity. -/
theorem isotypic_multiplicity_dimensions (C S : Submodule R M)
    [IsSemisimpleModule R C] [IsSimpleModule R S]
    (h : IsIsotypicOfType R C S) :
    ∃ m : ℕ, Module.finrank ℂ C = m * Module.finrank ℂ S ∧
      Module.finrank ℂ (Module.End R C) = m ^ 2 := by
  haveI : IsNoetherian R C := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨m, ⟨e⟩⟩ := h.linearEquiv_fun
  refine ⟨m, ?_, ?_⟩
  · calc
      Module.finrank ℂ C = Module.finrank ℂ (Fin m → S) :=
        (e.restrictScalars ℂ).finrank_eq
      _ = m * Module.finrank ℂ S := by
        simp [Module.finrank_pi_fintype]
  · let E := (e.conjAlgEquiv ℂ).trans (endVecAlgEquivMatrixEnd (Fin m) ℂ R S)
    calc
      Module.finrank ℂ (Module.End R C) =
          Module.finrank ℂ (Matrix (Fin m) (Fin m) (Module.End R S)) :=
        E.toLinearEquiv.finrank_eq
      _ = m ^ 2 := by rw [Module.finrank_matrix, simple_end_finrank R M S]; simp [pow_two]

variable [IsSemisimpleModule R M]

/-- The true commutant algebra splits over the canonical isotypic components. -/
theorem end_finrank_eq_sum_components :
    Module.finrank ℂ (Module.End R M) =
      ∑ c : isotypicComponents R M, Module.finrank ℂ (Module.End R c.1) := by
  classical
  calc
    Module.finrank ℂ (Module.End R M) =
        Module.finrank ℂ (Π c : isotypicComponents R M, Module.End R c.1) :=
      (IsSemisimpleModule.endAlgEquiv ℂ R M).toLinearEquiv.finrank_eq
    _ = _ := Module.finrank_pi_fintype ℂ

/-- The source's sum of multiplicity squares is a theorem about the actual
endomorphism algebra, with the component dimension identities witnessed too. -/
theorem exists_multiplicities_sum_sq :
    ∃ m d : isotypicComponents R M → ℕ,
      (∀ c, Module.finrank ℂ c.1 = m c * d c) ∧
      (∀ c, Module.finrank ℂ (Module.End R c.1) = (m c) ^ 2) ∧
      Module.finrank ℂ (Module.End R M) = ∑ c, (m c) ^ 2 := by
  classical
  have hc (c : isotypicComponents R M) :
      ∃ m d : ℕ, Module.finrank ℂ c.1 = m * d ∧
        Module.finrank ℂ (Module.End R c.1) = m ^ 2 := by
    obtain ⟨S, hS, hC⟩ := c.2
    letI := hS
    have htype : IsIsotypicOfType R c.1 S := by
      rw [hC]
      exact IsIsotypicOfType.isotypicComponent R M S
    obtain ⟨m, hm, he⟩ := isotypic_multiplicity_dimensions R M c.1 S htype
    exact ⟨m, Module.finrank ℂ S, hm, he⟩
  choose m d hd he using hc
  refine ⟨m, d, hd, he, ?_⟩
  rw [end_finrank_eq_sum_components R M]
  exact Finset.sum_congr rfl fun c _ => he c

/-- An isotypic component belongs to the exceptional space exactly when
its simple type has complex dimension at most the specified threshold. -/
def SmallComponent (D : ℕ) (c : isotypicComponents R M) : Prop :=
  ∃ S : Submodule R M, IsSimpleModule R S ∧
    c.1 = isotypicComponent R M S ∧ Module.finrank ℂ S ≤ D

/-- Canonical sum of all isotypic components with small irreducible dimension. -/
def exceptional (D : ℕ) : Submodule R M :=
  ⨆ c : isotypicComponents R M, ⨆ (_ : SmallComponent R M D c), c.1

/-- The exceptional space is preserved by every module endomorphism. -/
theorem exceptional_fullyInvariant (D : ℕ) :
    (exceptional R M D).IsFullyInvariant := by
  intro f
  refine iSup_le fun c => iSup_le fun hc => ?_
  exact (Submodule.IsFullyInvariant.of_mem_isotypicComponents c.2 f).trans
    (Submodule.comap_mono (le_iSup_of_le c (le_iSup_of_le hc le_rfl)))

/-- Every small simple submodule lies in the canonical exceptional space. -/
theorem simple_le_exceptional (D : ℕ) (S : Submodule R M)
    [IsSimpleModule R S] (hS : Module.finrank ℂ S ≤ D) :
    S ≤ exceptional R M D := by
  let c : isotypicComponents R M := ⟨isotypicComponent R M S, S, inferInstance, rfl⟩
  exact S.le_isotypicComponent.trans
    (le_iSup_of_le c (le_iSup_of_le ⟨S, inferInstance, rfl, hS⟩ le_rfl))

/-- Every invariant subspace of dimension at most D lies in the exceptional
space, not merely every simple one. -/
theorem submodule_le_exceptional (D : ℕ) (P : Submodule R M)
    (hP : Module.finrank ℂ P ≤ D) : P ≤ exceptional R M D := by
  rw [← IsSemisimpleModule.sSup_simples_le P]
  refine sSup_le fun S hS => ?_
  letI := hS.1
  apply simple_le_exceptional R M D S
  exact (Submodule.finrank_mono (show S.restrictScalars ℂ ≤ P.restrictScalars ℂ
    from hS.2)).trans hP

/-- A universal characterization by small invariant subspaces. This removes
all choices of simple representatives from transport arguments. -/
theorem exceptional_le_iff (D : ℕ) (P : Submodule R M) :
    exceptional R M D ≤ P ↔
      ∀ S : Submodule R M, Module.finrank ℂ S ≤ D → S ≤ P := by
  constructor
  · intro h S hS
    exact (submodule_le_exceptional R M D S hS).trans h
  · intro h
    refine iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨S, hs, heq, hdim⟩ := hc
    letI := hs
    rw [heq]
    refine sSup_le fun S' hS' => ?_
    obtain ⟨e⟩ := hS'
    apply h
    exact (e.restrictScalars ℂ).finrank_eq.trans_le hdim

/-- The same universal property against an arbitrary complex subspace,
which need not itself be invariant. Useful for semilinear transport. -/
theorem exceptional_restrictScalars_le_iff (D : ℕ) (P : Submodule ℂ M) :
    (exceptional R M D).restrictScalars ℂ ≤ P ↔
      ∀ S : Submodule R M, Module.finrank ℂ S ≤ D → S.restrictScalars ℂ ≤ P := by
  constructor
  · intro h S hS
    exact (show S.restrictScalars ℂ ≤ (exceptional R M D).restrictScalars ℂ
      from submodule_le_exceptional R M D S hS).trans h
  · intro h
    simp only [exceptional, Submodule.restrictScalars_iSup]
    refine iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨S, hs, heq, hdim⟩ := hc
    rw [heq, isotypicComponent, Submodule.restrictScalars_sSup]
    refine sSup_le ?_
    rintro _ ⟨S', ⟨e⟩, rfl⟩
    exact h S' ((e.restrictScalars ℂ).finrank_eq.trans_le hdim)

/-- A commuting map of rank at most D has range inside the exceptional space. -/
theorem range_le_exceptional (D : ℕ) (T : Module.End R M)
    (hT : Module.finrank ℂ T.range ≤ D) : T.range ≤ exceptional R M D :=
  submodule_le_exceptional R M D T.range hT

theorem component_finrank_le (D : ℕ) (c : isotypicComponents R M)
    (hc : SmallComponent R M D c) :
    Module.finrank ℂ c.1 ≤ D * Module.finrank ℂ (Module.End R c.1) := by
  obtain ⟨S, hS, hC, hD⟩ := hc
  letI := hS
  have htype : IsIsotypicOfType R c.1 S := by
    rw [hC]
    exact IsIsotypicOfType.isotypicComponent R M S
  obtain ⟨m, hm, he⟩ := isotypic_multiplicity_dimensions R M c.1 S htype
  rw [hm, he]
  have hsq : m ≤ m ^ 2 := by nlinarith
  calc
    m * Module.finrank ℂ S ≤ m * D := Nat.mul_le_mul_left m hD
    _ ≤ D * m ^ 2 := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left D hsq

private theorem finrank_biSup_le_sum {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : Finset ι) (p : ι → Submodule ℂ V) :
    Module.finrank ℂ (↥(⨆ i ∈ s, p i)) ≤ ∑ i ∈ s, Module.finrank ℂ (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, p i) = p a ⊔ ⨆ i ∈ s, p i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hsup]
    exact (Submodule.finrank_add_le_finrank_add_finrank (p a)
      (⨆ i ∈ s, p i)).trans (Nat.add_le_add_left ih _)

/-- The intrinsic exceptional-space estimate, using the actual commutant
rather than an assumed dimension or an assumed multiplicity formula. -/
theorem exceptional_finrank_le (D : ℕ) :
    Module.finrank ℂ (exceptional R M D) ≤
      D * Module.finrank ℂ (Module.End R M) := by
  classical
  let s := Finset.univ.filter (SmallComponent R M D)
  have hW : (exceptional R M D).restrictScalars ℂ =
      ⨆ c ∈ s, (c.1 : Submodule R M).restrictScalars ℂ := by
    simp [exceptional, s, Submodule.restrictScalars_iSup]
  have hb := finrank_biSup_le_sum s
    (fun c : isotypicComponents R M => c.1.restrictScalars ℂ)
  change Module.finrank ℂ ((exceptional R M D).restrictScalars ℂ) ≤ _
  rw [hW]
  calc
    Module.finrank ℂ (↥(⨆ c ∈ s, c.1.restrictScalars ℂ)) ≤
        ∑ c ∈ s, Module.finrank ℂ c.1 := hb
    _ ≤ ∑ c ∈ s, D * Module.finrank ℂ (Module.End R c.1) :=
      Finset.sum_le_sum fun c hc => component_finrank_le R M D c (Finset.mem_filter.mp hc).2
    _ ≤ ∑ c : isotypicComponents R M, D * Module.finrank ℂ (Module.End R c.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by intros; exact Nat.zero_le _)
    _ = D * Module.finrank ℂ (Module.End R M) := by
      rw [← Finset.mul_sum, ← end_finrank_eq_sum_components R M]

end
end AdditiveDichotomyRebuild.IsotypicDimensionBounds
