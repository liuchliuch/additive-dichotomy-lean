import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesCollective
import AdditiveDichotomyRebuild.MutualCommutantMultiplicity
import Mathlib.RepresentationTheory.Maschke

/-! The exact matrix algebras of the three Weil constituents, using the
checked commutant dimension and finite-dimensional bicommutant theorem. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open FiniteMomentCommutant MutualCommutantMultiplicity NativeCanonicalWeilCenter
open GateSemantics TensorFrameReflection NativeCanonicalWeilTypes
open scoped BigOperators MonoidAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section CubicCommutant

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def cubicPowerSpan (T : Module.End ℂ V) : Submodule ℂ (Module.End ℂ V) :=
  Submodule.span ℂ (Set.range (fun j : Fin 3 => T ^ j.val))

theorem commute_of_mem_cubicPowerSpan {T A B : Module.End ℂ V}
    (hA : A ∈ cubicPowerSpan T) (hB : Commute B T) : Commute B A := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨j, rfl⟩ := hA
    exact hB.pow_right j.val
  | zero => exact Commute.zero_right B
  | add A C hA hC ihA ihC => exact ihA.add_right ihC
  | smul z A hA ih =>
    change B * (z • A) = (z • A) * B
    rw [mul_smul_comm, smul_mul_assoc, ih.eq]

private theorem cubicProjection_mem_cubicPowerSpan (T : Module.End ℂ V) (r : ℂ) :
    cubicProjection T r ∈ cubicPowerSpan T := by
  let W := cubicPowerSpan T
  have h0 : (1 : Module.End ℂ V) ∈ W := Submodule.subset_span ⟨(0 : Fin 3), pow_zero T⟩
  have h1 : T ∈ W := Submodule.subset_span ⟨(1 : Fin 3), pow_one T⟩
  have h2 : T^2 ∈ W := Submodule.subset_span ⟨(2 : Fin 3), rfl⟩
  exact W.smul_mem _ (W.add_mem (W.add_mem h0 (W.smul_mem _ h1)) (W.smul_mem _ h2))

private theorem cubicProjection_on_eigenvector {T : Module.End ℂ V} (hT : T^3 = 1)
    {r s : ℂ} (hr : r^3 = 1) {v : V} (hv : v ∈ T.eigenspace s) :
    cubicProjection T r v = if r = s then v else 0 := by
  classical
  by_cases hrs : r = s
  · subst s
    exact (ite_eq_left rfl).symm ▸ (cubicProjection_isProj T r hT hr).map_id v hv
  rw [ite_eq_right hrs]
  have hp := (cubicProjection_isProj T r hT hr).map_mem v
  have hc := commute_of_mem_cubicPowerSpan (cubicProjection_mem_cubicPowerSpan T r)
    (Commute.refl T)
  have he := congrArg (fun F : Module.End ℂ V => F v) hc.eq
  change T (cubicProjection T r v) = cubicProjection T r (T v) at he
  rw [Module.End.mem_eigenspace_iff.mp hp, Module.End.mem_eigenspace_iff.mp hv, map_smul] at he
  have hz : (r - s) • cubicProjection T r v = 0 := by rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hrs)

variable [FiniteDimensional ℂ V]

theorem commutant_eq_cubicPowerSpan (ρ : Representation ℂ G V) (T : Module.End ℂ V)
    (hT : T^3 = 1) (hcomm : ∀ g, Commute T (ρ g))
    (r : Fin 3 → ℂ) (hr : ∀ j, r j ^ 3 = 1) (hinj : Function.Injective r)
    (hocc : ∀ j, ∃ v ∈ T.eigenspace (r j), v ≠ 0)
    (hdim : Module.finrank ℂ (commutant ρ) = 3) :
    commutant ρ = cubicPowerSpan T := by
  classical
  have hle : cubicPowerSpan T ≤ commutant ρ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_commutant_iff ρ _).mpr (fun g => ((hcomm g).pow_left j.val).eq)
  let P : Fin 3 → Module.End ℂ V := fun j => cubicProjection T (r j)
  have hP (i j : Fin 3) {v : V} (hv : v ∈ T.eigenspace (r j)) :
      P i v = if i = j then v else 0 := by
    simp only [P, cubicProjection_on_eigenvector hT (hr i) hv, hinj.eq_iff]
  have hli : LinearIndependent ℂ P := by
    refine linearIndependent_iff'.mpr fun s c hsum i hi => ?_
    obtain ⟨v,hv,hv0⟩ := hocc i
    have he := congrArg (fun F : Module.End ℂ V => F v) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, hP _ i hv] at he
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])] at he
    exact (smul_eq_zero.mp (by simpa using he : c i • v = 0)).resolve_right hv0
  have hspan : Submodule.span ℂ (Set.range P) = commutant ρ := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hle (cubicProjection_mem_cubicPowerSpan T (r j))
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  refine le_antisymm ?_ hle
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact cubicProjection_mem_cubicPowerSpan T (r j)

theorem actionSpan_iff_commutes_collective (ρ : Representation ℂ G V)
    [IsSemisimpleModule ℂ[G] ρ.asModule] (T A : Module.End ℂ V)
    (hT : T^3 = 1) (hcomm : ∀ g, Commute T (ρ g))
    (r : Fin 3 → ℂ) (hr : ∀ j, r j ^ 3 = 1) (hinj : Function.Injective r)
    (hocc : ∀ j, ∃ v ∈ T.eigenspace (r j), v ≠ 0)
    (hdim : Module.finrank ℂ (commutant ρ) = 3) :
    A ∈ actionSpan ρ ↔ Commute A T := by
  constructor
  · intro hA
    have hmem : T ∈ commutant ρ := (mem_commutant_iff ρ T).mpr (fun g => (hcomm g).eq)
    exact (commutes_actionSpan ρ T hmem A hA).symm
  · intro hA
    apply mem_actionSpan_of_commutes_commutant ρ A
    intro F hF
    rw [commutant_eq_cubicPowerSpan ρ T hT hcomm r hr hinj hocc hdim] at hF
    exact (commute_of_mem_cubicPowerSpan hF hA).eq

end CubicCommutant

section Matrices

variable {G : Type*} [Group G] {n : ℕ}

def matrixActionSpan (ρ : G →* (QubitMatrix n)ˣ) : Submodule ℂ (QubitMatrix n) :=
  Submodule.span ℂ (Set.range (matrixValue ρ))

theorem mem_matrixActionSpan_iff (ρ : G →* (QubitMatrix n)ˣ) (A : QubitMatrix n) :
    A ∈ matrixActionSpan ρ ↔ Matrix.toLinAlgEquiv' A ∈ actionSpan (matrixRepresentation ρ) := by
  let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)
  have he : (matrixActionSpan ρ).map e.toLinearMap = actionSpan (matrixRepresentation ρ) := by
    rw [matrixActionSpan, Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext U
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨matrixValue ρ g,⟨g,rfl⟩,rfl⟩
  constructor
  · intro hA
    rw [← he]
    exact ⟨A,hA,rfl⟩
  · intro hA
    rw [← he] at hA
    obtain ⟨B,hB,hBA⟩ := hA
    exact e.injective hBA ▸ hB

theorem collective_eigenvalues_occur (D : UnaryMatrix) (hn : 3 ≤ n) (heven : Even n)
    (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (htr : Matrix.trace D = -1)
    (r : ℂ) (hr : IsPrimitiveRoot r 3) (j : Fin 3) :
    ∃ v ∈ (collectiveOperator D n).eigenspace (r^j.val), v ≠ 0 := by
  have hbig : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have hroot : (r ^ j.val)^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  have hpos : 0 < Module.finrank ℂ ((collectiveOperator D n).eigenspace (r^j.val)) := by
    by_cases hj : j = 0
    · subst j
      rw [show r ^ (0 : Fin 3).val = 1 from pow_zero r, collective_eigenspace_one D heven hU hD htr]
      omega
    · have hrj : r ^ j.val ≠ 1 := by
        intro he
        apply hj
        have hEq : r ^ j.val = r ^ (0 : Fin 3).val := he.trans (pow_zero r).symm
        exact Fin.ext (hr.pow_inj j.isLt (by decide : (0 : Fin 3).val < 3) hEq)
      rw [collective_eigenspace_nontrivial D heven _ hroot hrj hU hD htr]
      omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨v.val,v.property,fun he => hv (Subtype.ext he)⟩

theorem commutant_eq_collectivePowers (ρ : G →* (QubitMatrix n)ˣ)
    (D : UnaryMatrix) (hn : 3 ≤ n) (heven : Even n) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (htr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (hcomm : ∀ g, Commute (tensorPower D n) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3) :
    commutant (matrixRepresentation ρ) = cubicPowerSpan (collectiveOperator D n) := by
  apply commutant_eq_cubicPowerSpan (matrixRepresentation ρ) _ ?_ ?_ (fun j => r^j.val) ?_ ?_
    (collective_eigenvalues_occur D hn heven hU hD htr r hr) hdim
  · rw [collectiveOperator_pow, hD, collectiveOperator, tensorPower_one, map_one]
  · intro g
    exact (hcomm g).map Matrix.toLinAlgEquiv'
  · intro j
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  · intro j k hEq
    exact Fin.ext (hr.pow_inj j.isLt k.isLt hEq)

theorem matrixActionSpan_iff_commutes_collective [Finite G] (ρ : G →* (QubitMatrix n)ˣ)
    (D : UnaryMatrix) (hn : 3 ≤ n) (heven : Even n) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (htr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (hcomm : ∀ g, Commute (tensorPower D n) (matrixValue ρ g))
    (hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3) (A : QubitMatrix n) :
    A ∈ matrixActionSpan ρ ↔ Commute A (tensorPower D n) := by
  let _ : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  rw [mem_matrixActionSpan_iff]
  constructor
  · intro hA
    have hmem : collectiveOperator D n ∈ commutant (matrixRepresentation ρ) :=
      (mem_commutant_iff _ _).mpr (fun g => ((hcomm g).map Matrix.toLinAlgEquiv').eq)
    apply Matrix.toLinAlgEquiv'.injective
    simp only [map_mul]
    exact (commutes_actionSpan _ _ hmem _ hA).symm
  · intro hA
    apply mem_actionSpan_of_commutes_commutant (matrixRepresentation ρ)
    intro F hF
    rw [commutant_eq_collectivePowers ρ D hn heven hU hD htr r hr hcomm hdim] at hF
    exact (commute_of_mem_cubicPowerSpan hF (hA.map Matrix.toLinAlgEquiv')).eq

end Matrices

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
