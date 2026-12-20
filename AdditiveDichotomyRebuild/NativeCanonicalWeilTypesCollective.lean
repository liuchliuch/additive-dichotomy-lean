import AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrbitsCommutant
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Actual collective eigenspaces for a unitary homomorphic Pauli lift. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open GateSemantics TensorFrameReflection NativeCanonicalWeilCenter
open NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativePauliNormalizerTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open FiniteMomentCommutant CFSG.LieType.BorelTits Matrix

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- The tensor scalar Clifford as a genuine complex matrix unit. -/
def collectiveUnit (D : UnaryMatrix) (n : ℕ) (hU : GateSemantics.IsUnitary D) : MatUnit (Bits n) :=
  ⟨tensorPower D n, (tensorPower D n).conjTranspose,
    (tensorPower_isUnitary hU n).2, (tensorPower_isUnitary hU n).1⟩

private theorem collective_cube (D : UnaryMatrix) (n : ℕ) (hD : D ^ 3 = 1) :
    collectiveOperator D n ^ 3 = 1 := by
  rw [collectiveOperator_pow D n 3, hD, collectiveOperator, tensorPower_one, map_one]

theorem collective_commutes_with_lift (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (htr : Matrix.trace D = -1) (ρ : StandardSU K n →* MatUnit (Bits n))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU))) :
    ∀ g, Commute (collectiveOperator D n) (matrixRepresentation ρ g) := by
  intro g
  have hs := commute_of_projective_commute (ρ g) (collectiveUnit D n hU) (hcomm g)
    (collectiveMatrix_trace_ne_zero D n htr)
  have hm := congrArg (fun U : MatUnit (Bits n) =>
    Matrix.toLinAlgEquiv' (U : Mat (Bits n))) hs.eq
  simp only [Units.val_mul, map_mul] at hm
  exact hm.symm

/-- The canonical scalar Clifford splits every ordinary unitary Pauli lift
into three distinct irreducibles, and the degree of each is computed exactly. -/
theorem collective_constituents (hK : Nat.card K = 4) (hn : 3 ≤ n) (heven : Even n)
    (ρ : StandardSU K n →* MatUnit (Bits n)) (hρ : FiniteMomentCommutant.IsUnitary ρ)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D ^ 3 = 1)
    (htr : Matrix.trace D = -1) (r : ℂ) (hr : IsPrimitiveRoot r 3)
    (s : System (Labels K n) (Bits n)) (ω : Kˣ) (hω : ω ≠ 1)
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hscale : RealizesAction s (collectiveUnit D n hU)
      (linearLabelAction (scalarLinearAction (n := n) ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hU))) :
    let S := fun i : Fin 3 => eigenspaceSubrepresentation (matrixRepresentation ρ)
      (collectiveOperator D n) (collective_commutes_with_lift D hU htr ρ hcomm) (r ^ i.val)
    (∀ i, Representation.IsIrreducible (S i).toRepresentation) ∧
      (∀ i j, i ≠ j → ¬ Nonempty
        (Representation.Equiv (S i).toRepresentation (S j).toRepresentation)) ∧
      ∀ i, Module.finrank ℂ (S i).toSubmodule =
        if i = 0 then (2^n+2)/3 else (2^n-1)/3 := by
  classical
  let ζ := fun i : Fin 3 => r ^ i.val
  have hζ (i : Fin 3) : ζ i ^ 3 = 1 := by
    change (r ^ i.val) ^ 3 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
  have hinj : Function.Injective ζ := fun i j hij => Fin.ext (hr.pow_inj i.isLt j.isLt hij)
  have hdegree (i : Fin 3) :
      Module.finrank ℂ ((collectiveOperator D n).eigenspace (ζ i)) =
        if i = 0 then (2^n+2)/3 else (2^n-1)/3 := by
    by_cases hi : i = 0
    · subst i
      have hzero : ζ 0 = 1 := pow_zero r
      rw [hzero, ite_eq_left rfl]
      exact collective_eigenspace_one D heven hU hD htr
    · have hz : ζ i ≠ 1 := fun H => hi (hinj (by simpa [ζ] using H))
      simpa [hi] using collective_eigenspace_nontrivial D heven (ζ i) (hζ i) hz hU hD htr
  have hbig : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have hoccurs (i : Fin 3) :
      ∃ x ∈ (collectiveOperator D n).eigenspace (ζ i), x ≠ 0 := by
    have hpos : 0 < Module.finrank ℂ ((collectiveOperator D n).eigenspace (ζ i)) := by
      rw [hdegree]; split <;> omega
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨x.val, x.property, fun hz => hx (Subtype.ext hz)⟩
  have hdim : Module.finrank ℂ (commutant (matrixRepresentation ρ)) = 3 :=
    finrank_commutant_eq_three_of_pauli hK hn ρ hρ s (collectiveUnit D n hU) ω hω
      (collectiveMatrix_trace_ne_zero D n htr) hact hscale hcomm
  letI : Fintype (StandardSU K n) := Fintype.ofFinite _
  obtain ⟨hirr, hneq⟩ :=
    cubic_eigenspaces_irreducible_inequivalent (matrixRepresentation ρ)
      (collectiveOperator D n) (collective_commutes_with_lift D hU htr ρ hcomm)
      (collective_cube D n hD) ζ hζ hinj hoccurs hdim
  exact ⟨hirr, hneq, hdegree⟩

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
