import AdditiveDichotomyRebuild.PerfectProjectiveCentralizer
import AdditiveDichotomyRebuild.FormConventionBridge

/-!
# Primitive roots from scalar commutators

Let `p` be prime and suppose the commutator of `u` and `v` is a nontrivial
central scalar `z`. If `u ^ p` commutes with `v`, then `z ^ p = 1`, so `z`
is a primitive `p`th root of unity. For matrix lifts it suffices that the
first lift have scalar `p`th power.
-/

namespace AdditiveDichotomyRebuild.ScalarCommutatorPrimeWitness

open PerfectProjectiveCentralizer FormConventionBridge

section CentralEmbedding
variable {C G : Type*} [CommGroup C] [Group G]

/-- Conjugating repeatedly multiplies a central commutator scalar. The
embedding need not be injective for this identity. -/
theorem pow_mul_of_scalar_commutator (s : C →* G)
    (hcentral : ∀ c : C, ∀ g : G, s c * g = g * s c)
    (u v : G) (z : C) (hcomm : groupCommutator u v = s z) (k : ℕ) :
    u ^ k * v = s (z ^ k) * v * u ^ k := by
  have huv : u * v = s z * v * u := by
    rw [← hcomm]
    unfold groupCommutator
    group
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      u ^ (k + 1) * v = u * (u ^ k * v) := by
        rw [pow_succ']
        group
      _ = u * (s (z ^ k) * v * u ^ k) := by rw [ih]
      _ = (u * s (z ^ k)) * v * u ^ k := by group
      _ = (s (z ^ k) * u) * v * u ^ k := by
        rw [← hcentral (z ^ k) u]
      _ = s (z ^ k) * (u * v) * u ^ k := by group
      _ = s (z ^ k) * (s z * v * u) * u ^ k := by rw [huv]
      _ = s (z ^ (k + 1)) * v * u ^ (k + 1) := by
        rw [pow_succ, map_mul, pow_succ']
        group

/-- The hypothesis concerns the actual projective exponent: u^p commutes
with v. In particular it holds when u^p is any scalar, including a scalar
of order greater than p in the unitary 2-primary central-product lift. -/
theorem scalar_pow_eq_one_of_projective_exponent (s : C →* G)
    (hs : Function.Injective s)
    (hcentral : ∀ c : C, ∀ g : G, s c * g = g * s c)
    (u v : G) (z : C) (p : ℕ)
    (hcomm : groupCommutator u v = s z)
    (hpcomm : u ^ p * v = v * u ^ p) : z ^ p = 1 := by
  have h := pow_mul_of_scalar_commutator s hcentral u v z hcomm p
  have hright : (1 : G) * (v * u ^ p) = s (z ^ p) * (v * u ^ p) := by
    simpa only [one_mul, mul_assoc, hpcomm] using h
  have heq : (1 : G) = s (z ^ p) := mul_right_cancel hright
  apply hs
  simpa only [map_one] using heq.symm

theorem isPrimitiveRoot_of_prime_pow_eq_one {z : C} {p : ℕ}
    (hp : p.Prime) (hz : z ≠ 1) (hpow : z ^ p = 1) :
    IsPrimitiveRoot z p := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact False.elim (hz (orderOf_eq_one_iff.mp h))
  · exact h

theorem primitive_scalar_of_projective_commutator (s : C →* G)
    (hs : Function.Injective s)
    (hcentral : ∀ c : C, ∀ g : G, s c * g = g * s c)
    (u v : G) (z : C) {p : ℕ} (hp : p.Prime)
    (hcomm : groupCommutator u v = s z)
    (hne : groupCommutator u v ≠ 1)
    (hpcomm : u ^ p * v = v * u ^ p) : IsPrimitiveRoot z p := by
  apply isPrimitiveRoot_of_prime_pow_eq_one hp
  · intro hz
    apply hne
    simpa only [hz, map_one] using hcomm
  · exact scalar_pow_eq_one_of_projective_exponent s hs hcentral u v z p hcomm hpcomm

end CentralEmbedding

noncomputable section Matrices
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Actual scalar inclusion for any nonempty finite-dimensional complex
matrix space. Nonemptiness is essential for its injectivity. -/
def matrixScalarHom : ℂˣ →* (Matrix ι ι ℂ)ˣ where
  toFun := scalarMatrixUnit
  map_one' := by
    apply Units.ext
    simp [scalarMatrixUnit]
  map_mul' c d := by
    apply Units.ext
    simp [scalarMatrixUnit, smul_smul, mul_comm]

theorem matrixScalarHom_injective :
    Function.Injective (matrixScalarHom (ι := ι)) := by
  intro c d h
  let i : ι := Classical.choice inferInstance
  have hij := congrArg (fun u : (Matrix ι ι ℂ)ˣ => (u : Matrix ι ι ℂ) i i) h
  apply Units.ext
  simpa [matrixScalarHom, scalarMatrixUnit, Matrix.one_apply] using hij

/-- The scalar witness is derived from literal matrices, not an abstract
isomorphism to an extraspecial group. No unitary hypothesis is necessary
for this purely algebraic step. -/
theorem matrix_scalar_commutator_primitive
    (u v : (Matrix ι ι ℂ)ˣ) (z : ℂˣ) {p : ℕ} (hp : p.Prime)
    (hcomm : groupCommutator u v = scalarMatrixUnit z)
    (hne : groupCommutator u v ≠ 1)
    (hpcentral : ∃ c : ℂˣ, u ^ p = scalarMatrixUnit c) :
    IsPrimitiveRoot (z : ℂ) p := by
  apply IsPrimitiveRoot.coe_units_iff.mpr
  apply primitive_scalar_of_projective_commutator
    (matrixScalarHom (ι := ι)) matrixScalarHom_injective
    (fun c g => scalarMatrixUnit_commute c g) u v z hp hcomm hne
  obtain ⟨c, hc⟩ := hpcentral
  rw [hc]
  exact scalarMatrixUnit_commute c v

/-- Pull the primitive scalar back to an actual source element. The
source is the literal commutator of the two given lifts, not a newly
adjoined scalar or a changed field of definition. -/
theorem exists_source_primitive_scalar_of_commutator [Group H]
    (ρ : H →* (Matrix ι ι ℂ)ˣ) (a b : H) (z : ℂˣ) {p : ℕ}
    (hp : p.Prime)
    (hcomm : groupCommutator (ρ a) (ρ b) = scalarMatrixUnit z)
    (hne : groupCommutator (ρ a) (ρ b) ≠ 1)
    (hpcentral : ∃ c : ℂˣ, (ρ a) ^ p = scalarMatrixUnit c) :
    IsPrimitiveRoot (z : ℂ) p ∧
      ∃ g : H, ρ g = scalarMatrixUnit z := by
  refine ⟨matrix_scalar_commutator_primitive (ρ a) (ρ b) z hp hcomm hne hpcentral,
    groupCommutator a b, ?_⟩
  simpa only [groupCommutator, map_mul, map_inv] using hcomm

end Matrices

end AdditiveDichotomyRebuild.ScalarCommutatorPrimeWitness
