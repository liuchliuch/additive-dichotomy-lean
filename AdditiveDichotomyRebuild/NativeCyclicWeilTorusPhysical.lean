import AdditiveDichotomyRebuild.NativeCyclicWeilTorusUnitaryCoordinates
import AdditiveDichotomyRebuild.NativeCyclicBlockCenterCanonical

/-! Transfer the literal physical sum-zero torus and physical permutations
into an ordinary ambient special-unitary core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix MonomialCircuitEstimator ProjectiveTower PauliSamplingCoordinates
open NativeLocalFrameDescent NativeCanonicalWeilOrbits NativeCanonicalWeilTrace NativeCanonicalWeilTypes
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private def physicalSumZeroTorus (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1)
    (C : AmbientGroup n) : TorusElements n →* AmbientGroup n :=
  ((conjugationHom C).comp (cubicTorus D hU hD)).comp
    (sumZero n).subtype.toAddMonoidHom.toMultiplicative

private theorem physicalSumZeroTorus_injective (D : UnaryMatrix)
    (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1)
    (C : AmbientGroup n) (hFaithful : Function.Injective (cubicTorusMatrix (n := n) D)) :
    Function.Injective (physicalSumZeroTorus D hU hD C) := by
  intro t u h
  change conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t.toAdd.val)) =
    conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd u.toAdd.val)) at h
  have hu := (show Function.Injective (conjugationHom C) from (MulAut.conj C).injective) h
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  apply hFaithful
  exact congrArg Units.val hu

theorem cubicTorus_physicalPermutation (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D)
    (hD : D^3 = 1) (π : Equiv.Perm (Fin n)) (t : sumZero n) :
    conjugationHom (physicalPermutationHom n π)
      (cubicTorus D hU hD (Multiplicative.ofAdd t.val)) =
      cubicTorus D hU hD (Multiplicative.ofAdd (permuteTorusExponent π.symm t).val) := by
  apply Units.ext
  change physicalPermutation π * tensor (fun i => D ^ (t.val i).val) *
    (physicalPermutation π).conjTranspose = tensor (fun i => D ^ (t.val (π.symm i)).val)
  exact permutation_conj_tensor π (fun i => D ^ (t.val i).val)

private theorem transport_conjugation (C A B : AmbientGroup n) :
    conjugationHom (conjugationHom C A) (conjugationHom C B) =
      conjugationHom C (conjugationHom A B) := by
  change conjugationHom C A * conjugationHom C B * (conjugationHom C A)⁻¹ =
    conjugationHom C (A * B * A⁻¹)
  rw [map_mul,map_mul,map_inv]

private theorem physicalSumZeroTorus_permute (D : UnaryMatrix)
    (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (C : AmbientGroup n)
    (π : Equiv.Perm (Fin n)) (t : sumZero n) :
    conjugationHom (conjugationHom C (physicalPermutationHom n π))
      (physicalSumZeroTorus D hU hD C (Multiplicative.ofAdd (permuteTorusExponent π t))) =
      physicalSumZeroTorus D hU hD C (Multiplicative.ofAdd t) := by
  change conjugationHom (conjugationHom C (physicalPermutationHom n π))
    (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd (permuteTorusExponent π t).val))) =
      conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t.val))
  rw [transport_conjugation,cubicTorus_physicalPermutation]
  have he : permuteTorusExponent π.symm (permuteTorusExponent π t) = t := by
    apply Subtype.ext
    funext i
    change t.val (π (π.symm i)) = t.val i
    rw [π.apply_symm_apply]
  rw [he]

/-- Pull the literal physical torus through the faithful ordinary core.
The natural unitary realization of each physical permutation gives the
intertwiners, with the original exponent coordinates preserved. -/
theorem physical_cubicTorus_orthonormal_coordinates (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (C : AmbientGroup n)
    (ρ : StandardSU F n →* AmbientGroup n) (hρ : Function.Injective ρ)
    (hFaithful : Function.Injective (cubicTorusMatrix (n := n) D))
    (hRange : ∀ t : sumZero n,
      conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t.val)) ∈ ρ.range)
    (hPerm : ∀ π : Equiv.Perm (Fin n), ∃ (α : MulAut (StandardSU F n)) (A : GL (Fin n) F),
      (∀ g, ρ (α g) = conjugationHom (conjugationHom C (physicalPermutationHom n π)) (ρ g)) ∧
      ∀ g, (α g).val = A * g.val * A⁻¹) :
    ∃ (a : F) (P : GL (Fin n) F)
      (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag n), a ≠ 1 ∧
      ∀ t : Exponents n, t ∈ sumZero n → ∃ g : StandardSU F n,
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ (conjEquiv P hP g).val.val =
            Matrix.diagonal (fun i => a ^ (t i).val) := by
  let E := physicalSumZeroTorus D hU hD C
  let η := E.codRestrict ρ.range (fun t => hRange t.toAdd)
  let τ := (MonoidHom.ofInjective hρ).symm.toMonoidHom.comp η
  have hτ (t : TorusElements n) : ρ (τ t) = E t :=
    MonoidHom.apply_ofInjective_symm hρ (η t)
  have hτ_inj : Function.Injective τ := by
    intro t u he
    apply physicalSumZeroTorus_injective D hU hD C hFaithful
    rw [← hτ,← hτ,he]
  have hp (π : Equiv.Perm (Fin n)) : ∃ A : GL (Fin n) F, ∀ t : sumZero n,
      (τ (Multiplicative.ofAdd t)).val * A =
        A * (τ (Multiplicative.ofAdd (permuteTorusExponent π t))).val := by
    obtain ⟨α,A,hα,hA⟩ := hPerm π
    refine ⟨A,fun t => ?_⟩
    have he : α (τ (Multiplicative.ofAdd (permuteTorusExponent π t))) =
        τ (Multiplicative.ofAdd t) := by
      apply hρ
      rw [hα,hτ,hτ]
      exact physicalSumZeroTorus_permute D hU hD C π t
    have h := hA (τ (Multiplicative.ofAdd (permuteTorusExponent π t)))
    rw [he] at h
    rw [h,mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨a,ha,P,hP,hcoord⟩ := exists_torus_SU_coordinates hF hn τ hτ_inj hp
  refine ⟨a,P,hP,ha,fun t ht => ?_⟩
  let u : TorusElements n := Multiplicative.ofAdd ⟨t,ht⟩
  exact ⟨τ u,congrArg project ((hτ u).symm),hcoord ⟨t,ht⟩⟩

/-- In actual doubled width, block centers put the physical torus in the
terminal derived core. The coordinate statement no longer requires
a separately supplied torus-range witness. -/
theorem physical_cubicTorus_orthonormal_coordinates_of_actual_derived
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (h₃ : 3 ∣ k)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (hDdet : D.det = 1)
    (C : AmbientGroup (k+k)) (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : Function.Injective ρ) (hFaithful : Function.Injective (cubicTorusMatrix (n := k+k) D))
    (u : StandardSU F k →* AmbientGroup k) (hu : ∀ g, u g ∈ widthGroup G k)
    (z : StandardSU F k) (hz : z^3 = 1) (hzD : project (u z) = project (collectiveUnit D k hU))
    (m : ℕ)
    (hCore : (derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype) ≤ ρ.range)
    (hPerm : ∀ π : Equiv.Perm (Fin (k+k)),
      ∃ (α : MulAut (StandardSU F (k+k))) (A : GL (Fin (k+k)) F),
        (∀ g, ρ (α g) = conjugationHom (conjugationHom C (physicalPermutationHom (k+k) π)) (ρ g)) ∧
        ∀ g, (α g).val = A * g.val * A⁻¹) :
    ∃ (a : F) (P : GL (Fin (k+k)) F)
      (hP : conjTr (unitaryInvolution F 2 1) P.val * P.val = antidiag (k+k)), a ≠ 1 ∧
      ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ (conjEquiv P hP g).val.val =
            Matrix.diagonal (fun i => a ^ (t i).val) := by
  refine physical_cubicTorus_orthonormal_coordinates hF (by omega) D hU hD C ρ hρ hFaithful ?_ hPerm
  intro t
  obtain ⟨w,hw,he⟩ := cubicTorus_sumZero_mem_doubled_derivedSeries hF G hk h₃
    u hu z hz D hU hD hDdet hzD m t.val t.property
  exact hCore ⟨w,hw,congrArg (conjugationHom C) he⟩

theorem physical_cubicTorus_coordinates (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (C : AmbientGroup n)
    (ρ : StandardSU F n →* AmbientGroup n) (hρ : Function.Injective ρ)
    (hFaithful : Function.Injective (cubicTorusMatrix (n := n) D))
    (hRange : ∀ t : sumZero n,
      conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t.val)) ∈ ρ.range)
    (hPerm : ∀ π : Equiv.Perm (Fin n), ∃ (α : MulAut (StandardSU F n)) (A : GL (Fin n) F),
      (∀ g, ρ (α g) = conjugationHom (conjugationHom C (physicalPermutationHom n π)) (ρ g)) ∧
      ∀ g, (α g).val = A * g.val * A⁻¹) :
    ∃ (a : F) (T : StandardSU F n ≃* SUid (unitaryInvolution F 2 1) n), a ≠ 1 ∧
      ∀ t : Exponents n, t ∈ sumZero n → ∃ g : StandardSU F n,
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ ((T g).val : Matrix (Fin n) (Fin n) F) =
            Matrix.diagonal (fun i => a ^ (t i).val) := by
  obtain ⟨a,P,hP,ha,hT⟩ :=
    physical_cubicTorus_orthonormal_coordinates hF hn D hU hD C ρ hρ hFaithful hRange hPerm
  exact ⟨a,conjEquiv P hP,ha,hT⟩

theorem physical_cubicTorus_coordinates_of_actual_derived
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 4 ≤ k) (h₃ : 3 ∣ k)
    (D : UnaryMatrix) (hU : GateSemantics.IsUnitary D) (hD : D^3 = 1) (hDdet : D.det = 1)
    (C : AmbientGroup (k+k)) (ρ : StandardSU F (k+k) →* AmbientGroup (k+k))
    (hρ : Function.Injective ρ) (hFaithful : Function.Injective (cubicTorusMatrix (n := k+k) D))
    (u : StandardSU F k →* AmbientGroup k) (hu : ∀ g, u g ∈ widthGroup G k)
    (z : StandardSU F k) (hz : z^3 = 1) (hzD : project (u z) = project (collectiveUnit D k hU))
    (m : ℕ)
    (hCore : (derivedSeries (widthGroup G (k+k)) m).map
      ((conjugationHom C).comp (widthGroup G (k+k)).subtype) ≤ ρ.range)
    (hPerm : ∀ π : Equiv.Perm (Fin (k+k)),
      ∃ (α : MulAut (StandardSU F (k+k))) (A : GL (Fin (k+k)) F),
        (∀ g, ρ (α g) = conjugationHom (conjugationHom C (physicalPermutationHom (k+k) π)) (ρ g)) ∧
        ∀ g, (α g).val = A * g.val * A⁻¹) :
    ∃ (a : F) (T : StandardSU F (k+k) ≃* SUid (unitaryInvolution F 2 1) (k+k)), a ≠ 1 ∧
      ∀ t : Exponents (k+k), t ∈ sumZero (k+k) → ∃ g : StandardSU F (k+k),
        project (conjugationHom C (cubicTorus D hU hD (Multiplicative.ofAdd t))) =
          project (ρ g) ∧ ((T g).val : Matrix (Fin (k+k)) (Fin (k+k)) F) =
            Matrix.diagonal (fun i => a ^ (t i).val) := by
  obtain ⟨a,P,hP,ha,hT⟩ := physical_cubicTorus_orthonormal_coordinates_of_actual_derived hF G hk h₃
    D hU hD hDdet C ρ hρ hFaithful u hu z hz hzD m hCore hPerm
  exact ⟨a,conjEquiv P hP,ha,hT⟩

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
