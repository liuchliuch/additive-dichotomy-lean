import AdditiveDichotomyRebuild.NativePauliNormalizerTraceAction

/-! The rank obstruction used in the prime-width semilinear alternative.
An involution has no image in an odd quotient. A nonidentity involution
of a two-dimensional characteristic-two module has displacement rank one
over the field, which becomes the field degree over the binary field. -/
namespace AdditiveDichotomyRebuild.NativePauliSemilinearInvolution

open NativeExtraspecialOperatorBasis NativePauliNormalizerTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem involution_mem_of_odd_quotient {Q : Type*} [Group Q] (K : Subgroup Q) [K.Normal]
    (hodd : Odd (Nat.card (Q ⧸ K))) (u : Q) (hu : u^2 = 1) : u ∈ K := by
  let v := QuotientGroup.mk' K u
  have hv : v^2 = 1 := by
    change (QuotientGroup.mk' K u)^2 = 1
    rw [← map_pow,hu,map_one]
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hv) with h | h
  · apply (QuotientGroup.eq_one_iff u).mp
    change v = 1
    have hh := pow_orderOf_eq_one v
    simpa only [h,pow_one] using hh
  · apply (hodd.not_two_dvd_nat _).elim
    rw [← h]
    exact orderOf_dvd_natCard v

variable {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

theorem field_displacement_rank (u : V ≃ₗ[F] V) (hV : Module.finrank F V = 2)
    (hu : u^2 = 1) (hne : u ≠ 1) :
    Module.finrank F (u.toLinearMap - LinearMap.id).range = 1 := by
  let D := u.toLinearMap - LinearMap.id
  have huu (v : V) : u (u v) = v := by
    have h := congrArg (fun f : V ≃ₗ[F] V => f v) hu
    rw [pow_two] at h
    exact h
  have hnilpotent (v : V) : D (D v) = 0 := by
    change u (u v-v) - (u v-v) = 0
    rw [map_sub,huu]
    rw [show v-u v-(u v-v) = (v-u v)+(v-u v) by abel, ← two_smul F]
    have h2 : (2:F) = 0 := CharP.cast_eq_zero F 2
    rw [h2,zero_smul]
  have hrange : D.range ≤ D.ker := by
    rintro v ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (hnilpotent w)
  have hD : D ≠ 0 := by
    intro h
    apply hne
    ext v
    have hv := congrArg (fun f : V →ₗ[F] V => f v) h
    change u v-v = 0 at hv
    exact sub_eq_zero.mp hv
  have hpos : 0 < Module.finrank F D.range := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hD (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have hle := Submodule.finrank_mono hrange
  have hsum := D.finrank_range_add_finrank_ker
  change Module.finrank F D.range = 1
  omega

variable [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F] [Module (ZMod 2) V]
  [IsScalarTower (ZMod 2) F V]

/-- The characteristic-two two-dimensional rank formula after restriction
to the actual binary field, with the field degree derived from its order. -/
theorem binary_displacement_rank (u : V ≃ₗ[F] V) (hV : Module.finrank F V = 2)
    (hu : u^2 = 1) (hne : u ≠ 1) {d : ℕ} (hF : Nat.card F = 2^d) :
    Module.finrank (ZMod 2) (u.toLinearMap.restrictScalars (ZMod 2) - LinearMap.id).range =
      d := by
  let D := u.toLinearMap - LinearMap.id
  have he : D.restrictScalars (ZMod 2) =
      u.toLinearMap.restrictScalars (ZMod 2) - LinearMap.id := by
    ext v
    rfl
  have hDim : Module.finrank (ZMod 2) F = d := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [Nat.card_zmod,hF] at hc
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hc).symm
  rw [← he,LinearMap.range_restrictScalars]
  change Module.finrank (ZMod 2) D.range = d
  rw [← Module.finrank_mul_finrank (ZMod 2) F D.range,hDim]
  rw [show Module.finrank F D.range = 1 from field_displacement_rank u hV hu hne,mul_one]

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Module (ZMod 2) (Additive P)] [FiniteDimensional (ZMod 2) (Additive P)]
  [Module F (Additive P)] [FiniteDimensional F (Additive P)]
  [IsScalarTower (ZMod 2) F (Additive P)]

/-- The trace of a physical swap is incompatible with the field-linear
involution in the semilinear model of degree greater than two. The
comparison uses the actual Pauli-normalizer action of the original unit. -/
theorem field_involution_excluded_by_swap_trace (s : System P ι) (U : MatUnit ι)
    (hNorm : project U ∈ Subgroup.normalizer
      ((NativeExtraspecialPauliFrameProjective.labelProjective s).range : Set (ProjectiveMatrixGroup ι)))
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (hdim : 2 ≤ Module.finrank (ZMod 2) (Additive P))
    (htrace : ‖Matrix.trace (U : Mat ι)‖^2 =
      (2:ℝ) ^ (Module.finrank (ZMod 2) (Additive P)-2))
    (u : Additive P ≃ₗ[F] Additive P) (hV : Module.finrank F (Additive P) = 2)
    (hu : u^2 = 1) (hne : u ≠ 1) {d : ℕ} (hF : Nat.card F = 2^d) (hd : 2 < d)
    (hmodel : binaryAction (labelActionOfNormalizer s U hNorm) =
      u.toLinearMap.restrictScalars (ZMod 2)) : False := by
  have hr := rank_labelActionOfNormalizer_sub_id_eq_two s U hNorm hU hdim htrace
  rw [hmodel,binary_displacement_rank u hV hu hne hF] at hr
  omega

end
end AdditiveDichotomyRebuild.NativePauliSemilinearInvolution
