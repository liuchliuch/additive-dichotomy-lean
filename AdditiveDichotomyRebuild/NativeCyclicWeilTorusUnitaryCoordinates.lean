import AdditiveDichotomyRebuild.NativeCyclicWeilTorusCoordinates
import AdditiveDichotomyRebuild.NativeCanonicalWeilOrbitsMatrix

/-! A faithful ordinary special-unitary action of the actual sum-zero torus
has orthonormal coordinate weights after one common unitary basis change. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix NativeCanonicalWeilOrbits
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private def torusNaturalAction (τ : TorusElements n →* StandardSU F n) :
    TorusElements n →* Module.End F (Fin n → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).toAlgHom.toMonoidHom.comp
    ((Units.coeHom _).comp ((StandardSU F n).subtype.comp τ))

private theorem torusNaturalAction_injective
    (τ : TorusElements n →* StandardSU F n) (hτ : Function.Injective τ) :
    Function.Injective (torusNaturalAction τ) := by
  intro x y hxy
  apply hτ
  apply Subtype.ext
  apply Units.ext
  exact Matrix.toLinAlgEquiv'.injective hxy

private theorem torusNaturalAction_preserves (hF : Nat.card F = 4)
    (τ : TorusElements n →* StandardSU F n) (t : TorusElements n) (x y : Fin n → F) :
    naturalForm hF n (torusNaturalAction τ t x) (torusNaturalAction τ t y) =
      naturalForm hF n x y := by
  change naturalForm hF n ((τ t) • x) ((τ t) • y) = naturalForm hF n x y
  simp only [← naturalFormEquiv_apply hF]
  exact mem_sesqUnitaryGroup.mp
    (mem_sesqSpecialUnitaryGroup.mp (naturalFormEquiv hF n (τ t)).property).1 x y

omit [Finite F] [CharP F 2] in
private theorem unit_value_norm (hF : Nat.card F = 4) (u : Fˣ) :
    (fourField hF).bar (u : F) * u = 1 := by
  have hcard : Nat.card Fˣ = 3 := by rw [Nat.card_units,hF]
  have h3 : u^3 = 1 := by rw [← hcard,pow_card_eq_one']
  have h3' : (u : F)^3 = 1 := congrArg Units.val h3
  rw [(fourField hF).bar_apply]
  change (u : F)^2 * u = 1
  rw [← pow_succ]
  exact h3'

private theorem coordinateEigenbasis_orthonormal (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (τ : TorusElements n →* StandardSU F n)
    (q : TorusUnitEncoding F) (c : ZMod 3) (hc : c ≠ 0)
    (b : Module.Basis (Fin n) F (Fin n → F))
    (hb : ∀ (t : sumZero n) (i : Fin n),
      torusNaturalAction τ (Multiplicative.ofAdd t) (b i) =
        torusUnitValue q (c * t.val i) • b i) :
    ∀ i j, naturalForm hF n (b i) (b j) = if i = j then 1 else 0 := by
  let B := naturalForm hF n
  have hB : B.IsOrthoᵢ b := by
    intro i j hij
    have hne : c • coordinateWeight i ≠ c • coordinateWeight j := by
      exact fun he => hij (scaledCoordinateWeight_injective hn hc he)
    have hne' : (fun t : sumZero n => c * t.val i) ≠ fun t => c * t.val j := by
      intro he
      apply hne
      ext t
      exact congrFun he t
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hne'
    let u : F := torusUnitValue q (c * t.val i)
    let v : F := torusUnitValue q (c * t.val j)
    have hnorm : (fourField hF).bar u * u = 1 :=
      unit_value_norm hF (q (Multiplicative.ofAdd (c * t.val i)))
    have hneuv : u ≠ v := fun he => ht (torusUnitValue_injective q he)
    have hbar : (fourField hF).bar u ≠ 0 := fun h => by rw [h,zero_mul] at hnorm; exact zero_ne_one hnorm
    have hfac : (fourField hF).bar u * v ≠ 1 := by
      intro h
      apply hneuv
      exact mul_left_cancel₀ hbar (hnorm.trans h.symm)
    have hpres := torusNaturalAction_preserves hF τ (Multiplicative.ofAdd t) (b i) (b j)
    rw [hb,hb] at hpres
    change B (u • b i) (v • b j) = B (b i) (b j) at hpres
    simp only [map_smulₛₗ,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul] at hpres
    have hz : ((fourField hF).bar u * v - 1) * B (b i) (b j) = 0 := by
      rw [sub_mul,one_mul,mul_comm ((fourField hF).bar u) v,mul_assoc,hpres,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hfac)
  intro i j
  by_cases h : i = j
  · subst j
    simpa using (naturalNorm_eq_zero_or_eq_one hF (b i)).resolve_left
      (hB.not_isOrtho_basis_self_of_separatingLeft (naturalForm_separatingLeft hF) i)
  · rw [ite_eq_right h]
    exact hB h

/-- The simultaneous natural eigenbasis produces an ordinary special-unitary
coordinate identification. The cubic scalar is attached to the same physical
exponents, so no individual block basis has to be chosen. -/
theorem exists_torus_SU_coordinates (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (τ : TorusElements n →* StandardSU F n) (hτ : Function.Injective τ)
    (hperm : ∀ π : Equiv.Perm (Fin n), ∃ A : GL (Fin n) F, ∀ t : sumZero n,
      (τ (Multiplicative.ofAdd t)).val * A =
        A * (τ (Multiplicative.ofAdd (permuteTorusExponent π t))).val) :
    ∃ a : F, a ≠ 1 ∧ ∃ (P : GL (Fin n) F)
      (hP : conjTr (unitaryInvolution F 2 1) (P : Matrix (Fin n) (Fin n) F) *
        (P : Matrix (Fin n) (Fin n) F) = antidiag n),
      ∀ t : sumZero n,
        ((conjEquiv P hP (τ (Multiplicative.ofAdd t))).val : Matrix (Fin n) (Fin n) F) =
          Matrix.diagonal (fun i => a ^ (t.val i).val) := by
  classical
  obtain ⟨q⟩ := exists_torusUnitEncoding hF
  let T := torusNaturalAction τ
  have hT := torus_action_nontrivial_of_injective (show 2 ≤ n by omega) T
    (torusNaturalAction_injective τ hτ)
  have hp (π : Equiv.Perm (Fin n)) : ∃ A : (Fin n → F) ≃ₗ[F] (Fin n → F),
      ∀ (t : sumZero n) (x : Fin n → F),
        T (Multiplicative.ofAdd t) (A x) =
          A (T (Multiplicative.ofAdd (permuteTorusExponent π t)) x) := by
    obtain ⟨A,hA⟩ := hperm π
    refine ⟨(Matrix.GeneralLinearGroup.toLin A).toLinearEquiv,fun t x => ?_⟩
    change (τ (Multiplicative.ofAdd t)).val.val *ᵥ (A.val *ᵥ x) =
      A.val *ᵥ ((τ (Multiplicative.ofAdd (permuteTorusExponent π t))).val.val *ᵥ x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact congrArg (fun g : GL (Fin n) F => g.val *ᵥ x) (hA t)
  obtain ⟨a,b,ha,c,hc,hac,hb⟩ := exists_torusCoordinateEigenbasis hn
    (show Module.finrank F (Fin n → F) = n by simp) q T hT hp
  have hb' (t : sumZero n) (i : Fin n) :
      torusNaturalAction τ (Multiplicative.ofAdd t) (b i) =
        torusUnitValue q (c * t.val i) • b i := by
    rw [torusUnitValue_pow,← hac]
    exact hb t i
  have hB := coordinateEigenbasis_orthonormal hF hn τ q c hc b hb'
  let σ := unitaryInvolution F 2 1
  let P : GL (Fin n) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun)
  let Pm := (P : Matrix (Fin n) (Fin n) F)
  let Qm := ((P⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  have hpL : Matrix.GeneralLinearGroup.toLin P =
      LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun := MulEquiv.apply_symm_apply _ _
  have hqL : Matrix.GeneralLinearGroup.toLin P⁻¹ =
      LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm := by
    rw [map_inv,hpL]
    rfl
  have hp_vec (x : Fin n → F) : Pm *ᵥ x = b.equivFun x :=
    congrArg (fun U : LinearMap.GeneralLinearGroup F (Fin n → F) => U.val x) hpL
  have hq_vec (i : Fin n) : Qm *ᵥ Pi.single i 1 = b i := by
    have he := congrArg
      (fun U : LinearMap.GeneralLinearGroup F (Fin n → F) => U.val (Pi.single i 1)) hqL
    change Qm *ᵥ Pi.single i 1 = b.equivFun.symm (Pi.single i 1) at he
    exact he.trans (by simp [Module.Basis.equivFun_symm_apply])
  have hbar : (fourField hF).bar = σ.toRingHom := by
    ext x
    exact ((fourField hF).bar_apply x).trans (unitaryInvolution_apply F 2 1 x).symm
  have hm : Qm.map (fourField hF).bar = Qm.map σ :=
    congrArg (fun f : F →+* F => Qm.map f) hbar
  have hQ : conjTr σ Qm * antidiag n * Qm = 1 := by
    ext i j
    have h := gramForm_mulVec (fourField hF) (antidiag n) Qm (Pi.single i 1) (Pi.single j 1)
    rw [hq_vec,hq_vec,gramForm_single,hm] at h
    change naturalForm hF n (b i) (b j) =
      ((conjTr σ Qm * antidiag n * Qm : Matrix (Fin n) (Fin n) F) i j) at h
    have hone : (1 : Matrix (Fin n) (Fin n) F) i j = if i = j then 1 else 0 := Matrix.one_apply
    exact h.symm.trans ((hB i j).trans hone.symm)
  have hQP : Qm * Pm = 1 := by
    change (P⁻¹ : GL (Fin n) F).val * P.val = 1
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  have hP : conjTr σ Pm * Pm = antidiag n := by
    calc
      _ = conjTr σ Pm * (conjTr σ Qm * antidiag n * Qm) * Pm := by rw [hQ,Matrix.mul_one]
      _ = (conjTr σ Pm * conjTr σ Qm) * antidiag n * (Qm * Pm) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← conjTr_mul,hQP,conjTr_one,Matrix.one_mul,Matrix.mul_one]
  refine ⟨a,ha,P,hP,fun t => ?_⟩
  apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).injective
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  simp only [Pi.basisFun_apply]
  change (Pm * ((τ (Multiplicative.ofAdd t)).val : Matrix (Fin n) (Fin n) F) * Qm)
      *ᵥ (Pi.single i 1) = Matrix.diagonal (fun j => a ^ (t.val j).val) *ᵥ (Pi.single i 1)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hq_vec]
  change Pm *ᵥ (T (Multiplicative.ofAdd t) (b i)) = _
  rw [hb t i,Matrix.mulVec_smul,hp_vec]
  funext j
  rw [Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst j
    simp [Module.Basis.equivFun_self]
  · simp [h,Module.Basis.equivFun_self,Pi.single_eq_of_ne h]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
