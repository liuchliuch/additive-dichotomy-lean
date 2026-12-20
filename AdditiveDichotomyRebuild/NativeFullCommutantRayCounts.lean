import AdditiveDichotomyRebuild.NativeHExactRayCover

/-! Exact counting of actual invertible native tensor rays. -/

namespace AdditiveDichotomyRebuild.NativeFullCommutantRayCounts

open GateSemantics UnarySymmetryGroups NativeHRepresentativeCover
open ReplicaTensorEquations (LocalMatrix)
open NativeHExactRayCover SingularTensorCover ProjectiveTower
open TwoReplicaUnitaryRigidity TwoReplicaUniversalUnitary Matrix

noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

private theorem coeff_ne_zero {A : UnaryMatrix} (hA : A ≠ 0) :
    ∃ i j, A i j ≠ 0 := by
  by_contra! h
  exact hA (Matrix.ext h)

private theorem pairTensor_factor_rays {A B C D : UnaryMatrix} {c : ℂ}
    (ha : A ≠ 0) (hb : B ≠ 0) (h : pairTensor A B = c • pairTensor C D) :
    (∃ a : ℂ, a ≠ 0 ∧ A = a • C) ∧ (∃ b : ℂ, b ≠ 0 ∧ B = b • D) := by
  obtain ⟨u, v, huv⟩ := coeff_ne_zero hb
  obtain ⟨i, j, hij⟩ := coeff_ne_zero ha
  have hAC : A = (c * D u v / B u v) • C := by
    ext k l
    have he := congrArg (fun M : PairMatrix => M (k,u) (l,v)) h
    change A k l * B u v = c * (C k l * D u v) at he
    change A k l = (c * D u v / B u v) * C k l
    apply mul_right_cancel₀ huv
    rw [he]
    field_simp
  have hBD : B = (c * C i j / A i j) • D := by
    ext k l
    have he := congrArg (fun M : PairMatrix => M (i,k) (j,l)) h
    change A i j * B k l = c * (C i j * D k l) at he
    change B k l = (c * C i j / A i j) * D k l
    apply mul_left_cancel₀ hij
    rw [he]
    field_simp
  exact ⟨⟨_, fun hz => ha (by simpa [hz] using hAC), hAC⟩,
    ⟨_, fun hz => hb (by simpa [hz] using hBD), hBD⟩⟩

private theorem localSwap_ne_pairTensor (A B : UnaryMatrix) :
    localSwap ≠ pairTensor A B := by
  intro h
  have h00 : 1 = A 0 0 * B 0 0 :=
    congrArg (fun M : PairMatrix => M (0,0) (0,0)) h
  have h01 : 0 = A 0 0 * B 1 1 :=
    congrArg (fun M : PairMatrix => M (0,1) (0,1)) h
  have h11 : 1 = A 1 1 * B 1 1 :=
    congrArg (fun M : PairMatrix => M (1,1) (1,1)) h
  have hA : A 0 0 ≠ 0 := fun hz => by simp [hz] at h00
  have hB : B 1 1 = 0 := (mul_eq_zero.mp h01.symm).resolve_left hA
  simp [hB] at h11

private theorem pairTensor_ne_swapped {A B C D : UnaryMatrix} (hC : IsUnitary C)
    (hD : IsUnitary D) {c : ℂ} (hc : c ≠ 0) :
    pairTensor A B ≠ c • (pairTensor C D * localSwap) := by
  intro h
  have he := congrArg (fun T : PairMatrix => pairTensor C.conjTranspose D.conjTranspose * T) h
  rw [pairTensor_mul, mul_smul_comm, ← mul_assoc, pairTensor_mul, hC.1, hD.1,
    pairTensor_one, one_mul] at he
  apply localSwap_ne_pairTensor (c⁻¹ • (C.conjTranspose * A)) (D.conjTranspose * B)
  have hscale := pairTensor_smul_factors c⁻¹ 1 (C.conjTranspose * A) (D.conjTranspose * B)
  rw [one_smul, mul_one] at hscale
  rw [hscale, show pairTensor (C.conjTranspose * A) (D.conjTranspose * B) = c • localSwap from he,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem unitary_ne_zero {t : ℕ} {A : LocalMatrix t} (hA : IsUnitary A) : A ≠ 0 := by
  intro ha
  have h := hA.1
  rw [ha, Matrix.conjTranspose_zero, zero_mul] at h
  exact zero_ne_one h

private theorem frameMatrix_ne_zero (A : U2) : matrix A ≠ 0 := by
  intro ha
  have h := (matrix_unitary A).1
  rw [ha, Matrix.conjTranspose_zero, zero_mul] at h
  exact zero_ne_one h

private theorem hFactors_eq {G : GateLibrary} {a b d e : H G} {c : ℂ}
    (h : pairTensor (matrix (representative G a)) (matrix (representative G b)) =
      c • pairTensor (matrix (representative G d)) (matrix (representative G e))) :
    a = d ∧ b = e := by
  obtain ⟨ha,hb⟩ := pairTensor_factor_rays (frameMatrix_ne_zero _) (frameMatrix_ne_zero _) h
  have hproj {p q : H G}
      (h : ∃ c : ℂ, c ≠ 0 ∧ matrix (representative G p) = c • matrix (representative G q)) : p = q := by
    apply Subtype.ext
    have hp := (projectivize_eq_iff (representative G q) (representative G p)).mpr h
    rw [projectivize_representative, projectivize_representative] at hp
    exact hp.symm
  exact ⟨hproj ha, hproj hb⟩

/-- The two factors and the swap flag are uniquely determined by the ray. -/
theorem hPairRay_injective (G : GateLibrary) : Function.Injective (hPairRay G) := by
  rintro ⟨a,b,s⟩ ⟨d,e,t⟩ hr
  have hm : hPairMatrix G (a,b,s) ∈ hPairRay G (d,e,t) := by
    rw [← hr]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hc0 : c ≠ 0 := by
    intro hz
    apply unitary_ne_zero (hPairMatrix_unitary G (a,b,s))
    simpa [hz] using hc.symm
  have hd : (if s then pairTensor (matrix (representative G a)) (matrix (representative G b)) *
        localSwap else pairTensor (matrix (representative G a)) (matrix (representative G b))) =
      c • (if t then pairTensor (matrix (representative G d)) (matrix (representative G e)) *
        localSwap else pairTensor (matrix (representative G d)) (matrix (representative G e))) := by
    apply encodePairMatrix_injective
    change hPairMatrix G (a,b,s) = c • hPairMatrix G (d,e,t)
    exact hc.symm
  cases s <;> cases t
  · obtain ⟨rfl,rfl⟩ := hFactors_eq (by simpa using hd)
    rfl
  · exact (pairTensor_ne_swapped (matrix_unitary _) (matrix_unitary _) hc0
      (by simpa using hd)).elim
  · have hrev : pairTensor (matrix (representative G d)) (matrix (representative G e)) =
        c⁻¹ • (pairTensor (matrix (representative G a)) (matrix (representative G b)) *
          localSwap) := by
      simp only [Bool.false_eq_true, ite_false, ite_true] at hd
      rw [hd, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact (pairTensor_ne_swapped (matrix_unitary _) (matrix_unitary _) (inv_ne_zero hc0) hrev).elim
  · simp only [ite_true] at hd
    have hcancel := congrArg (fun T : PairMatrix => T * localSwap) hd
    simp only [smul_mul_assoc, mul_assoc, localSwap_square, mul_one] at hcancel
    obtain ⟨rfl,rfl⟩ := hFactors_eq hcancel
    rfl

theorem compatibleHRays_eq_candidates_of_H_eq_K (G : GateLibrary) (hHK : H G = K G) :
    compatibleHRays G = hCandidateRays G := by
  apply Set.Subset.antisymm (compatibleHRays_subset_candidates G)
  rintro _ ⟨i, rfl⟩
  have hall (q : H G) (g : Fin G.size) : characterValue G g q = 1 := by
    have hq : (q : PU2) ∈ K G := hHK ▸ q.property
    exact congrArg Units.val ((mem_K_iff_nativeCharacters_one G q).mp hq g)
  exact ⟨i, fun g => by rw [hall i.1 g, hall i.2.1 g, one_mul], rfl⟩

/-- Exact cardinality of the actual invertible tensor zero set under H = K. -/
theorem invertibleNativeRays_card_eq {G : GateLibrary}
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hHK : H G = K G) :
    Nat.card (invertibleNativeRays G) = 2 * Nat.card (K G) ^ 2 := by
  rw [← residual_compatibleHRays_eq_invertibleNativeRays hf hp hm,
    compatibleHRays_eq_candidates_of_H_eq_K G hHK]
  change Nat.card (Set.range (hPairRay G)) = _
  rw [← Nat.card_congr (Equiv.ofInjective (hPairRay G) (hPairRay_injective G)),
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, ← hHK]
  ring

end

end AdditiveDichotomyRebuild.NativeFullCommutantRayCounts
