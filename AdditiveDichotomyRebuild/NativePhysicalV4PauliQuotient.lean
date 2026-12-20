import AdditiveDichotomyRebuild.NativePhysicalV4Sector

/-! The actual four global Pauli cosets are the sector rays. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The phase-free right cosets of the four physical global Paulis. -/
def SameGlobalCoset {n : ℕ} (p q : Label n) : Prop :=
  ∃ c : Fin 4, p = labelProduct q (globalLabel n c)

theorem labelProduct_global_zero {n : ℕ} (p : Label n) :
    labelProduct p (globalLabel n 0) = p := by
  funext i
  unfold labelProduct globalLabel
  generalize p i = a
  fin_cases a <;> rfl

theorem factorProduct_zero_left (c : Fin 4) : factorProduct 0 c = c := by
  fin_cases c <;> rfl

private theorem trace_globalPauli_nontrivial {n : ℕ} (hn : 0 < n)
    {c : Fin 4} (hc : c ≠ 0) : Matrix.trace (globalPauli n c) = 0 := by
  have hd : globalLabel n c ≠ globalLabel n 0 := fun he => hc (congrFun he ⟨0,hn⟩)
  have h := pauli_trace_orthogonal (globalLabel n c) (globalLabel n 0)
  change Matrix.trace (globalPauli n c * globalPauli n 0) = _ at h
  simpa only [globalPauli_zero,mul_one,ite_eq_right hd] using h

private theorem trace_identity (n : ℕ) : Matrix.trace (1 : QubitMatrix n) = (2 : ℂ)^n := by
  have h := pauli_trace_orthogonal (globalLabel n 0) (globalLabel n 0)
  change Matrix.trace (globalPauli n 0 * globalPauli n 0) = _ at h
  simpa only [globalPauli_zero,one_mul,ite_true] using h

theorem trace_jointProjector {n : ℕ} (hn : 0 < n) (a b : Bit) :
    (jointProjector (n := n) a b).trace = (1/4 : ℂ) * (2 : ℂ)^n := by
  rw [jointProjector_expand,globalX_mul_globalZ]
  simp only [Matrix.trace_smul, Matrix.trace_add, trace_identity,smul_eq_mul,
    trace_globalPauli_nontrivial hn (by decide : (1:Fin 4) ≠ 0),
    trace_globalPauli_nontrivial hn (by decide : (2:Fin 4) ≠ 0),
    trace_globalPauli_nontrivial hn (by decide : (3:Fin 4) ≠ 0),mul_zero,add_zero]

theorem trace_jointProjector_ne_zero {n : ℕ} (hn : 0 < n) (a b : Bit) :
    (jointProjector (n := n) a b).trace ≠ 0 := by
  rw [trace_jointProjector hn]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

/-- Each physical joint sector has one quarter of the total Hilbert dimension. -/
theorem finrank_jointSector {n : ℕ} (hn : Even n) (hn₂ : 2 ≤ n) (a b : Bit) :
    Module.finrank ℂ (jointSector n a b) = 2^(n-2) := by
  let P := jointProjector (n := n) a b
  let F := (asOperator P).toLinearMap
  have hid : IsIdempotentElem F := by
    change F * F = F
    apply LinearMap.ext
    intro x
    change asOperator P (asOperator P x) = asOperator P x
    rw [← asOperator_mul_apply,jointProjector_idempotent hn]
  have ht : LinearMap.trace ℂ (PhysicalSpace n) F = P.trace := by
    change LinearMap.trace ℂ (PhysicalSpace n) (asOperator P).toLinearMap = P.trace
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq]
  have hpow : (2 : ℂ)^n = 4 * (2 : ℂ)^(n-2) := by
    calc
      _ = (2 : ℂ)^((n-2)+2) := congrArg (fun k : ℕ => (2 : ℂ)^k) (by omega)
      _ = _ := by rw [pow_add]; ring
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem F).mpr hid).trace
  change LinearMap.trace ℂ (PhysicalSpace n) F = (Module.finrank ℂ (jointSector n a b) : ℂ) at h
  have hcast : (Module.finrank ℂ (jointSector n a b) : ℂ) = (2 : ℂ)^(n-2) := by
    rw [← h,ht]
    change (jointProjector (n := n) a b).trace = _
    rw [trace_jointProjector (by omega),hpow]
    ring
  exact_mod_cast hcast

private theorem trace_pauli_mul_globals {n : ℕ} (p q : Label n) (c : Fin 4) :
    Matrix.trace ((pauli p * pauli q) * globalPauli n c) =
      if p = labelProduct q (globalLabel n c) then labelPhase q (globalLabel n c) * (2:ℂ)^n else 0 := by
  rw [Matrix.mul_assoc,globalPauli,pauli_product q,mul_smul_comm,Matrix.trace_smul,
    pauli_trace_orthogonal]
  split <;> simp [*]

/-- Distinct phase-free cosets are orthogonal for the literal sector trace. -/
theorem trace_pauli_pair_projector_eq_zero {n : ℕ} (a b : Bit) {p q : Label n}
    (hpq : ¬ SameGlobalCoset p q) :
    Matrix.trace ((pauli p * pauli q) * jointProjector a b) = 0 := by
  have hg (c : Fin 4) : Matrix.trace ((pauli p * pauli q) * globalPauli n c) = 0 := by
    rw [trace_pauli_mul_globals,ite_eq_right (fun he => hpq ⟨c,he⟩)]
  have h0 : Matrix.trace (pauli p * pauli q) = 0 := by simpa using hg 0
  rw [jointProjector_expand,globalX_mul_globalZ]
  simp only [mul_smul_comm,mul_add,mul_one,Matrix.trace_smul,Matrix.trace_add,
    h0,hg 1,hg 2,hg 3,smul_zero,zero_add]

/-- Extension by zero has the same Hilbert–Schmidt pairing as restriction. -/
theorem compressed_paulis_trace_pair {n : ℕ} (hn : Even n) (a b : Bit) (p q : Label n) :
    Matrix.trace ((jointCompressed a b (pauli p)).conjTranspose * jointCompressed a b (pauli q)) =
      Matrix.trace ((pauli p * pauli q) * jointProjector a b) := by
  let P := jointProjector (n := n) a b
  calc
    _ = Matrix.trace ((P * (pauli p * pauli q)) * P) := by
      simp only [jointCompressed,Matrix.conjTranspose_mul,jointProjector_hermitian hn,
        pauli_hermitian,Matrix.mul_assoc,P]
    _ = Matrix.trace ((P * P) * (pauli p * pauli q)) := by
      rw [Matrix.trace_mul_comm (P * (pauli p * pauli q)) P,Matrix.mul_assoc]
    _ = _ := by
      change Matrix.trace ((jointProjector a b * jointProjector a b) * (pauli p * pauli q)) = _
      rw [jointProjector_idempotent hn,Matrix.trace_mul_comm]

private theorem globalPauli_scalar_on_sector {n : ℕ} (hn : Even n) (a b : Bit) (c : Fin 4) :
    ∃ s : ℂ, s ≠ 0 ∧ globalPauli n c * jointProjector a b = s • jointProjector a b := by
  fin_cases c
  · exact ⟨1,one_ne_zero,by simp⟩
  · exact ⟨sectorSign a,sectorSign_ne_zero _,globalX_mul_jointProjector a b⟩
  · let f : ℂ := (-Complex.I)^n
    have hf : f ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    refine ⟨f⁻¹ * (sectorSign b * sectorSign a),mul_ne_zero (inv_ne_zero hf)
      (mul_ne_zero (sectorSign_ne_zero _) (sectorSign_ne_zero _)),?_⟩
    have h : f • (globalY n * jointProjector a b) = (sectorSign b * sectorSign a) • jointProjector a b := by
      calc
        _ = (globalX n * globalZ n) * jointProjector a b := by
          rw [globalX_mul_globalZ,smul_mul_assoc]
        _ = _ := by
          rw [Matrix.mul_assoc,globalZ_mul_jointProjector hn,mul_smul_comm,
            globalX_mul_jointProjector,smul_smul]
    have he := congrArg (fun M : QubitMatrix n => f⁻¹ • M) h
    change globalY n * jointProjector a b = _
    simpa only [smul_smul,inv_mul_cancel₀ hf,one_smul] using he
  · exact ⟨sectorSign b,sectorSign_ne_zero _,globalZ_mul_jointProjector hn a b⟩

/-- The two compressed nonzero rays agree precisely when the physical
labels differ by multiplication by one global Pauli label. -/
theorem compressed_pauliRay_eq_iff {n : ℕ} (hn : Even n) (hn₀ : 0 < n) (a b : Bit) (p q : Label n) :
    (∃ c : ℂ, c ≠ 0 ∧ jointCompressed a b (pauli p) = c • jointCompressed a b (pauli q)) ↔
      SameGlobalCoset p q := by
  constructor
  · rintro ⟨c,_,hc⟩
    by_contra he
    have h := congrArg (fun M : QubitMatrix n => Matrix.trace (pauli p * M)) hc
    change Matrix.trace (pauli p * (pauli p * jointProjector a b)) =
      Matrix.trace (pauli p * (c • (pauli q * jointProjector a b))) at h
    rw [mul_smul_comm,Matrix.trace_smul,← Matrix.mul_assoc (pauli p) (pauli q),
      trace_pauli_pair_projector_eq_zero a b he,smul_zero,
      ← Matrix.mul_assoc (pauli p) (pauli p),pauli_square,one_mul] at h
    exact trace_jointProjector_ne_zero hn₀ a b h
  · rintro ⟨g,hg⟩
    obtain ⟨s,hs,hS⟩ := globalPauli_scalar_on_sector hn a b g
    let f := labelPhase q (globalLabel n g)
    have hf : f ≠ 0 := labelPhase_ne_zero _ _
    have h : f • jointCompressed a b (pauli p) = s • jointCompressed a b (pauli q) := by
      unfold jointCompressed
      calc
        _ = (pauli q * globalPauli n g) * jointProjector a b := by
          rw [globalPauli,pauli_product q,← hg,smul_mul_assoc]
        _ = _ := by rw [Matrix.mul_assoc,hS,mul_smul_comm]
    refine ⟨f⁻¹*s,mul_ne_zero (inv_ne_zero hf) hs,?_⟩
    have he := congrArg (fun M : QubitMatrix n => f⁻¹ • M) h
    simpa only [smul_smul,inv_mul_cancel₀ hf,one_smul] using he

/-- Every physical Pauli has nonzero right compression. -/
theorem jointCompressed_pauli_ne_zero {n : ℕ} (hn : 0 < n) (a b : Bit) (p : Label n) :
    jointCompressed a b (pauli p) ≠ 0 := by
  intro h
  have he := congrArg (fun M : QubitMatrix n => Matrix.trace (pauli p * M)) h
  change Matrix.trace (pauli p * (pauli p * jointProjector a b)) = _ at he
  rw [← Matrix.mul_assoc,pauli_square,one_mul,mul_zero,Matrix.trace_zero] at he
  exact trace_jointProjector_ne_zero hn a b he

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
