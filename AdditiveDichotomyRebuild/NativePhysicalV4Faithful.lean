import AdditiveDichotomyRebuild.NativePhysicalV4PauliQuotient

/-! Proper physical supports, and the restriction of physical Pauli rays
to a simultaneous eigenspace of both global Paulis. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem supported_labels_not_sameGlobalCoset {n : ℕ} {S : Set (Fin n)} {i : Fin n}
    (hi : i ∉ S) {p q : Label n} (hp : p ∈ supportedLabels S) (hq : q ∈ supportedLabels S)
    (hpq : p ≠ q) : ¬ SameGlobalCoset p q := by
  rintro ⟨g,hg⟩
  have he := congrFun hg i
  change p i = factorProduct (q i) g at he
  rw [hp i hi,hq i hi,factorProduct_zero_left] at he
  subst g
  exact hpq (hg.trans (labelProduct_global_zero q))

/-- On one proper support, the sector trace still extracts the literal
physical Pauli coefficient. -/
theorem trace_localSpace_coefficient {n : ℕ} {S : Set (Fin n)} {i : Fin n}
    (hi : i ∉ S) (a b : Bit) {A : QubitMatrix n} (hA : A ∈ localSpace S)
    {p : Label n} (hp : p ∈ supportedLabels S) :
    Matrix.trace (pauli p * jointCompressed a b A) =
      (physicalBasis n).repr A p * (jointProjector (n := n) a b).trace := by
  classical
  let basis := physicalBasis n
  let c := basis.repr A
  have hs : (c.support : Set (Label n)) ⊆ supportedLabels S :=
    (basis.mem_span_image).mp hA
  have hrecon : (∑ q : Label n, c q • pauli q) = A := by
    simpa only [c,basis,physicalBasis_apply] using basis.sum_repr A
  have hs₁ : (∑ q : Label n, c q • Matrix.trace (pauli p * (pauli q * jointProjector a b))) =
      c p • Matrix.trace (pauli p * (pauli p * jointProjector a b)) := by
    apply Finset.sum_eq_single p
    · intro q _ hqp
      by_cases hq : q ∈ supportedLabels S
      · rw [← Matrix.mul_assoc,trace_pauli_pair_projector_eq_zero a b
          (supported_labels_not_sameGlobalCoset hi hp hq hqp.symm),smul_zero]
      · have hqc : c q = 0 := by
          by_contra h
          exact hq (hs (Finsupp.mem_support_iff.mpr h))
        rw [hqc,zero_smul]
    · simp
  change Matrix.trace (pauli p * (A * jointProjector a b)) = _
  conv_lhs => rw [← hrecon,Finset.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul]
  rw [hs₁,← Matrix.mul_assoc,pauli_square,one_mul,smul_eq_mul]

/-- Right compression is injective on a fixed proper support. -/
theorem jointCompressed_eq_zero_of_localSpace {n : ℕ} {S : Set (Fin n)} {i : Fin n}
    (hi : i ∉ S) (a b : Bit) {A : QubitMatrix n} (hA : A ∈ localSpace S)
    (hzero : jointCompressed a b A = 0) : A = 0 := by
  let basis := physicalBasis n
  let c := basis.repr A
  have hs : (c.support : Set (Label n)) ⊆ supportedLabels S :=
    (basis.mem_span_image).mp hA
  apply basis.repr.injective
  ext p
  rw [map_zero,Finsupp.zero_apply]
  change c p = 0
  by_cases hp : p ∈ supportedLabels S
  · have he := trace_localSpace_coefficient hi a b hA hp
    rw [hzero,mul_zero,Matrix.trace_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (trace_jointProjector_ne_zero
      (Nat.zero_lt_of_lt i.isLt) a b)
  · by_contra h
    exact hp (hs (Finsupp.mem_support_iff.mpr h))

theorem jointCompressed_injective_on_localSpace {n : ℕ} {S : Set (Fin n)} {i : Fin n}
    (hi : i ∉ S) (a b : Bit) {A B : QubitMatrix n}
    (hA : A ∈ localSpace S) (hB : B ∈ localSpace S)
    (h : jointCompressed a b A = jointCompressed a b B) : A = B := by
  apply sub_eq_zero.mp
  apply jointCompressed_eq_zero_of_localSpace hi a b ((localSpace S).sub_mem hA hB)
  unfold jointCompressed at h ⊢
  rw [sub_mul,h,sub_self]

/-- Proper-support faithfulness for the actual sector endomorphisms. -/
theorem jointRestriction_injective_on_localSpace {n : ℕ} (hn : Even n)
    {S : Set (Fin n)} {i : Fin n} (hi : i ∉ S) (a b : Bit) {A B : QubitMatrix n}
    (hA : A ∈ localSpace S) (hB : B ∈ localSpace S)
    (hAc : CommutesWithGlobals A) (hBc : CommutesWithGlobals B)
    (h : jointRestriction a b A hAc = jointRestriction a b B hBc) : A = B :=
  jointCompressed_injective_on_localSpace hi a b hA hB
    ((jointRestriction_eq_iff_compressed_eq hn a b hAc hBc).mp h)

theorem CommutesWithGlobals.smul {n : ℕ} {A : QubitMatrix n}
    (hA : CommutesWithGlobals A) (c : ℂ) : CommutesWithGlobals (c • A) :=
  ⟨hA.1.smul_left c,hA.2.smul_left c⟩

theorem jointRestriction_smul {n : ℕ} (a b : Bit) (c : ℂ) {A : QubitMatrix n}
    (hA : CommutesWithGlobals A) :
    jointRestriction a b (c • A) (hA.smul c) = c • jointRestriction a b A hA := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact asOperator_smul_apply c A v.val

/-- Equality of the represented Pauli rays on the actual joint sector
is precisely equality modulo the four physical global rays. -/
theorem jointRestriction_pauliRay_eq_iff {n : ℕ} (hn : Even n) (hn₀ : 0 < n)
    (a b : Bit) (p q : Label n)
    (hp : CommutesWithGlobals (pauli p)) (hq : CommutesWithGlobals (pauli q)) :
    (∃ c : ℂ, c ≠ 0 ∧ jointRestriction a b (pauli p) hp =
      c • jointRestriction a b (pauli q) hq) ↔ SameGlobalCoset p q := by
  rw [← compressed_pauliRay_eq_iff hn hn₀ a b p q]
  apply exists_congr
  intro c
  rw [← jointRestriction_smul a b c hq,
    jointRestriction_eq_iff_compressed_eq hn a b hp (hq.smul c)]
  change (c ≠ 0 ∧ jointCompressed a b (pauli p) = (c • pauli q) * jointProjector a b) ↔ _
  rw [smul_mul_assoc]
  rfl

/-- A local physical operator on a proper support representing one
sector Pauli ray is proportional to a single physical Pauli term. -/
theorem pauli_of_localSpace_of_compressed_pauliRay {n : ℕ} (hn : Even n)
    {S : Set (Fin n)} {i : Fin n} (hi : i ∉ S) (a b : Bit)
    {A : QubitMatrix n} (hA : A ∈ localSpace S)
    (p : Label n) {c : ℂ} (hc : c ≠ 0)
    (h : jointCompressed a b A = c • jointCompressed a b (pauli p)) :
    ∃ q : Label n, q ∈ supportedLabels S ∧ ∃ d : ℂ, d ≠ 0 ∧ A = d • pauli q := by
  let basis := physicalBasis n
  have hs : ((basis.repr A).support : Set (Label n)) ⊆ supportedLabels S :=
    (basis.mem_span_image).mp hA
  have hn₀ : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hA₀ : A ≠ 0 := by
    intro hA'
    have h' := h
    rw [hA'] at h'
    unfold jointCompressed at h'
    rw [zero_mul] at h'
    exact (smul_ne_zero hc (jointCompressed_pauli_ne_zero hn₀ a b p)) h'.symm
  obtain ⟨q,hqmem⟩ : ∃ q, q ∈ (basis.repr A).support := by
    have hrepr : basis.repr A ≠ 0 := fun he => hA₀ (basis.repr.injective (he.trans (map_zero _).symm))
    exact Finset.nonempty_iff_ne_empty.mpr (fun he => hrepr (Finsupp.support_eq_empty.mp he))
  have hq := hs hqmem
  have hq₀ := Finsupp.mem_support_iff.mp hqmem
  have hcoset : SameGlobalCoset q p := by
    by_contra hqp
    have he := trace_localSpace_coefficient hi a b hA hq
    rw [h,mul_smul_comm,Matrix.trace_smul] at he
    unfold jointCompressed at he
    rw [← Matrix.mul_assoc,trace_pauli_pair_projector_eq_zero a b hqp,smul_zero] at he
    exact (mul_ne_zero hq₀ (trace_jointProjector_ne_zero hn₀ a b)) he.symm
  obtain ⟨d,hd,he⟩ := (compressed_pauliRay_eq_iff hn hn₀ a b q p).mpr hcoset
  refine ⟨q,hq,c*d⁻¹,mul_ne_zero hc (inv_ne_zero hd),?_⟩
  apply jointCompressed_injective_on_localSpace hi a b hA
    ((localSpace S).smul_mem _ (pauli_mem_localSpace q hq))
  change jointCompressed a b A = ((c*d⁻¹) • pauli q) * jointProjector a b
  rw [h,smul_mul_assoc,← jointCompressed,he,smul_smul, mul_assoc,inv_mul_cancel₀ hd,mul_one]

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
