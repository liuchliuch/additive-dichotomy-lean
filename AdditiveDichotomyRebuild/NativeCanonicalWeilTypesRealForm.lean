import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesReality

/-! The real form of the eigenvalue-one space from actual spin-fixed vectors. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open GateSemantics NativeCanonicalWeilCenter Module

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The real form is the space of actual collective eigenvectors fixed by spin. -/
def spinRealForm (D : UnaryMatrix) : Submodule ℝ (Bits n → ℂ) where
  carrier := {x | x ∈ (collectiveOperator D n).eigenspace 1 ∧ spinAction n x = x}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨hxe, hx⟩ ⟨hye, hy⟩
    exact ⟨Submodule.add_mem _ hxe hye, by rw [map_add, hx, hy]⟩
  smul_mem' := by
    rintro r x ⟨hxe, hx⟩
    change (↑r : ℂ) • x ∈ (collectiveOperator D n).eigenspace 1 ∧
      spinAction n ((↑r : ℂ) • x) = (↑r : ℂ) • x
    refine ⟨Submodule.smul_mem _ _ hxe, ?_⟩
    rw [map_smulₛₗ, hx]
    simp

theorem spinRealForm_mem_iff (D : UnaryMatrix) (x : Bits n → ℂ) :
    x ∈ spinRealForm D ↔ x ∈ (collectiveOperator D n).eigenspace 1 ∧ spinAction n x = x :=
  Iff.rfl

/-- The fixed vectors are stable under every complex linear action that
commutes with the collective Clifford and intertwines the actual spin. -/
theorem spinRealForm_invariant (D : UnaryMatrix) (A : Module.End ℂ (Bits n → ℂ))
    (hA : Commute (collectiveOperator D n) A)
    (hspin : ∀ x, spinAction n (A x) = A (spinAction n x))
    {x : Bits n → ℂ} (hx : x ∈ spinRealForm D) : A x ∈ spinRealForm D := by
  obtain ⟨hxe, hxj⟩ := (spinRealForm_mem_iff D x).mp hx
  refine (spinRealForm_mem_iff D (A x)).mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · have h := congrArg (fun B : Module.End ℂ (Bits n → ℂ) => B x) hA.eq
    change collectiveOperator D n (A x) = A (collectiveOperator D n x) at h
    rw [h, Module.End.mem_eigenspace_iff.mp hxe, map_smul]
  · rw [hspin, hxj]

/-- Every vector of the eigenvalue-one constituent is obtained by
complexifying its spin-fixed real vectors. -/
theorem spinRealForm_decomposition (D : UnaryMatrix) (hn : Even n)
    (hu : GateSemantics.IsUnitary D) (hd : D.det = 1) {x : Bits n → ℂ}
    (hx : x ∈ (collectiveOperator D n).eigenspace 1) :
    ∃ u ∈ spinRealForm (n := n) D, ∃ v ∈ spinRealForm D, x = u + Complex.I • v := by
  let J := spinAction n
  have hJx : J (J x) = x := spinAction_involutive hn x
  have hJe : J x ∈ (collectiveOperator D n).eigenspace 1 := by
    simpa using spinAction_collective_mem_eigenspace D hu hd hx
  let a : ℂ := 1/2
  let b : ℂ := -Complex.I/2
  let u := a • (x + J x)
  let v := b • (x - J x)
  have htwo : (starRingEnd ℂ) 2 = 2 := by exact map_ofNat (starRingEnd ℂ) 2
  have ha : (starRingEnd ℂ) a = a := by simp [a, htwo]
  have hb : (starRingEnd ℂ) b = -b := by simp [b, htwo, Complex.conj_I, neg_div]
  have hJu : J u = u := by
    simp only [u, map_smulₛₗ, map_add, hJx, ha]
    rw [add_comm]
  have hJv : J v = v := by
    simp only [v, map_smulₛₗ, map_sub, hJx, hb, neg_smul]
    rw [← smul_neg, neg_sub]
  refine ⟨u, ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hx hJe), hJu⟩,
    v, ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hJe), hJv⟩, ?_⟩
  have hmul : Complex.I * b = a := by
    dsimp [a,b]
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  change x = a • (x + J x) + Complex.I • (b • (x - J x))
  rw [smul_smul, hmul]
  dsimp [a]
  module

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
