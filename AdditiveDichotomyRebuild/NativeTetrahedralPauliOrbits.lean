import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
import AdditiveDichotomyRebuild.OddYLieGeneration

/-! The collective tetrahedral action is monomial in the physical Pauli
basis. On three wires its fixed operators have six explicit Pauli orbits. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics PauliSamplingCoordinates OddYLieGeneration
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 2000000

/-- The axial symmetry fixes the identity and rotates the three Pauli axes. -/
def axisCycle : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)

def labelCycle (n : ℕ) : Equiv.Perm (Label n) where
  toFun p i := axisCycle (p i)
  invFun p i := axisCycle.symm (p i)
  left_inv p := by funext i; exact axisCycle.symm_apply_apply (p i)
  right_inv p := by funext i; exact axisCycle.apply_symm_apply (p i)

def rotation : UnaryMatrix :=
  (1 / 2 : ℂ) • (1 - Complex.I • (pauliX + pauliY + pauliZ))

theorem rotation_mul_adjoint : rotation * rotation.conjTranspose = 1 := by
  ext y x
  fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    norm_num [rotation, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply, Complex.star_def]

theorem rotation_mul_pauli (j : Fin 4) :
    rotation * unaryPauli j = unaryPauli (axisCycle j) * rotation := by
  fin_cases j <;> ext y x <;> fin_cases y <;> fin_cases x <;> apply Complex.ext <;>
    norm_num [rotation, axisCycle, Equiv.swap_apply_def, unaryPauli, pauliX, pauliY,
      pauliZ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

def collectiveRotation (n : ℕ) : QubitMatrix n := tensor (fun _ => rotation)

theorem collectiveRotation_mul_adjoint (n : ℕ) :
    collectiveRotation n * (collectiveRotation n).conjTranspose = 1 := by
  simp [collectiveRotation, tensor_conjTranspose, ← tensor_mul, rotation_mul_adjoint]

theorem rotation_mul_tensor_pauli {n : ℕ} (p : Label n) :
    collectiveRotation n * pauli p = pauli (labelCycle n p) * collectiveRotation n := by
  simp [pauli, collectiveRotation, ← tensor_mul, labelCycle, rotation_mul_pauli]

theorem rotation_pauli_conjugation {n : ℕ} (p : Label n) :
    collectiveRotation n * pauli p * (collectiveRotation n).conjTranspose =
      pauli (labelCycle n p) := by
  rw [rotation_mul_tensor_pauli, mul_assoc, collectiveRotation_mul_adjoint, mul_one]

/-- Signs of a half-turn acting on the four unary Pauli labels. -/
def axialSign (a j : Fin 4) : ℤ := if a = 0 ∨ j = 0 ∨ a = j then 1 else -1

def labelSign {n : ℕ} (a : Fin 4) (p : Label n) : ℤ := ∏ i, axialSign a (p i)

theorem unary_halfTurn (a j : Fin 4) :
    unaryPauli a * unaryPauli j * unaryPauli a = (axialSign a j : ℂ) • unaryPauli j := by
  fin_cases a <;> fin_cases j <;>
    simp [unary_product, mulPhase, mulLabel, axialSign, smul_smul] <;> rfl

theorem halfTurn_pauli_conjugation {n : ℕ} (a : Fin 4) (p : Label n) :
    pauli (fun _ : Fin n => a) * pauli p * pauli (fun _ : Fin n => a) =
      (labelSign a p : ℂ) • pauli p := by
  simp only [pauli, ← tensor_mul, unary_halfTurn]
  ext y x
  simp [labelSign, tensor, Finset.prod_mul_distrib]

/-- The generating conjugations for the projective binary tetrahedral
action in the fixed physical Pauli frame. -/
def Fixed {n : ℕ} (A : QubitMatrix n) : Prop :=
  Commute (pauli (fun _ : Fin n => 1)) A ∧
  Commute (pauli (fun _ : Fin n => 3)) A ∧
  Commute (collectiveRotation n) A

def axisAdmissible (p : Label 3) : Prop := labelSign 1 p = 1 ∧ labelSign 3 p = 1

instance (p : Label 3) : Decidable (axisAdmissible p) := inferInstanceAs
  (Decidable (labelSign 1 p = 1 ∧ labelSign 3 p = 1))

/-- Identity, a pair opposite each wire, and the two orientations of the
all-distinct cubic label. -/
def representative : Fin 6 → Label 3 :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, 2, 3], ![1, 3, 2]]

def labelOrbit (p : Label 3) : Finset (Label 3) :=
  {p, labelCycle 3 p, labelCycle 3 (labelCycle 3 p)}

theorem admissible_iff_unique_orbit (p : Label 3) :
    axisAdmissible p ↔ ∃! i : Fin 6, p ∈ labelOrbit (representative i) := by
  have hex : ∀ q : Label 3,
      axisAdmissible q ↔ ∃ i : Fin 6, q ∈ labelOrbit (representative i) := by decide
  have hu : ∀ (i j : Fin 6) (q : Label 3), q ∈ labelOrbit (representative i) →
      q ∈ labelOrbit (representative j) → j = i := by decide +kernel
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := (hex p).mp hp
    exact ⟨i, hi, fun j hj => hu i j p hi hj⟩
  · rintro ⟨i, hi, _⟩
    exact (hex p).mpr ⟨i, hi⟩

theorem orbit_mem_admissible (i : Fin 6) (p : Label 3)
    (hp : p ∈ labelOrbit (representative i)) : axisAdmissible p := by
  have h : ∀ (j : Fin 6) (q : Label 3),
      q ∈ labelOrbit (representative j) → axisAdmissible q := by decide
  exact h i p hp

def orbitMatrix (i : Fin 6) : QubitMatrix 3 :=
  ∑ p ∈ labelOrbit (representative i), pauli p

theorem fixed_orbitMatrix (i : Fin 6) : Fixed (orbitMatrix i) := by
  have hAxis (a : Fin 4) (ha : a = 1 ∨ a = 3) :
      Commute (pauli (fun _ : Fin 3 => a)) (orbitMatrix i) := by
    let P := pauli (fun _ : Fin 3 => a)
    have h : P * orbitMatrix i * P = orbitMatrix i := by
      unfold orbitMatrix
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have had := orbit_mem_admissible i p hp
      have hsign : labelSign a p = 1 := by
        rcases ha with rfl | rfl
        · exact had.1
        · exact had.2
      rw [halfTurn_pauli_conjugation, hsign, Int.cast_one, one_smul]
    change P * orbitMatrix i = orbitMatrix i * P
    calc
      _ = (P * orbitMatrix i * P) * P := by
        rw [mul_assoc (P * orbitMatrix i), pauli_square, mul_one]
      _ = _ := by rw [h]
  refine ⟨hAxis 1 (Or.inl rfl), hAxis 3 (Or.inr rfl), ?_⟩
  have hMap : ∀ j : Fin 6, (labelOrbit (representative j)).map (labelCycle 3).toEmbedding =
      labelOrbit (representative j) := by decide
  change collectiveRotation 3 * orbitMatrix i = orbitMatrix i * collectiveRotation 3
  unfold orbitMatrix
  rw [Matrix.mul_sum]
  simp_rw [rotation_mul_tensor_pauli]
  rw [← Matrix.sum_mul]
  congr 1
  calc
    _ = ∑ p ∈ (labelOrbit (representative i)).map (labelCycle 3).toEmbedding, pauli p := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [hMap]

private theorem coordinates_sum {n : ℕ} (A : QubitMatrix n) :
    (∑ p, (physicalBasis n).repr A p • pauli p) = A := by
  simpa only [physicalBasis_apply] using (physicalBasis n).sum_repr A

private theorem coordinate_pauli {n : ℕ} (p q : Label n) :
    (physicalBasis n).repr (pauli q) p = if p = q then 1 else 0 := by
  classical
  rw [← physicalBasis_apply q, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : q = p
  · subst q
    rfl
  · simp [h, Ne.symm h]

theorem coordinate_sum_pauli {n : ℕ} (s : Finset (Label n))
    (f : Label n → ℂ) (p : Label n) :
    (physicalBasis n).repr (∑ q ∈ s, f q • pauli q) p =
      if p ∈ s then f p else 0 := by
  classical
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    coordinate_pauli, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private theorem coordinate_orbitMatrix (i : Fin 6) (p : Label 3) :
    (physicalBasis 3).repr (orbitMatrix i) p =
      if p ∈ labelOrbit (representative i) then 1 else 0 := by
  simpa only [one_smul, orbitMatrix] using
    coordinate_sum_pauli (labelOrbit (representative i)) (fun _ => 1) p

private theorem axial_coordinate {n : ℕ} {A : QubitMatrix n}
    {a : Fin 4} (hA : Commute (pauli (fun _ : Fin n => a)) A) (p : Label n) :
    (labelSign a p : ℂ) * (physicalBasis n).repr A p = (physicalBasis n).repr A p := by
  let P := pauli (fun _ : Fin n => a)
  let f (q : Label n) := (physicalBasis n).repr A q
  have he : P * A * P = A := by rw [hA.eq, mul_assoc, pauli_square, mul_one]
  have hs : (∑ q, ((labelSign a q : ℂ) * f q) • pauli q) = A := by
    calc
      _ = P * (∑ q, f q • pauli q) * P := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_smul_comm, smul_mul_assoc, halfTurn_pauli_conjugation, smul_smul, mul_comm]
      _ = A := by rw [coordinates_sum, he]
  have hc := congrArg (fun M => (physicalBasis n).repr M p) hs
  simpa only [coordinate_sum_pauli, Finset.mem_univ, ite_true, f] using hc

theorem rotation_coordinate {n : ℕ} {A : QubitMatrix n}
    (hA : Commute (collectiveRotation n) A) (p : Label n) :
    (physicalBasis n).repr A p = (physicalBasis n).repr A (labelCycle n p) := by
  let R := collectiveRotation n
  let f (q : Label n) := (physicalBasis n).repr A q
  have he : R * A * R.conjTranspose = A := by
    rw [hA.eq, mul_assoc, collectiveRotation_mul_adjoint, mul_one]
  have hs : (∑ q, f q • pauli (labelCycle n q)) = A := by
    calc
      _ = R * (∑ q, f q • pauli q) * R.conjTranspose := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_smul_comm, smul_mul_assoc, rotation_pauli_conjugation]
      _ = A := by rw [coordinates_sum, he]
  have hr : (∑ q, f q • pauli (labelCycle n q)) =
      ∑ q, f ((labelCycle n).symm q) • pauli q := by
    exact Fintype.sum_equiv (labelCycle n) _ _ (fun q => by simp)
  rw [hr] at hs
  have hc := congrArg (fun M => (physicalBasis n).repr M (labelCycle n p)) hs
  simpa only [coordinate_sum_pauli, Finset.mem_univ, ite_true, Equiv.symm_apply_apply, f] using hc

theorem coordinate_zero_of_bad_sign {n : ℕ} {A : QubitMatrix n}
    (hA : Fixed A) (p : Label n) (hp : ¬ (labelSign 1 p = 1 ∧ labelSign 3 p = 1)) :
    (physicalBasis n).repr A p = 0 := by
  have hz (a : Fin 4) (ha : Commute (pauli (fun _ : Fin n => a)) A)
      (hs : labelSign a p ≠ 1) : (physicalBasis n).repr A p = 0 := by
    have h := axial_coordinate ha p
    have hn : (labelSign a p : ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hs
    apply (mul_eq_zero.mp ?_).resolve_left hn
    simp only [sub_mul, one_mul, h, sub_self]
  by_cases h1 : labelSign 1 p = 1
  · exact hz 3 hA.2.1 (fun h3 => hp ⟨h1, h3⟩)
  · exact hz 1 hA.1 h1

private theorem coordinate_eq_of_mem_orbit {A : QubitMatrix 3}
    (hA : Fixed A) {i : Fin 6} {p : Label 3}
    (hp : p ∈ labelOrbit (representative i)) :
    (physicalBasis 3).repr A (representative i) = (physicalBasis 3).repr A p := by
  simp only [labelOrbit, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · exact rotation_coordinate hA.2.2 _
  · exact (rotation_coordinate hA.2.2 _).trans (rotation_coordinate hA.2.2 _)

/-- The fixed space on three wires is contained in the span of the six
explicit orbit matrices, with the actual Pauli coordinates as coefficients. -/
theorem fixed_three_expansion (A : QubitMatrix 3) (hA : Fixed A) :
    A = ∑ i, (physicalBasis 3).repr A (representative i) • orbitMatrix i := by
  classical
  apply (physicalBasis 3).repr.injective
  ext p
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    coordinate_orbitMatrix, smul_eq_mul]
  by_cases hp : axisAdmissible p
  · obtain ⟨i, hi, hu⟩ := (admissible_iff_unique_orbit p).mp hp
    rw [Finset.sum_eq_single i]
    · simpa only [hi, ite_true, mul_one] using (coordinate_eq_of_mem_orbit hA hi).symm
    · intro j _ hj
      have hj' : p ∉ labelOrbit (representative j) := fun h => hj (hu j h)
      simp [hj']
    · simp
  · rw [coordinate_zero_of_bad_sign hA p hp]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : p ∉ labelOrbit (representative i) := fun h => hp (orbit_mem_admissible i p h)
    simp only [ite_eq_right hi, mul_zero]

end
end AdditiveDichotomyRebuild.NativeTetrahedral
