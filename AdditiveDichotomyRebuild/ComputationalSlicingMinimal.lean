import AdditiveDichotomyRebuild.ComputationalSlicingUnary

namespace AdditiveDichotomyRebuild.ComputationalSlicing
open GateSemantics
noncomputable section

/-- The exact physical sites on which two complete endpoints differ. -/
def differenceSites {n : ℕ} (x y : Bits n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ y i)

@[simp] theorem differenceSites_card {n : ℕ} (x y : Bits n) :
    (differenceSites x y).card = hammingDist x y := rfl

@[simp] theorem mem_differenceSites {n : ℕ} (x y : Bits n) (i : Fin n) :
    i ∈ differenceSites x y ↔ x i ≠ y i := by simp [differenceSites]

theorem sliceState_reconstruct {n : ℕ} (s : Finset (Fin n)) (z x : Bits n)
    (hx : ∀ i, i ∉ s → x i = z i) :
    sliceState s z (fun i => x (slicePlacement s i)) = x := by
  funext i
  by_cases hi : i ∈ s
  · have he : slicePlacement s (s.equivFin ⟨i, hi⟩) = i := by
      change ((s.equivFin).symm (s.equivFin ⟨i, hi⟩)).val = i
      simp
    simp [sliceState, hi, he]
  · simp [sliceState, hi, hx i hi]

/-- Agreement at one retained coordinate makes the original Hamming
separation strictly smaller than the number of retained sites. -/
theorem sliceState_hamming_lt_of_agree {n : ℕ} (s : Finset (Fin n)) (z : Bits n)
    (x y : Bits s.card) (i : Fin s.card) (hxy : x i = y i) :
    hammingDist (sliceState s z x) (sliceState s z y) < s.card := by
  classical
  have hsub : differenceSites (sliceState s z x) (sliceState s z y) ⊆
      s.erase (slicePlacement s i) := by
    intro j hj
    have hne := (mem_differenceSites _ _ _).mp hj
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro he
      subst j
      exact hne (by simpa only [sliceState_at_placement] using hxy)
    · by_contra hs
      exact hne (by simp [sliceState, hs])
  have hmem : slicePlacement s i ∈ s := ((s.equivFin).symm i).property
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hmem)

/-- Minimal nonzero Hamming distance is chosen from the actual entries.
It is not an extra premise of the slicing theorem. -/
theorem exists_minimal_nonzero_entry {n : ℕ} {A : QubitMatrix n} (hA : A ≠ 0) :
    ∃ x y : Bits n, A x y ≠ 0 ∧
      ∀ u v : Bits n, A u v ≠ 0 → hammingDist x y ≤ hammingDist u v := by
  classical
  have hn : ∃ x y : Bits n, A x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (by ext x y; exact h x y)
  have hd : ∃ d : ℕ, ∃ x y : Bits n, A x y ≠ 0 ∧ hammingDist x y = d := by
    obtain ⟨x, y, hxy⟩ := hn
    exact ⟨hammingDist x y, x, y, hxy, rfl⟩
  obtain ⟨x, y, hxy, he⟩ := Nat.find_spec hd
  refine ⟨x, y, hxy, ?_⟩
  intro u v huv
  rw [he]
  exact Nat.find_min' hd ⟨u, v, huv, rfl⟩

/-- A zero-diagonal matrix with zero cube-edge entries has a nonzero
transverse computational slice on at least two actual retained wires. -/
theorem zero_diagonal_distance_one_transverse_slice {n : ℕ} {A : QubitMatrix n}
    (hA : A ≠ 0) (hH : A.conjTranspose = A)
    (hD : ∀ x, A x x = 0)
    (hE : ∀ x y, hammingDist x y = 1 → A x y = 0) :
    ∃ s : Finset (Fin n), ∃ z : Bits n,
      2 ≤ s.card ∧ computationalSlice A s z ≠ 0 ∧
      (computationalSlice A s z).conjTranspose = computationalSlice A s z ∧
      IsTransverse (computationalSlice A s z) := by
  obtain ⟨x, y, hxy, hmin⟩ := exists_minimal_nonzero_entry hA
  let s := differenceSites x y
  have hzero : hammingDist x y ≠ 0 := by
    intro h
    have he := hammingDist_eq_zero.mp h
    exact hxy (he ▸ hD x)
  have hone : hammingDist x y ≠ 1 := fun h => hxy (hE x y h)
  have hcard : 2 ≤ s.card := by
    change 2 ≤ hammingDist x y
    omega
  have hx : sliceState s x (fun i => x (slicePlacement s i)) = x :=
    sliceState_reconstruct s x x (fun _ _ => rfl)
  have hy : sliceState s x (fun i => y (slicePlacement s i)) = y := by
    apply sliceState_reconstruct
    intro i hi
    exact ((not_not.mp (by simpa only [s, mem_differenceSites] using hi)) : x i = y i).symm
  refine ⟨s, x, hcard, ?_, computationalSlice_hermitian hH s x, ?_⟩
  · intro hz
    have he := congrArg (fun M : QubitMatrix s.card =>
      M (fun i => x (slicePlacement s i)) (fun i => y (slicePlacement s i))) hz
    exact hxy (by simpa only [computationalSlice, Matrix.submatrix_apply, hx, hy,
      Matrix.zero_apply] using he)
  · intro u v huv
    obtain ⟨i, hi⟩ := huv
    by_contra hn
    have hm := hmin (sliceState s x u) (sliceState s x v) hn
    have hl := sliceState_hamming_lt_of_agree s x u v i hi
    change hammingDist (sliceState s x u) (sliceState s x v) < hammingDist x y at hl
    exact (not_lt_of_ge hm) hl

end
end AdditiveDichotomyRebuild.ComputationalSlicing
