import AdditiveDichotomyRebuild.UnaryAxisDiagonalNormalizer
import AdditiveDichotomyRebuild.GenericPlacementFrame

/-! The matrix-family core of `lem:ic-abelian-overlap`. -/
namespace AdditiveDichotomyRebuild.AbelianPlacementFamily

open GateSemantics CommonUnaryFrame GlobalCommonDiagonal
open PortLocalAxisGeometry OneSiteCoefficientExtraction
open TensorMonomialReflection (reindex)
open TensorFrameReflection
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Constancy under every single-coordinate change implies constancy. -/
theorem constant_of_updates {n : ℕ} (f : Bits n → ℂ)
    (h : ∀ x i b, f x = f (Function.update x i b)) (x y : Bits n) : f x = f y := by
  classical
  have aux : ∀ s : Finset (Fin n), ∀ x y : Bits n,
      (∀ i, i ∉ s → x i = y i) → f x = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x y he
      have hxy : x = y := funext (fun i => he i (by simp))
      rw [hxy]
    | @insert i s hi ih =>
      intro x y he
      rw [h x i (y i)]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j; simp
      · rw [Function.update_of_ne hji]
        exact he j (by simp [hj, hji])
  exact aux Finset.univ x y (by simp)

/-- A nonconstant diagonal has a genuine active port and a nonzero tail slice. -/
theorem exists_active_slice {n : ℕ} (D : QubitMatrix n)
    (hD : IsDiagonal D) (hscalar : ¬ ∃ c : ℂ, D = c • (1 : QubitMatrix n)) :
    ∃ (j : Fin n) (t : PortBits j),
      D (joinPort j 0 t) (joinPort j 0 t) ≠
        D (joinPort j 1 t) (joinPort j 1 t) := by
  classical
  by_contra hnone
  push Not at hnone
  let f : Bits n → ℂ := fun x => D x x
  have hu : ∀ x i b, f x = f (Function.update x i b) := by
    intro x i b
    let t : PortBits i := fun k => x k.val
    have hx : joinPort i (x i) t = x := by
      funext k
      by_cases hk : k = i <;> simp [joinPort, t, hk]
    have hy : joinPort i b t = Function.update x i b := by
      funext k
      by_cases hk : k = i <;> simp [joinPort, t, hk]
    change D x x = D (Function.update x i b) (Function.update x i b)
    have hall : ∀ a b : Bit, D (joinPort i a t) (joinPort i a t) =
        D (joinPort i b t) (joinPort i b t) := by
      intro a b
      fin_cases a <;> fin_cases b
      · rfl
      · exact hnone i t
      · exact (hnone i t).symm
      · rfl
    simpa only [hx, hy] using hall (x i) b
  apply hscalar
  refine ⟨f (fun _ => 0), ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst y
    simpa [f, Matrix.one_apply] using constant_of_updates f hu x (fun _ => 0)
  · simp [hD x y hxy, hxy]

/-- Fixing the remote tail gives the literal local diagonal slice. -/
theorem conjugated_slice {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U : Matrix (Bit × α) (Bit × α) ℂ) (d : Bit × β → ℂ)
    (x y : Bit × α) (t : β) :
    (placeLeft (n := β) U * placeRight (m := α) (Matrix.diagonal d) *
      (placeLeft (n := β) U).conjTranspose)
      (x.1, (x.2, t)) (y.1, (y.2, t)) =
    (U * Matrix.diagonal (fun z : Bit × α => d (z.1, t)) * U.conjTranspose) x y := by
  classical
  have hd : placeRight (m := α) (Matrix.diagonal d) =
      Matrix.diagonal (fun z : Bit × (α × β) => d (z.1, z.2.2)) := by
    ext p q
    by_cases hpq : p = q
    · subst q; simp [placeRight, Matrix.diagonal]
    · have hne : p.2.1 ≠ q.2.1 ∨ (p.1, p.2.2) ≠ (q.1, q.2.2) := by
        by_contra hn
        push Not at hn
        apply hpq
        exact Prod.ext (congrArg (fun z : Bit × β => z.1) hn.2)
          (Prod.ext hn.1 (congrArg (fun z : Bit × β => z.2) hn.2))
      rcases hne with hne | hne <;> simp [placeRight, Matrix.diagonal, hpq, hne]
  rw [hd]
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, placeLeft]
  simp


theorem diagonal_eq {κ : Type*} [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : IsDiagonal D) : D = Matrix.diagonal (fun x => D x x) := by
  ext x y
  by_cases hxy : x = y
  · subst y; simp
  · simp [hD x y hxy, Matrix.diagonal, hxy]

theorem reindex_diagonal {κ ν : Type*} (e : ν ≃ κ) (D : Matrix κ κ ℂ)
    (hD : IsDiagonal D) : IsDiagonal (reindex e e D) := by
  intro x y hxy
  exact hD (e x) (e y) (fun h => hxy (e.injective h))

/-- A fixed remote bit string compresses the actual overlap conjugate. -/
theorem diagonal_overlap_slice {n m : ℕ} (i : Fin n) (j : Fin m)
    (U : QubitMatrix n) (A : QubitMatrix m) (hA : IsDiagonal A)
    (hC : IsDiagonal (place (overlapLeft (n := n) j) U *
      place (overlapRight i j) A * (place (overlapLeft (n := n) j) U).conjTranspose))
    (t : PortBits j) :
    IsDiagonal (U * Matrix.diagonal (fun x : Bits n =>
      A (joinPort j (x i) t) (joinPort j (x i) t)) * U.conjTranspose) := by
  classical
  let e := (overlapBitsEquiv i j).symm
  have hc := reindex_diagonal e _ hC
  rw [reindex_mul e e e, reindex_mul e e e, reindex_conjTranspose,
    reindex_place_overlapLeft, reindex_place_overlapRight] at hc
  have hPA := reindex_diagonal (portBitsEquiv j).symm A hA
  change IsDiagonal (portMatrix j A) at hPA
  rw [diagonal_eq _ hPA] at hc
  intro x y hxy
  let xx := (portBitsEquiv i x).1
  let xt := (portBitsEquiv i x).2
  let yy := (portBitsEquiv i y).1
  let yt := (portBitsEquiv i y).2
  have hne : (xx, (xt, t)) ≠ (yy, (yt, t)) := by
    intro he
    apply hxy
    apply (portBitsEquiv i).injective
    exact Prod.ext (congrArg (fun z : Bit × (PortBits i × PortBits j) => z.1) he)
      (congrArg (fun z : Bit × (PortBits i × PortBits j) => z.2.1) he)
  have hh := hc (xx, (xt, t)) (yy, (yt, t)) hne
  rw [conjugated_slice] at hh
  have hD : portMatrix i (Matrix.diagonal (fun z : Bits n =>
      A (joinPort j (z i) t) (joinPort j (z i) t))) =
      Matrix.diagonal (fun z : Bit × PortBits i => portMatrix j A (z.1, t) (z.1, t)) := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [portMatrix_apply, Matrix.diagonal]
    · have hjoin : joinPort i a.1 a.2 ≠ joinPort i b.1 b.2 :=
        fun h => hab ((portBitsEquiv i).symm.injective h)
      simp [portMatrix_apply, Matrix.diagonal, hab, hjoin]
  have hstar : portMatrix i U.conjTranspose = (portMatrix i U).conjTranspose := rfl
  rw [← hD, ← hstar, ← portMatrix_mul, ← portMatrix_mul] at hh
  simpa only [portMatrix, reindex, Equiv.symm_apply_apply] using hh

/-- A two-valued diagonal with distinct values detects the local Z generator. -/
theorem diagonal_z_of_distinct_slice {n : ℕ} (i : Fin n) (U : QubitMatrix n)
    (hU : IsUnitary U) (a b : ℂ) (hab : a ≠ b)
    (hD : IsDiagonal (U * Matrix.diagonal (fun x : Bits n => if x i = 0 then a else b) *
      U.conjTranspose)) : IsDiagonal (U * zPauli i * U.conjTranspose) := by
  classical
  let c := (a + b) / 2
  let d := (a - b) / 2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) (by norm_num)
  have heq : Matrix.diagonal (fun x : Bits n => if x i = 0 then a else b) =
      c • (1 : QubitMatrix n) + d • zPauli i := by
    ext x y
    by_cases hxy : x = y
    · subst y
      have hbits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
      have hxi := hbits (x i)
      rcases hxi with hxi | hxi <;> simp [Matrix.diagonal, zPauli, hxi, c, d] <;> ring
    · simp [Matrix.diagonal, zPauli, hxy]
  have hconj : U * Matrix.diagonal (fun x : Bits n => if x i = 0 then a else b) *
      U.conjTranspose = c • (1 : QubitMatrix n) + d • (U * zPauli i * U.conjTranspose) := by
    rw [heq]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU.2]
  intro x y hxy
  have hz := hD x y hxy
  rw [hconj] at hz
  have hprod : d * (U * zPauli i * U.conjTranspose) x y = 0 := by
    simpa [Matrix.one_apply, hxy] using hz
  exact (mul_eq_zero.mp hprod).resolve_left hd


private theorem inFrame_injective (V : UnaryFrame) (n : ℕ) :
    Function.Injective (inFrame V : QubitMatrix n → QubitMatrix n) := by
  intro A B h
  have hV := tensorPower_isUnitary V.unitary n
  have undo (D : QubitMatrix n) :
      tensorPower V.matrix n * inFrame V D * (tensorPower V.matrix n).conjTranspose = D := by
    dsimp [inFrame]
    calc
      _ = (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) * D *
          (tensorPower V.matrix n * (tensorPower V.matrix n).conjTranspose) := by
            simp only [mul_assoc]
      _ = D := by rw [hV.2]; simp
  have hh := congrArg (fun D : QubitMatrix n =>
    tensorPower V.matrix n * D * (tensorPower V.matrix n).conjTranspose) h
  simpa only [undo] using hh

/-- All-width commuting Hermitian matrix families, closed under literal ordered
placements and literal native conjugations, force the entire gate library into
one common monomial frame as soon as any family element is nonscalar.
No common frame, active port, nonzero tail, or conjugate-diagonality witness
is an additional hypothesis. -/
theorem monomial_of_abelian_placement_family (G : GateLibrary)
    (F : (n : ℕ) → Set (QubitMatrix n))
    (hHerm : ∀ n A, A ∈ F n → A.conjTranspose = A)
    (hplace : ∀ n N (p : Placement n N) A, A ∈ F n → place p A ∈ F N)
    (hconj : ∀ n (a : GateApplication G n) A, A ∈ F n →
      a.matrix * A * a.matrix.conjTranspose ∈ F n)
    (hcomm : ∀ n A B, A ∈ F n → B ∈ F n → A * B = B * A)
    (hnonScalar : ∃ (n : ℕ) (A : QubitMatrix n), A ∈ F n ∧
      ¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n)) :
    SatisfiesMonomialCondition G := by
  classical
  let I := (n : ℕ) × {A : QubitMatrix n // A ∈ F n}
  let width : I → ℕ := fun t => t.1
  let family : (t : I) → QubitMatrix (width t) := fun t => t.2.val
  have hH : ∀ t, TailHermitian (family t) := fun t => hHerm t.1 t.2.val t.2.property
  have hO : ∀ t u, PhysicalOverlapCommutes (family t) (family u) := by
    intro t u N p q _
    exact hcomm N _ _ (hplace _ _ p _ t.2.property) (hplace _ _ q _ u.2.property)
  obtain ⟨V, hV⟩ := actual_family_commuting_common_diagonal width family hH hO
  have hall : ∀ n A, A ∈ F n → IsDiagonal (inFrame V A) := by
    intro n A hA
    exact hV ⟨n, ⟨A, hA⟩⟩
  obtain ⟨m, A, hAF, hAS⟩ := hnonScalar
  have hD := hall m A hAF
  have hDS : ¬ ∃ c : ℂ, inFrame V A = c • (1 : QubitMatrix m) := by
    rintro ⟨c, hc⟩
    apply hAS
    refine ⟨c, inFrame_injective V m ?_⟩
    rw [CommonUnaryFrame.inFrame_smul, MonomialCircuitEstimator.inFrame_one]
    exact hc
  obtain ⟨j, t, hactive⟩ := exists_active_slice (inFrame V A) hD hDS
  refine ⟨V, ?_⟩
  intro g
  apply UnaryAxisDiagonalNormalizer.monomial_of_forward_z_diagonal
    (inFrame_isUnitary V (G.unitary g))
  intro i
  let p := overlapLeft (n := G.arity g) j
  let q := overlapRight i j
  let a : GateApplication G (overlapWidth (n := G.arity g) j) := ⟨g, p⟩
  have hbig := hall _ _ (hconj _ a _ (hplace _ _ q A hAF))
  change IsDiagonal (inFrame V (place p (G.matrix g) * place q A *
    (place p (G.matrix g)).conjTranspose)) at hbig
  rw [GlobalCommonDiagonal.inFrame_mul, GlobalCommonDiagonal.inFrame_mul,
    OneAxisNormalizerMonomial.inFrame_conjTranspose,
    MonomialCircuitEstimator.inFrame_place, MonomialCircuitEstimator.inFrame_place] at hbig
  have hslice := diagonal_overlap_slice i j (inFrame V (G.matrix g)) (inFrame V A) hD hbig t
  apply diagonal_z_of_distinct_slice i (inFrame V (G.matrix g))
    (inFrame_isUnitary V (G.unitary g)) _ _ hactive
  convert hslice using 1
  congr 3
  funext x
  have hbits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases hbits (x i) with hx | hx <;> simp [hx]


/-- The actual traceless representative of a nonzero Lie Hamiltonian cannot
be an ambient scalar matrix, including the zero-width boundary case. -/
theorem nonzero_traceless_not_scalar {n : ℕ} (A : QubitMatrix n)
    (htrace : Matrix.trace A = 0) (hne : A ≠ 0) :
    ¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n) := by
  classical
  rintro ⟨c, rfl⟩
  have hcard : (Fintype.card (Bits n) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Bits n)
  have hc : (Fintype.card (Bits n) : ℂ) * c = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_true, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] using htrace
  have hc0 := (mul_eq_zero.mp hc).resolve_left hcard
  exact hne (by simp [hc0])

/-- The traceless/nonzero form matching the Hermitian Lie-family statement.
All compact-closure or Lie-algebra facts are isolated in the explicit matrix
closure hypotheses; no topological classification is claimed here. -/
theorem monomial_of_abelian_traceless_family (G : GateLibrary)
    (F : (n : ℕ) → Set (QubitMatrix n))
    (hHerm : ∀ n A, A ∈ F n → A.conjTranspose = A)
    (htrace : ∀ n A, A ∈ F n → Matrix.trace A = 0)
    (hplace : ∀ n N (p : Placement n N) A, A ∈ F n → place p A ∈ F N)
    (hconj : ∀ n (a : GateApplication G n) A, A ∈ F n →
      a.matrix * A * a.matrix.conjTranspose ∈ F n)
    (hcomm : ∀ n A B, A ∈ F n → B ∈ F n → A * B = B * A)
    (hnonzero : ∃ (n : ℕ) (A : QubitMatrix n), A ∈ F n ∧ A ≠ 0) :
    SatisfiesMonomialCondition G := by
  apply monomial_of_abelian_placement_family G F hHerm hplace hconj hcomm
  obtain ⟨n, A, hA, hne⟩ := hnonzero
  exact ⟨n, A, hA, nonzero_traceless_not_scalar A (htrace n A hA) hne⟩

/-- Outside the common monomial class, a nontrivial placement/conjugation
closed family has actual same-width members with nonzero commutator. -/
theorem exists_noncommuting_pair_of_nonmonomial (G : GateLibrary)
    (F : (n : ℕ) → Set (QubitMatrix n))
    (hHerm : ∀ n A, A ∈ F n → A.conjTranspose = A)
    (hplace : ∀ n N (p : Placement n N) A, A ∈ F n → place p A ∈ F N)
    (hconj : ∀ n (a : GateApplication G n) A, A ∈ F n →
      a.matrix * A * a.matrix.conjTranspose ∈ F n)
    (hnonScalar : ∃ (n : ℕ) (A : QubitMatrix n), A ∈ F n ∧
      ¬ ∃ c : ℂ, A = c • (1 : QubitMatrix n))
    (hG : ¬ SatisfiesMonomialCondition G) :
    ∃ (n : ℕ) (A B : QubitMatrix n), A ∈ F n ∧ B ∈ F n ∧ A * B ≠ B * A := by
  classical
  by_contra hn
  apply hG
  apply monomial_of_abelian_placement_family G F hHerm hplace hconj _ hnonScalar
  intro n A B hA hB
  by_contra hneq
  exact hn ⟨n, A, B, hA, hB, hneq⟩

end
end AdditiveDichotomyRebuild.AbelianPlacementFamily
