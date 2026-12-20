import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary

/-! The complete commuting algebra of the natural SU module over the
binary prime field, computed using its diagonal matrices. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits Matrix
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [DecidableEq K] in
private theorem norm_mul_self (hK : Fintype.card K = 4) {a : K} (ha : a ≠ 0) :
    sigmaFour K a * a = 1 := by
  rw [sigmaFour, unitaryInvolution_apply, pow_one, ← pow_succ]
  simpa only [hK] using FiniteField.pow_card_sub_one_eq_one a ha

private def twoDiagonal {n : ℕ} (i j : Fin n) (a : K) (l : Fin n) : K :=
  if l = i then a else if l = j then a⁻¹ else 1

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem twoDiagonal_ne_zero {n : ℕ} (i j : Fin n) {a : K} (ha : a ≠ 0) (l : Fin n) :
    twoDiagonal i j a l ≠ 0 := by
  unfold twoDiagonal
  split_ifs <;> simp [ha]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem twoDiagonal_prod {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    (∏ l, twoDiagonal i j a l) = 1 := by
  have hprod (l : Fin n) : twoDiagonal i j a l =
      (if l = i then a else 1) * (if l = j then a⁻¹ else 1) := by
    unfold twoDiagonal
    by_cases hi : l = i
    · subst l
      simp [hij]
    · simp [hi]
  simp_rw [hprod,Finset.prod_mul_distrib]
  simp [ha]

private def twoDiagonalSU (hK : Fintype.card K = 4) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a : K} (ha : a ≠ 0) : naturalSU K n := by
  let d := twoDiagonal i j a
  let M := Matrix.diagonal d
  have hM : M.det = 1 := (Matrix.det_diagonal (d := d)).trans (twoDiagonal_prod hij ha)
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M (hM.trans_ne one_ne_zero)
  refine ⟨g,(mem_SUid_iff (σ := sigmaFour K)).mpr ⟨hM,?_⟩⟩
  intro x y
  change herm (sigmaFour K) (M *ᵥ x) (M *ᵥ y) = herm (sigmaFour K) x y
  simp only [M,Matrix.mulVec_diagonal,herm_def,map_mul]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = (sigmaFour K (d l) * d l) * (sigmaFour K (x l) * y l) := by ring
    _ = _ := by rw [norm_mul_self hK (twoDiagonal_ne_zero i j ha l),one_mul]

omit [DecidableEq K] in
private theorem twoDiagonalSU_smul (hK : Fintype.card K = 4) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {a : K} (ha : a ≠ 0) (x : Fin n → K) (l : Fin n) :
    (twoDiagonalSU hK hij ha • x) l = twoDiagonal i j a l * x l := by
  change ((Matrix.diagonal (twoDiagonal i j a)) *ᵥ x) l = _
  rw [Matrix.mulVec_diagonal]

private theorem thirdElement {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ Fintype.card α) (i j : α) : ∃ l : α, l ≠ i ∧ l ≠ j := by
  have h : ({i,j} : Finset α).card < (Finset.univ : Finset α).card := by
    have hl : ({i,j} : Finset α).card ≤ 2 := by
      simpa using (Finset.card_insert_le (a := i) (s := ({j} : Finset α)))
    rw [Finset.card_univ]
    omega
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ⟨l,hl⟩

/-- A binary-linear endomorphism commuting with the real natural SU
action is scalar multiplication by one element of the four-element field. -/
theorem naturalSU_commuting_addMonoidHom_eq_scalar (hK : Fintype.card K = 4) {n : ℕ}
    (hn : 4 ≤ n) (f : (Fin n → K) →+ (Fin n → K))
    (hf : ∀ (g : naturalSU K n) (x : Fin n → K), f (g • x) = g • f x) :
    ∃ c : K, ∀ x, f x = c • x := by
  classical
  obtain ⟨a,ha0,ha⟩ := thirdElement (by omega : 3 ≤ Fintype.card K) (0 : K) 1
  have hncard : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let e (i : Fin n) (b : K) : Fin n → K := Pi.single i b
  let C (i : Fin n) : K := f (e i 1) i
  have hline (i : Fin n) (b : K) (j : Fin n) (hij : i ≠ j) : f (e i b) j = 0 := by
    obtain ⟨l,hli,hlj⟩ := thirdElement hncard i j
    let g := twoDiagonalSU hK hlj.symm ha0
    have hfix : g • e i b = e i b := by
      ext k
      rw [twoDiagonalSU_smul]
      by_cases hk : k = i
      · subst k
        simp [e,twoDiagonal,hij,hli.symm]
      · simp [e,Pi.single_eq_of_ne hk]
    have hc := congrFun (hf g (e i b)) j
    rw [hfix,twoDiagonalSU_smul] at hc
    simp only [twoDiagonal,ite_true] at hc
    apply (mul_eq_zero.mp (show (a-1) * f (e i b) j = 0 by linear_combination -hc)).resolve_left
    exact sub_ne_zero.mpr ha
  have hone (i : Fin n) : f (e i (1:K)) = C i • e i 1 := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [C,e]
    · rw [hline i 1 j (Ne.symm hj)]
      simp [e,Pi.single_eq_of_ne hj]
  have hsingle (i : Fin n) (b : K) : f (e i b) = C i • e i b := by
    by_cases hb : b = 0
    · subst b
      simp [e]
    obtain ⟨j,hji,_⟩ := thirdElement hncard i i
    let g := twoDiagonalSU hK hji.symm hb
    have hg : g • e i (1:K) = e i b := by
      ext l
      rw [twoDiagonalSU_smul]
      by_cases hl : l = i
      · subst l
        simp [e,twoDiagonal]
      · simp [e,Pi.single_eq_of_ne hl]
    rw [← hg, hf, hone, smul_comm]
  have hcoord (i j : Fin n) : C i = C j := by
    have h1 (l : Fin n) : binaryHermitianNorm (e l (1:K)) = 1 := by
      unfold binaryHermitianNorm e
      simp_rw [Pi.single_apply]
      simp
    have hn0 (l : Fin n) : e l (1:K) ≠ 0 := fun h => by simpa [e] using congrFun h l
    obtain ⟨g,hg⟩ := naturalSU_transitive_hermitian_level hK hn (hn0 i) (hn0 j)
      ((h1 i).trans (h1 j).symm)
    have h := hf g (e i 1)
    rw [hg, hone, hone, smul_comm g, hg] at h
    simpa [e] using (congrFun h j).symm
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨C i,fun x => ?_⟩
  rw [← Finset.univ_sum_single x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f (e j (x j)) = _
  rw [hsingle,hcoord j i]

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
