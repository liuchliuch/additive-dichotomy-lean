import AdditiveDichotomyRebuild.NativeTetrahedralWidthFour
import AdditiveDichotomyRebuild.NativeTetrahedralBendingPhysical

/-! The basic construction for the actual tetrahedral fixed algebras.
The five-wire kernel certificate makes a sum of singlet defects
invertible in the generated algebra. Each product with a fixed operator
factors through a fixed operator on the previous width. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower NumberConservingTower
open NativeFreshAncillaComposition NativeCleanBlockPlacement
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem physicalPermutation_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    physicalPermutation (σ * τ) = physicalPermutation σ * physicalPermutation τ :=
  congrArg (fun u : AmbientGroup n => (u : QubitMatrix n))
    (map_mul (physicalPermutationHom n) σ τ)

private theorem physicalPermutation_one (n : ℕ) :
    physicalPermutation (1 : Equiv.Perm (Fin n)) = 1 :=
  congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) (map_one (physicalPermutationHom n))

private theorem physicalPermutation_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnitary (physicalPermutation σ) := permutationMatrix_isUnitary _

private theorem generatedOn_eq {n : ℕ} (p q : Placement 3 n) :
    generatedOn p = generatedOn q := by
  have le (a b : Placement 3 n) : generatedOn a ≤ generatedOn b := by
    apply Algebra.adjoin_le
    rintro A (⟨σ,rfl⟩ | hA)
    · exact permutation_mem_generatedOn b σ
    · obtain rfl := Set.mem_singleton_iff.mp hA
      exact placed_cubic_mem_generatedOn b a
  exact le_antisymm (le p q) (le q p)

private theorem applyPermutation_eq_self {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ψ : State n} (hψ : WeightSymmetric ψ) :
    applyMatrix (physicalPermutation σ) ψ = ψ := by
  rw [physicalPermutation, HomogeneousRayReflection.applyMatrix_permutationMatrix]
  funext x
  exact hψ _ _ (weight_wireAction σ⁻¹ x)

private theorem cubic_kernel_of_five_le {n : ℕ} (hn : 5 ≤ n) (p : Placement 3 n)
    (ψ : State n) (hψ : WeightSymmetric ψ)
    (hF : WeightSymmetric (applyMatrix (place p cubic) ψ)) : ψ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let p₀ := (leadingPlacement 3 2).trans (leadingPlacement 5 m)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p₀ p p₀.injective p.injective
  have he : relabelPlacement σ p₀ = p := Function.Embedding.ext hσ
  have hp : place p₀ cubic = leadingCubic m := by
    rw [leadingCubic, fiveWireCubic, place_trans]
  rw [← he, ← place_relabelPlacement, hp, physicalPermutation_adjoint,
    applyMatrix_mul, applyMatrix_mul, applyPermutation_eq_self _ hψ] at hF
  have hstep : WeightSymmetric (applyMatrix (leadingCubic m) ψ) := by
    have h := applyPermutation_eq_self σ⁻¹ hF
    rw [← applyMatrix_mul, ← physicalPermutation_mul, inv_mul_cancel,
      physicalPermutation_one, applyMatrix_one] at h
    rw [h]
    exact hF
  exact symmetric_cubic_kernel_leading m ψ hψ hstep

private theorem symmetryDefect_mem_generatedOn {n : ℕ} (p : Placement 3 n) (i j : Fin n) :
    symmetryDefect i j ∈ generatedOn p :=
  (generatedOn p).sub_mem (generatedOn p).one_mem (permutation_mem_generatedOn p _)

private theorem place_prefix_mem {n : ℕ} (p : Placement 3 (n+1))
    (hprev : generatedOn p = fixedAlgebra (n+1)) {A : QubitMatrix (n+1)} (hA : Fixed A) :
    place (leadingPlacement (n+1) 1) A ∈ generatedOn (p.trans (leadingPlacement (n+1) 1)) := by
  let e := leadingPlacement (n+1) 1
  let target := generatedOn (p.trans e)
  have hl : generatedOn p ≤ target.comap (placementStarAlgHom e).toAlgHom := by
    apply Algebra.adjoin_le
    rintro X (⟨σ,rfl⟩ | hX)
    · change place e (physicalPermutation σ) ∈ target
      rw [place_physicalPermutation]
      exact permutation_mem_generatedOn _ _
    · obtain rfl := Set.mem_singleton_iff.mp hX
      change place e (place p cubic) ∈ target
      rw [place_trans]
      exact Algebra.subset_adjoin (Or.inr rfl)
  have hmem : A ∈ generatedOn p := by
    rw [hprev]
    exact hA
  exact hl hmem

private theorem prefix_defect_mem (n : ℕ) (p : Placement 3 (n+1))
    (hprev : generatedOn p = fixedAlgebra (n+1))
    (X : QubitMatrix (n+2)) (A : QubitMatrix (n+1)) (hX : Fixed X) (hA : Fixed A)
    (i : Fin (n+2)) :
    X * place (leadingPlacement (n+1) 1) A * symmetryDefect (leadingLast (n+1)) i ∈
      generatedOn (p.trans (leadingPlacement (n+1) 1)) := by
  let e := leadingPlacement (n+1) 1
  let pivot := leadingLast (n+1)
  let a := leadingLast n
  let pen := leadingPenultimate n
  let L := generatedOn (p.trans e)
  change X * place e A * symmetryDefect pivot i ∈ L
  by_cases hi : i = pivot
  · subst i
    have hI : physicalPermutation (Equiv.refl (Fin (n+2))) = 1 := physicalPermutation_one _
    rw [symmetryDefect, Equiv.swap_self, hI, sub_self, mul_zero]
    exact L.zero_mem
  have hpiv : pivot ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    simp [pivot, leadingLast, e, leadingPlacement] at hv
    omega
  have hinside : ∃ j : Fin (n+1), e j = i := by
    induction i using Fin.addCases (m := n + 1) (n := 1) with
    | left j => exact ⟨j, rfl⟩
    | right j =>
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact False.elim (hi rfl)
  obtain ⟨j, hj⟩ := hinside
  let τ : Equiv.Perm (Fin (n+1)) := Equiv.swap a j
  let σ := τ.viaFintypeEmbedding e
  let P := physicalPermutation σ
  let P₀ := physicalPermutation τ
  have hP : place e P₀ = P := place_physicalPermutation e τ
  have hP₁ : P.conjTranspose * P = 1 := (physicalPermutation_unitary σ).1
  have hP₂ : P * P.conjTranspose = 1 := (physicalPermutation_unitary σ).2
  let C (M : QubitMatrix (n+2)) := P * M * P.conjTranspose
  have hC_mul (M N : QubitMatrix (n+2)) : C (M * N) = C M * C N := by
    dsimp only [C]
    calc
      _ = P * M * (P.conjTranspose * P) * N * P.conjTranspose := by
        rw [hP₁, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hC_cancel (M : QubitMatrix (n+2)) : C (P.conjTranspose * M * P) = M := by
    dsimp only [C]
    calc
      _ = (P * P.conjTranspose) * M * (P * P.conjTranspose) := by simp only [mul_assoc]
      _ = M := by rw [hP₂, one_mul, mul_one]
  have hσpivot : σ pivot = pivot := τ.viaFintypeEmbedding_apply_notMem_range e hpiv
  have hσpen : σ pen = i := by
    change (τ.viaFintypeEmbedding e) (e a) = i
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    rw [show τ a = j from Equiv.swap_apply_left _ _, hj]
  have hC_def : C (symmetryDefect pivot pen) = symmetryDefect pivot i := by
    have hs : σ * Equiv.swap pen pivot * σ⁻¹ = Equiv.swap i pivot := by
      rw [Equiv.mul_swap_eq_swap_mul, hσpen, hσpivot, mul_inv_cancel_right]
    dsimp only [C, symmetryDefect, P]
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, hP₂, physicalPermutation_adjoint,
      ← physicalPermutation_mul, ← physicalPermutation_mul, hs]
  let X' := P.conjTranspose * X * P
  let A' := P₀.conjTranspose * A * P₀
  have hx' : Fixed X' := by
    have hP' : Fixed P.conjTranspose := by
      change Fixed ((physicalPermutation σ).conjTranspose)
      rw [physicalPermutation_adjoint]
      exact fixed_physicalPermutation _
    exact (fixedAlgebra _).mul_mem ((fixedAlgebra _).mul_mem hP' hX)
      (fixed_physicalPermutation _)
  have ha' : Fixed A' := by
    have hP' : Fixed P₀.conjTranspose := by
      change Fixed ((physicalPermutation τ).conjTranspose)
      rw [physicalPermutation_adjoint]
      exact fixed_physicalPermutation _
    exact (fixedAlgebra _).mul_mem ((fixedAlgebra _).mul_mem hP' hA)
      (fixed_physicalPermutation _)
  have hA' : C (place e A') = place e A := by
    dsimp only [A']
    rw [place_mul, place_mul, ← place_conjTranspose, hP, hC_cancel]
  obtain ⟨B, hB, he⟩ := lastTwo_defect_factorization n X' A' hx' ha'
  change X' * place e A' * symmetryDefect pivot pen = place e B * symmetryDefect pivot pen at he
  have hf := congrArg C he
  have hxback : C X' = X := hC_cancel X
  change C (X' * place e A' * symmetryDefect pivot pen) =
    C (place e B * symmetryDefect pivot pen) at hf
  rw [hC_mul (X' * place e A'), hC_mul X', hC_mul (place e B),
    hxback, hA', hC_def] at hf
  rw [hf]
  apply L.mul_mem _ (symmetryDefect_mem_generatedOn _ _ _)
  apply L.mul_mem _ _
  · exact L.mul_mem (permutation_mem_generatedOn _ σ) (place_prefix_mem p hprev hB)
  · change (physicalPermutation σ).conjTranspose ∈ L
    rw [physicalPermutation_adjoint]
    exact permutation_mem_generatedOn _ _

private theorem width_step (n : ℕ) (hn : 5 ≤ n+2) (p : Placement 3 (n+1))
    (hprev : generatedOn p = fixedAlgebra (n+1)) :
    generatedOn (p.trans (leadingPlacement (n+1) 1)) = fixedAlgebra (n+2) := by
  let e := leadingPlacement (n+1) 1
  let L := generatedOn (p.trans e)
  let pivot := leadingLast (n+1)
  let F := place (p.trans e) cubic
  let K := defectGramFor F pivot
  apply le_antisymm (generatedOn_le_fixedAlgebra _)
  intro X hX
  have hF : F ∈ L := Algebra.subset_adjoin (Or.inr rfl)
  have hFa : F.conjTranspose = F := by
    dsimp only [F]
    rw [place_conjTranspose, cubic_adjoint]
  have hE (i : Fin (n+2)) : symmetryDefect pivot i ∈ L := symmetryDefect_mem_generatedOn _ _ _
  have hK : K ∈ L := defectGramFor_mem L F hF hFa pivot hE
  have hunit : IsUnit K := defectGramFor_isUnit F pivot (cubic_kernel_of_five_le hn _)
  obtain ⟨R, hR, hKR⟩ := rightInverse_mem_of_isUnit L K hK hunit
  have hXD (i : Fin (n+2)) : X * symmetryDefect pivot i ∈ L := by
    simpa only [place_one, mul_one] using
      prefix_defect_mem n p hprev X 1 hX ⟨Commute.one_right _, Commute.one_right _,
        Commute.one_right _⟩ i
  have hXFD (i : Fin (n+2)) : X * F * symmetryDefect pivot i ∈ L := by
    dsimp only [F]
    rw [← place_trans]
    exact prefix_defect_mem n p hprev X (place p cubic) hX (fixed_place p fixed_cubic) i
  have hXK : X * K ∈ L := by
    change X * defectGramFor F pivot ∈ L
    rw [defectGramFor, Matrix.mul_sum]
    apply L.sum_mem
    rintro ⟨b,i⟩ _
    cases b
    · rw [defectTestFor, symmetryDefect_adjoint, ← mul_assoc]
      exact L.mul_mem (hXD i) (hE i)
    · rw [defectTestFor, Matrix.conjTranspose_mul, hFa, symmetryDefect_adjoint,
        ← mul_assoc X (F * symmetryDefect pivot i), ← mul_assoc X F]
      exact L.mul_mem (hXFD i) (L.mul_mem (hE i) hF)
  have hw := L.mul_mem hXK hR
  rwa [mul_assoc, hKR, mul_one] at hw

/-- Physical permutations and one placed symmetric cubic generate the
full collective tetrahedral fixed algebra at every physical width. -/
theorem generatedOn_eq_fixedAlgebra {n : ℕ} (p : Placement 3 n) :
    generatedOn p = fixedAlgebra n := by
  have hn : 3 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p p.injective
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n = 3
    · subst n
      let q : Placement 3 3 := Function.Embedding.refl _
      rw [generatedOn_eq p q]
      have he : generatedOn q = cubicGenerated := by simp [generatedOn, cubicGenerated, q]
      rw [he, cubicGenerated_eq_fixedAlgebra]
    by_cases h4 : n = 4
    · subst n
      exact generatedOn_four_eq_fixed p
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n-2, by omega⟩
    let q : Placement 3 (r+1) := Fin.castLEEmb (by omega)
    rw [generatedOn_eq p (q.trans (leadingPlacement (r+1) 1))]
    exact width_step r (by omega) q (ih (r+1) (by omega) q (by omega))

theorem commute_fixed_of_generators {n : ℕ} (p : Placement 3 n) (C : QubitMatrix n)
    (hP : ∀ σ : Equiv.Perm (Fin n), Commute C (physicalPermutation σ))
    (hF : Commute C (place p cubic)) (A : QubitMatrix n) (hA : Fixed A) :
    Commute C A := by
  have h : generatedOn p ≤ Subalgebra.centralizer ℂ ({C} : Set (QubitMatrix n)) := by
    apply Algebra.adjoin_le
    rintro M (⟨σ,rfl⟩ | hM)
    · intro U hU
      obtain rfl := Set.mem_singleton_iff.mp hU
      exact (hP σ).eq
    · obtain rfl := Set.mem_singleton_iff.mp hM
      intro U hU
      obtain rfl := Set.mem_singleton_iff.mp hU
      exact hF.eq
  have hmem : A ∈ generatedOn p := by
    rw [generatedOn_eq_fixedAlgebra p]
    exact hA
  exact h hmem C (Set.mem_singleton C)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
