import AdditiveDichotomyRebuild.CoherentExcitationDecay

/-!
# Concrete excitation-sector annihilation identities

Finite-dimensional Hilbert estimates for `analytic:excitation-recurrence`.
The operators below use the same ordered-word coordinates and square-root
normalization as `BosonicAnnihilatorIdentity.hilbertAnnihilator_coeff`.
No recurrence or energy identity is assumed. The full polynomial/Jacobian
bridge is not asserted by this module.
-/
namespace AdditiveDichotomyRebuild.PolynomialExcitationRecurrence

open CoherentExcitationDecay
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Literal permutation symmetry in ordered tensor coordinates. -/
def IsSymmetric {n : ℕ} (x : TensorHilbert n α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → α), x (w ∘ σ) = x w

/-- Support in an actual excitation sector, not an abstract number label. -/
def InSector {n : ℕ} (a₀ : α) (m : ℕ) (x : TensorHilbert n α) : Prop :=
  ∀ w, excitationNumber a₀ w ≠ m → x w = 0

/-- The actual coordinate projection used by `CoherentExcitationDecay`. -/
def excitationProjection {n : ℕ} (a₀ : α) (m : ℕ)
    (x : TensorHilbert n α) : TensorHilbert n α :=
  coordinateProjection (sectorSet (excitationNumber a₀) m) x

@[simp] theorem excitationProjection_apply {n : ℕ} (a₀ : α) (m : ℕ)
    (x : TensorHilbert n α) (w : Fin n → α) :
    excitationProjection a₀ m x w = if excitationNumber a₀ w = m then x w else 0 := by
  simp [excitationProjection, sectorSet]

theorem excitationProjection_inSector {n : ℕ} (a₀ : α) (m : ℕ)
    (x : TensorHilbert n α) : InSector a₀ m (excitationProjection a₀ m x) := by
  intro w hw
  simp [hw]

theorem excitationProjection_eq_self {n : ℕ} (a₀ : α) (m : ℕ)
    (x : TensorHilbert n α) (hx : InSector a₀ m x) :
    excitationProjection a₀ m x = x := by
  ext w
  by_cases hw : excitationNumber a₀ w = m
  · simp [hw]
  · simp [hw, hx w hw]

theorem excitationNumber_permute {n : ℕ} (a₀ : α) (w : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : excitationNumber a₀ (w ∘ σ) = excitationNumber a₀ w := by
  exact Equiv.sum_comp σ (fun i => if w i = a₀ then 0 else 1)

theorem excitationProjection_symmetric {n : ℕ} (a₀ : α) (m : ℕ)
    (x : TensorHilbert n α) (hx : IsSymmetric x) :
    IsSymmetric (excitationProjection a₀ m x) := by
  intro σ w
  simp only [excitationProjection_apply, excitationNumber_permute, hx σ w]

@[simp] theorem excitationNumber_snoc {n : ℕ} (a₀ j : α) (w : Fin n → α) :
    excitationNumber a₀ (Fin.snoc w j) =
      excitationNumber a₀ w + if j = a₀ then 0 else 1 := by
  simp [excitationNumber, Fin.sum_univ_castSucc]

/-- Coordinate annihilation on ambient word space, with the physical √degree
factor. Its restriction to symmetric tensors is the bosonic annihilator. -/
def annihilate (n : ℕ) (j : α) : TensorHilbert (n + 1) α →ₗ[ℂ] TensorHilbert n α where
  toFun x := WithLp.toLp 2 (fun w => (Real.sqrt (n + 1 : ℝ) : ℂ) * x (Fin.snoc w j))
  map_add' x y := by ext w; exact mul_add _ _ _
  map_smul' c x := by
    ext w
    change (Real.sqrt (n + 1 : ℝ) : ℂ) * (c * x.ofLp (Fin.snoc w j)) =
      c * ((Real.sqrt (n + 1 : ℝ) : ℂ) * x.ofLp (Fin.snoc w j))
    ring

@[simp] theorem annihilate_apply (n : ℕ) (j : α) (x : TensorHilbert (n + 1) α)
    (w : Fin n → α) :
    annihilate n j x w = (Real.sqrt (n + 1 : ℝ) : ℂ) * x (Fin.snoc w j) := rfl

theorem annihilate_coordinate_norm_sq (n : ℕ) (j : α)
    (x : TensorHilbert (n + 1) α) (w : Fin n → α) :
    ‖annihilate n j x w‖ ^ 2 = (n + 1 : ℝ) * ‖x (Fin.snoc w j)‖ ^ 2 := by
  rw [annihilate_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- Annihilation and excitation projection have the exact sector shift. -/
theorem annihilate_projection (n m : ℕ) (a₀ j : α) (x : TensorHilbert (n + 1) α) :
    excitationProjection a₀ m (annihilate n j x) =
      annihilate n j (excitationProjection a₀ (m + if j = a₀ then 0 else 1) x) := by
  ext w
  simp only [excitationProjection_apply, annihilate_apply, excitationNumber_snoc]
  by_cases h : excitationNumber a₀ w = m
  · simp [h]
  · have hh : excitationNumber a₀ w + (if j = a₀ then 0 else 1) ≠
        m + (if j = a₀ then 0 else 1) := by omega
    simp [h, hh]

theorem annihilate_inSector (n m : ℕ) (a₀ j : α)
    (x : TensorHilbert (n + 1) α)
    (hx : InSector a₀ (m + if j = a₀ then 0 else 1) x) :
    InSector a₀ m (annihilate n j x) := by
  intro w hw
  rw [annihilate_apply, hx (Fin.snoc w j), mul_zero]
  rw [excitationNumber_snoc]
  omega

/-- Sum over coordinates split into the final letter and its initial word. -/
theorem sum_snoc (n : ℕ) (f : (Fin (n + 1) → α) → ℝ) :
    (∑ j : α, ∑ w : Fin n → α, f (Fin.snoc w j)) = ∑ v, f v := by
  have h := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => α)) f
  change (∑ p : α × (Fin n → α), f (Fin.snoc p.2 p.1)) = ∑ v, f v at h
  simpa only [Fintype.sum_prod_type] using h

/-- The full number-operator identity already holds on ambient word space. -/
theorem sum_annihilate_norm_sq (n : ℕ) (x : TensorHilbert (n + 1) α) :
    (∑ j : α, ‖annihilate n j x‖ ^ 2) = (n + 1 : ℝ) * ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, annihilate_coordinate_norm_sq]
  simp_rw [← Finset.mul_sum]
  exact congrArg (fun t : ℝ => (n + 1 : ℝ) * t)
    (sum_snoc n (fun w => ‖x.ofLp w‖ ^ 2))

/-- The population whose i-th tensor coordinate is transverse to a₀. -/
def positionMass {n : ℕ} (a₀ : α) (x : TensorHilbert n α) (i : Fin n) : ℝ :=
  ∑ w : Fin n → α, if w i = a₀ then 0 else ‖x w‖ ^ 2

/-- Reindex ordered words by a permutation. -/
def permuteWords {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → α) ≃ (Fin n → α) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

theorem positionMass_permute {n : ℕ} (a₀ : α) (x : TensorHilbert n α)
    (hx : IsSymmetric x) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    positionMass a₀ x (σ i) = positionMass a₀ x i := by
  have h := (permuteWords (α := α) σ).sum_comp
    (fun w => if w i = a₀ then (0 : ℝ) else ‖x w‖ ^ 2)
  simpa only [permuteWords, Equiv.coe_fn_mk, Function.comp_apply,
    hx σ, positionMass] using h

theorem positionMass_eq {n : ℕ} (a₀ : α) (x : TensorHilbert n α)
    (hx : IsSymmetric x) (i j : Fin n) : positionMass a₀ x i = positionMass a₀ x j := by
  simpa using positionMass_permute a₀ x hx (Equiv.swap i j) j

/-- Excitation number is the sum of actual one-coordinate populations. -/
theorem sum_positionMass {n : ℕ} (a₀ : α) (m : ℕ) (x : TensorHilbert n α)
    (hx : InSector a₀ m x) :
    (∑ i : Fin n, positionMass a₀ x i) = (m : ℝ) * ‖x‖ ^ 2 := by
  unfold positionMass
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases he : excitationNumber a₀ w = m
  · have hc : (∑ i : Fin n, if w i = a₀ then (0 : ℝ) else 1) = m := by
      exact_mod_cast he
    calc
      _ = (∑ i : Fin n, if w i = a₀ then (0 : ℝ) else 1) * ‖x w‖ ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        split_ifs <;> simp
      _ = _ := by rw [hc]
  · simp [hx w he]

/-- Transverse annihilators measure the last-coordinate population. -/
theorem sum_transverse_annihilate (n : ℕ) (a₀ : α) (x : TensorHilbert (n + 1) α) :
    (∑ j ∈ Finset.univ.erase a₀, ‖annihilate n j x‖ ^ 2) =
      (n + 1 : ℝ) * positionMass a₀ x (Fin.last n) := by
  classical
  have he : (∑ j ∈ Finset.univ.erase a₀, ‖annihilate n j x‖ ^ 2) =
      ∑ j : α, if j = a₀ then 0 else ‖annihilate n j x‖ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
    simp only [ite_true, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [he]
  simp only [EuclideanSpace.norm_sq_eq, annihilate_coordinate_norm_sq]
  calc
    _ = (n + 1 : ℝ) * ∑ j : α, ∑ w : Fin n → α,
        if (Fin.snoc w j : Fin (n + 1) → α) (Fin.last n) = a₀ then 0 else ‖x (Fin.snoc w j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = a₀ <;> simp [h, Finset.mul_sum]
    _ = _ := congrArg (fun t : ℝ => (n + 1 : ℝ) * t)
      (sum_snoc n (fun w => if w (Fin.last n) = a₀ then 0 else ‖x.ofLp w‖ ^ 2))

/-- The leading-term identity in the manuscript, on the actual symmetric
m-excitation sector: ∑j≠0 ‖aⱼ xₘ‖² = m ‖xₘ‖². -/
theorem transverse_number_identity (n m : ℕ) (a₀ : α)
    (x : TensorHilbert (n + 1) α) (hs : IsSymmetric x) (hm : InSector a₀ m x) :
    (∑ j ∈ Finset.univ.erase a₀, ‖annihilate n j x‖ ^ 2) = (m : ℝ) * ‖x‖ ^ 2 := by
  rw [sum_transverse_annihilate]
  have h := sum_positionMass a₀ m x hm
  have he : (∑ i : Fin (n + 1), positionMass a₀ x i) =
      (n + 1 : ℝ) * positionMass a₀ x (Fin.last n) := by
    simp_rw [positionMass_eq a₀ x hs _ (Fin.last n)]
    simp
  exact he.symm.trans h

/-- Every individual transverse annihilator has the sharp √m bound. -/
theorem transverse_annihilate_norm_sq_le (n m : ℕ) (a₀ j : α)
    (x : TensorHilbert (n + 1) α) (hs : IsSymmetric x) (hm : InSector a₀ m x)
    (hj : j ≠ a₀) : ‖annihilate n j x‖ ^ 2 ≤ (m : ℝ) * ‖x‖ ^ 2 := by
  rw [← transverse_number_identity n m a₀ x hs hm]
  exact Finset.single_le_sum (f := fun i : α => ‖annihilate n i x‖ ^ 2)
    (fun i hi => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

/-- Exact longitudinal (vacuum-coordinate) annihilation norm. -/
theorem vacuum_annihilate_norm_sq (n m : ℕ) (a₀ : α)
    (x : TensorHilbert (n + 1) α) (hs : IsSymmetric x) (hm : InSector a₀ m x) :
    ‖annihilate n a₀ x‖ ^ 2 = ((n + 1 : ℝ) - m) * ‖x‖ ^ 2 := by
  have ha := sum_annihilate_norm_sq n x
  have ht := transverse_number_identity n m a₀ x hs hm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀), ht] at ha
  nlinarith

/-- Extend a permutation while fixing the last slot. -/
def fixLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snoc_permute {n : ℕ} (w : Fin n → α) (j : α) (σ : Equiv.Perm (Fin n)) :
    Fin.snoc w j ∘ fixLast σ = Fin.snoc (w ∘ σ) j := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [fixLast, Function.comp_def]

theorem annihilate_symmetric (n : ℕ) (j : α) (x : TensorHilbert (n + 1) α)
    (hx : IsSymmetric x) : IsSymmetric (annihilate n j x) := by
  intro σ w
  simp only [annihilate_apply]
  rw [← snoc_permute, hx]

/-- An ordered word of actual annihilation operators. -/
def annihilateWord (n : ℕ) : (r : ℕ) → (Fin r → α) →
    TensorHilbert (n + r) α →ₗ[ℂ] TensorHilbert n α
  | 0, _ => LinearMap.id
  | r + 1, v => (annihilateWord n r (Fin.init v)).comp
      (annihilate (n + r) (v (Fin.last r)))

@[simp] theorem annihilateWord_zero (n : ℕ) (v : Fin 0 → α)
    (x : TensorHilbert n α) : annihilateWord n 0 v x = x := rfl

@[simp] theorem annihilateWord_succ (n r : ℕ) (v : Fin (r + 1) → α)
    (x : TensorHilbert (n + (r + 1)) α) :
    annihilateWord n (r + 1) v x =
      annihilateWord n r (Fin.init v) (annihilate (n + r) (v (Fin.last r)) x) := rfl

/-- Sharp falling-factorial bound for any transverse word. It follows by
iteration of the proved number identity and exact excitation shifts. -/
theorem transverse_word_norm_sq_le (n r m : ℕ) (a₀ : α) (v : Fin r → α)
    (hv : ∀ i, v i ≠ a₀) (x : TensorHilbert (n + r) α)
    (hs : IsSymmetric x) (hm : InSector a₀ (m + r) x) :
    ‖annihilateWord n r v x‖ ^ 2 ≤ ((m + r).descFactorial r : ℝ) * ‖x‖ ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have ha := transverse_annihilate_norm_sq_le (n + r) (m + (r + 1)) a₀
        (v (Fin.last r)) x hs hm (hv _)
      have hsector : InSector a₀ (m + r)
          (annihilate (n + r) (v (Fin.last r)) x) := by
        apply annihilate_inSector (n + r) (m + r) a₀
        simpa [hv, Nat.add_assoc] using hm
      have hh := ih (Fin.init v) (fun i => hv i.castSucc)
        (annihilate (n + r) (v (Fin.last r)) x)
        (annihilate_symmetric _ _ _ hs) hsector
      rw [annihilateWord_succ]
      calc
        _ ≤ ((m + r).descFactorial r : ℝ) *
            ‖annihilate (n + r) (v (Fin.last r)) x‖ ^ 2 := hh
        _ ≤ ((m + r).descFactorial r : ℝ) *
            ((m + (r + 1) : ℕ) : ℝ) * ‖x‖ ^ 2 := by
          have h := mul_le_mul_of_nonneg_left ha
            (Nat.cast_nonneg ((m + r).descFactorial r) : (0 : ℝ) ≤ _)
          simpa [mul_assoc] using h
        _ = _ := by
          rw [show m + (r + 1) = (m + r) + 1 by omega,
            Nat.succ_descFactorial_succ, Nat.cast_mul]
          ring

/-- Norm version of the sharp transverse word estimate. -/
theorem transverse_word_norm_le (n r m : ℕ) (a₀ : α) (v : Fin r → α)
    (hv : ∀ i, v i ≠ a₀) (x : TensorHilbert (n + r) α)
    (hs : IsSymmetric x) (hm : InSector a₀ (m + r) x) :
    ‖annihilateWord n r v x‖ ≤ Real.sqrt ((m + r).descFactorial r) * ‖x‖ := by
  have hh := transverse_word_norm_sq_le n r m a₀ v hv x hs hm
  have hf := Real.sq_sqrt (Nat.cast_nonneg ((m + r).descFactorial r) : (0 : ℝ) ≤ _)
  have hp : 0 ≤ Real.sqrt ((m + r).descFactorial r) * ‖x‖ := by positivity
  nlinarith [norm_nonneg (annihilateWord n r v x), sq_nonneg
    (Real.sqrt ((m + r).descFactorial r) * ‖x‖ - ‖annihilateWord n r v x‖)]

/-- A fixed coefficient sum of transverse monomials is a concrete
homogeneous differential operator, with explicit coefficient L1 bound. -/
def homogeneousTransverseOperator {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α) :
    TensorHilbert (n + r) α →ₗ[ℂ] TensorHilbert n α :=
  ∑ k, c k • annihilateWord n r (v k)

theorem homogeneousTransverseOperator_norm_le {κ : Type*} [Fintype κ]
    (n r m : ℕ) (a₀ : α) (c : κ → ℂ) (v : κ → Fin r → α)
    (hv : ∀ k i, v k i ≠ a₀) (x : TensorHilbert (n + r) α)
    (hs : IsSymmetric x) (hm : InSector a₀ (m + r) x) :
    ‖homogeneousTransverseOperator n r c v x‖ ≤
      (∑ k, ‖c k‖) * Real.sqrt ((m + r).descFactorial r) * ‖x‖ := by
  unfold homogeneousTransverseOperator
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  calc
    _ ≤ ∑ k, ‖c k • annihilateWord n r (v k) x‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖c k‖ * (Real.sqrt ((m + r).descFactorial r) * ‖x‖) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (transverse_word_norm_le n r m a₀ (v k) (hv k) x hs hm) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- An all-vacuum word preserves excitation number. -/
theorem vacuum_word_inSector (n r m : ℕ) (a₀ : α)
    (x : TensorHilbert (n + r) α) (hm : InSector a₀ m x) :
    InSector a₀ m (annihilateWord n r (fun _ => a₀) x) := by
  induction r with
  | zero => exact hm
  | succ r ih =>
      apply ih
      apply annihilate_inSector (n + r) m a₀ a₀
      simpa using hm

/-- The vacuum word contributes its exact occupation falling factorial. -/
theorem vacuum_word_norm_sq (n r m : ℕ) (a₀ : α)
    (x : TensorHilbert (n + r) α) (hs : IsSymmetric x) (hm : InSector a₀ m x)
    (hmn : m ≤ n) :
    ‖annihilateWord n r (fun _ => a₀) x‖ ^ 2 =
      ((n + r - m).descFactorial r : ℝ) * ‖x‖ ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hm' : InSector a₀ m (annihilate (n + r) a₀ x) := by
        apply annihilate_inSector (n + r) m a₀ a₀
        simpa using hm
      rw [annihilateWord_succ]
      change ‖annihilateWord n r (fun _ => a₀) (annihilate (n + r) a₀ x)‖ ^ 2 = _
      rw [ih _ (annihilate_symmetric _ _ _ hs) hm',
        vacuum_annihilate_norm_sq (n + r) m a₀ x hs hm]
      have hn : m ≤ n + r := by omega
      have hcast : (↑(n + r) + 1 - (m : ℝ)) = ((n + r - m + 1 : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
        ring
      rw [hcast, show n + (r + 1) - m = (n + r - m) + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.cast_mul]
      ring

/-- Full leading-term norm from the source. There are r vacuum annihilators
and one transverse annihilator, all actual operators on symmetric tensors. -/
theorem leading_term_norm_identity (n r m : ℕ) (a₀ : α)
    (x : TensorHilbert (n + r + 1) α) (hs : IsSymmetric x)
    (hm : InSector a₀ (m + 1) x) (hmn : m ≤ n) :
    (∑ j ∈ Finset.univ.erase a₀,
      ‖annihilateWord n r (fun _ => a₀) (annihilate (n + r) j x)‖ ^ 2) =
      ((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ) * ‖x‖ ^ 2 := by
  calc
    _ = ∑ j ∈ Finset.univ.erase a₀,
        ((n + r - m).descFactorial r : ℝ) * ‖annihilate (n + r) j x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply vacuum_word_norm_sq n r m a₀ _ (annihilate_symmetric _ _ _ hs) _ hmn
      apply annihilate_inSector (n + r) m a₀ j
      simpa [Finset.ne_of_mem_erase hj] using hm
    _ = _ := by
      rw [← Finset.mul_sum, transverse_number_identity (n + r) (m + 1) a₀ x hs hm]
      push_cast
      ring

/-- Projection is linear on the actual ambient Hilbert space. -/
def excitationProjector {n : ℕ} (a₀ : α) (m : ℕ) :
    TensorHilbert n α →ₗ[ℂ] TensorHilbert n α where
  toFun := excitationProjection a₀ m
  map_add' x y := by
    ext w
    by_cases h : excitationNumber a₀ w = m <;> simp [excitationProjection_apply, h]
  map_smul' c x := by
    ext w
    by_cases h : excitationNumber a₀ w = m <;> simp [excitationProjection_apply, h]

theorem excitationNumber_init_last (r : ℕ) (a₀ : α) (v : Fin (r + 1) → α) :
    excitationNumber a₀ v = excitationNumber a₀ (Fin.init v) +
      if v (Fin.last r) = a₀ then 0 else 1 := by
  simpa using excitationNumber_snoc a₀ (v (Fin.last r)) (Fin.init v)

/-- Every actual annihilation word shifts excitation by its transverse
letter count, so projecting a polynomial constraint selects its input sectors. -/
theorem annihilateWord_projection (n r m : ℕ) (a₀ : α) (v : Fin r → α)
    (x : TensorHilbert (n + r) α) :
    excitationProjection a₀ m (annihilateWord n r v x) =
      annihilateWord n r v (excitationProjection a₀ (m + excitationNumber a₀ v) x) := by
  induction r with
  | zero => simp [excitationNumber]
  | succ r ih =>
      rw [annihilateWord_succ, ih, annihilate_projection, annihilateWord_succ,
        excitationNumber_init_last]
      simp only [Nat.add_assoc]

/-- Projection of a genuine homogeneous word-sum kernel equation. This is
an operator consequence, rather than a numerical recurrence hypothesis. -/
theorem projected_polynomial_kernel {κ : Type*} [Fintype κ]
    (n r m : ℕ) (a₀ : α) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : TensorHilbert (n + r) α) (hx : homogeneousTransverseOperator n r c v x = 0) :
    (∑ k, c k • annihilateWord n r (v k)
      (excitationProjection a₀ (m + excitationNumber a₀ (v k)) x)) = 0 := by
  have h := congrArg (excitationProjector a₀ m) hx
  simp only [homogeneousTransverseOperator, LinearMap.sum_apply, LinearMap.smul_apply] at h
  simp only [map_sum, map_smul, map_zero] at h
  simpa only [excitationProjector, LinearMap.coe_mk, AddHom.coe_mk,
    annihilateWord_projection] using h

/-- Literal normalized-form operator: r vacuum annihilations followed by
one transverse annihilation, plus fixed degree-(r+1) word terms. -/
def normalFormOperator {κ : Type*} [Fintype κ]
    (n r : ℕ) (a₀ j : α) (c : κ → ℂ) (v : κ → Fin (r + 1) → α) :
    TensorHilbert (n + r + 1) α →ₗ[ℂ] TensorHilbert n α :=
  (annihilateWord n r (fun _ => a₀)).comp (annihilate (n + r) j) +
    homogeneousTransverseOperator n (r + 1) c v

/-- Source projection step derived from the actual normalized-form kernel. -/
theorem projected_normalForm_kernel {κ : Type*} [Fintype κ]
    (n r m : ℕ) (a₀ j : α) (hj : j ≠ a₀)
    (c : κ → ℂ) (v : κ → Fin (r + 1) → α)
    (x : TensorHilbert (n + r + 1) α) (hx : normalFormOperator n r a₀ j c v x = 0) :
    annihilateWord n r (fun _ => a₀)
        (annihilate (n + r) j (excitationProjection a₀ (m + 1) x)) +
      (∑ k, c k • annihilateWord n (r + 1) (v k)
        (excitationProjection a₀ (m + excitationNumber a₀ (v k)) x)) = 0 := by
  have h := congrArg (excitationProjector a₀ m) hx
  simp only [normalFormOperator, homogeneousTransverseOperator, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h
  simp only [map_add, map_sum, map_smul, map_zero] at h
  simp only [excitationProjector, LinearMap.coe_mk, AddHom.coe_mk,
    annihilateWord_projection, annihilate_projection] at h
  simpa [excitationNumber, hj] using h

/-- An individual annihilator is bounded by the total particle number. -/
theorem annihilate_norm_sq_le (n : ℕ) (j : α) (x : TensorHilbert (n + 1) α) :
    ‖annihilate n j x‖ ^ 2 ≤ (n + 1 : ℝ) * ‖x‖ ^ 2 := by
  rw [← sum_annihilate_norm_sq]
  exact Finset.single_le_sum (f := fun i : α => ‖annihilate n i x‖ ^ 2)
    (fun i hi => sq_nonneg _) (Finset.mem_univ j)

theorem excitationNumber_le (r : ℕ) (a₀ : α) (v : Fin r → α) :
    excitationNumber a₀ v ≤ r := by
  calc
    _ ≤ ∑ i : Fin r, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs <;> omega
    _ = r := by simp

/-- A mixed vacuum/transverse word pays one factor N per vacuum letter
and one factor M per transverse letter. This proves the higher-term scaling
from actual operators and the exact excitation sector, without an oracle. -/
theorem mixed_word_norm_sq_le (n r m N M : ℕ) (a₀ : α) (v : Fin r → α)
    (x : TensorHilbert (n + r) α) (hs : IsSymmetric x)
    (hm : InSector a₀ (m + excitationNumber a₀ v) x)
    (hN : n + r ≤ N) (hM : m + excitationNumber a₀ v ≤ M) :
    ‖annihilateWord n r v x‖ ^ 2 ≤
      (N : ℝ) ^ (r - excitationNumber a₀ v) *
        (M : ℝ) ^ excitationNumber a₀ v * ‖x‖ ^ 2 := by
  induction r with
  | zero => simp [excitationNumber]
  | succ r ih =>
      have hc := excitationNumber_init_last r a₀ v
      have he := excitationNumber_le r a₀ (Fin.init v)
      have hm' : InSector a₀ (m + excitationNumber a₀ (Fin.init v))
          (annihilate (n + r) (v (Fin.last r)) x) := by
        apply annihilate_inSector
        simpa only [hc, Nat.add_assoc] using hm
      have hM' : m + excitationNumber a₀ (Fin.init v) ≤ M := by omega
      have hh := ih (Fin.init v) (annihilate (n + r) (v (Fin.last r)) x)
        (annihilate_symmetric _ _ _ hs) hm' (by omega) hM'
      have hp : 0 ≤ (N : ℝ) ^ (r - excitationNumber a₀ (Fin.init v)) *
          (M : ℝ) ^ excitationNumber a₀ (Fin.init v) := by positivity
      rw [annihilateWord_succ]
      by_cases hv : v (Fin.last r) = a₀
      · have ha := annihilate_norm_sq_le (n + r) (v (Fin.last r)) x
        have hNr : ((n + r : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hN
        have hab : ‖annihilate (n + r) (v (Fin.last r)) x‖ ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 :=
          ha.trans (mul_le_mul_of_nonneg_right hNr (sq_nonneg _))
        have hb := hh.trans (mul_le_mul_of_nonneg_left hab hp)
        have hcount : excitationNumber a₀ v = excitationNumber a₀ (Fin.init v) := by
          simpa [hv] using hc
        have hexp : r + 1 - excitationNumber a₀ v =
            (r - excitationNumber a₀ (Fin.init v)) + 1 := by omega
        rw [hexp, hcount, pow_succ (N : ℝ) (r - excitationNumber a₀ (Fin.init v))]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hb
      · have ha := transverse_annihilate_norm_sq_le (n + r)
          (m + excitationNumber a₀ v) a₀ (v (Fin.last r)) x hs hm hv
        have hMr : ((m + excitationNumber a₀ v : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
        have hab : ‖annihilate (n + r) (v (Fin.last r)) x‖ ^ 2 ≤ (M : ℝ) * ‖x‖ ^ 2 :=
          ha.trans (mul_le_mul_of_nonneg_right hMr (sq_nonneg _))
        have hb := hh.trans (mul_le_mul_of_nonneg_left hab hp)
        have hcount : excitationNumber a₀ v = excitationNumber a₀ (Fin.init v) + 1 := by
          simpa [hv] using hc
        have hexp : r + 1 - excitationNumber a₀ v = r - excitationNumber a₀ (Fin.init v) := by omega
        simpa [hexp, hcount, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hb

/-- The source's n^(vacuum/2) m^(transverse/2) scaling, in an exact square-root
form which avoids fractional real-power conventions. -/
theorem mixed_word_norm_le (n r m N M : ℕ) (a₀ : α) (v : Fin r → α)
    (x : TensorHilbert (n + r) α) (hs : IsSymmetric x)
    (hm : InSector a₀ (m + excitationNumber a₀ v) x)
    (hN : n + r ≤ N) (hM : m + excitationNumber a₀ v ≤ M) :
    ‖annihilateWord n r v x‖ ≤
      Real.sqrt ((N : ℝ) ^ (r - excitationNumber a₀ v) *
        (M : ℝ) ^ excitationNumber a₀ v) * ‖x‖ := by
  have hh := mixed_word_norm_sq_le n r m N M a₀ v x hs hm hN hM
  have hf := Real.sq_sqrt (show 0 ≤ (N : ℝ) ^ (r - excitationNumber a₀ v) *
      (M : ℝ) ^ excitationNumber a₀ v by positivity)
  have hp : 0 ≤ Real.sqrt ((N : ℝ) ^ (r - excitationNumber a₀ v) *
      (M : ℝ) ^ excitationNumber a₀ v) * ‖x‖ := by positivity
  nlinarith [norm_nonneg (annihilateWord n r v x)]

/-- Explicit bound for a degree-r word acting from input excitation m+s. -/
def wordWeight (N r m : ℕ) (a₀ : α) (v : Fin r → α) : ℝ :=
  Real.sqrt ((N : ℝ) ^ (r - excitationNumber a₀ v) *
    (m + excitationNumber a₀ v : ℕ) ^ excitationNumber a₀ v)

/-- Exact common norm multiplier of the normalized leading terms. -/
def leadingFactor (n r m : ℕ) : ℝ :=
  Real.sqrt (((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ))

theorem leadingFactor_pos (n r m : ℕ) (hmn : m ≤ n) : 0 < leadingFactor n r m := by
  apply Real.sqrt_pos.mpr
  have hf : 0 < (n + r - m).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  exact mul_pos (by exact_mod_cast hf) (by positivity)

/-- Finite recurrence before division, derived entirely from the actual
normalized-form operator kernels. All amplitudes are actual sector norms. -/
theorem normalForm_finite_inequality {κ : Type*} [Fintype κ]
    (n r m : ℕ) (a₀ : α) (c : α → κ → ℂ) (v : α → κ → Fin (r + 1) → α)
    (x : TensorHilbert (n + r + 1) α) (hs : IsSymmetric x) (hmn : m ≤ n)
    (hkernel : ∀ j, j ≠ a₀ → normalFormOperator n r a₀ j (c j) (v j) x = 0) :
    leadingFactor n r m * sectorAmplitude (excitationNumber a₀) x (m + 1) ≤
      ∑ j ∈ Finset.univ.erase a₀, ∑ k,
        ‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) *
          sectorAmplitude (excitationNumber a₀) x (m + excitationNumber a₀ (v j k)) := by
  let y := excitationProjection a₀ (m + 1) x
  let L : α → ℝ := fun j => ‖annihilateWord n r (fun _ => a₀) (annihilate (n + r) j y)‖
  let B : α → ℝ := fun j => ∑ k,
    ‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) *
      sectorAmplitude (excitationNumber a₀) x (m + excitationNumber a₀ (v j k))
  have hpoint : ∀ j ∈ Finset.univ.erase a₀, L j ≤ B j := by
    intro j hj
    have hk := projected_normalForm_kernel n r m a₀ j (Finset.ne_of_mem_erase hj)
      (c j) (v j) x (hkernel j (Finset.ne_of_mem_erase hj))
    have he := eq_neg_of_add_eq_zero_left hk
    dsimp [L, y, B]
    rw [he, norm_neg]
    calc
      _ ≤ ∑ k, ‖c j k • annihilateWord n (r + 1) (v j k)
          (excitationProjection a₀ (m + excitationNumber a₀ (v j k)) x)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_smul]
        have hw := mixed_word_norm_le n (r + 1) m (n + r + 1)
          (m + excitationNumber a₀ (v j k)) a₀ (v j k)
          (excitationProjection a₀ (m + excitationNumber a₀ (v j k)) x)
          (excitationProjection_symmetric _ _ _ hs) (excitationProjection_inSector _ _ _) (by omega) le_rfl
        have hh := mul_le_mul_of_nonneg_left hw (norm_nonneg (c j k))
        simpa only [wordWeight, sectorAmplitude, excitationProjection, mul_assoc] using hh
  have hlead : (∑ j ∈ Finset.univ.erase a₀, L j ^ 2) =
      ((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ) * ‖y‖ ^ 2 :=
    leading_term_norm_identity n r m a₀ y (excitationProjection_symmetric _ _ _ hs)
      (excitationProjection_inSector _ _ _) hmn
  have htotal : (∑ j ∈ Finset.univ.erase a₀, L j) ≤ ∑ j ∈ Finset.univ.erase a₀, B j :=
    Finset.sum_le_sum hpoint
  have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase a₀, L j :=
    Finset.sum_nonneg fun j hj => norm_nonneg _
  have hbnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase a₀, B j := hnonneg.trans htotal
  have hsq : ((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ) * ‖y‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase a₀, B j) ^ 2 := by
    rw [← hlead]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun j hj => norm_nonneg _)).trans
      (pow_le_pow_left₀ hnonneg htotal 2)
  have hf : leadingFactor n r m ^ 2 =
      ((n + r - m).descFactorial r : ℝ) * (m + 1 : ℝ) := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ leadingFactor n r m * ‖y‖ :=
    mul_nonneg (leadingFactor_pos n r m hmn).le (norm_nonneg _)
  change leadingFactor n r m * ‖y‖ ≤ ∑ j ∈ Finset.univ.erase a₀, B j
  nlinarith

/-- Exact weighted numerical recurrence from actual normalized polynomial
annihilation. No numerical recurrence is supplied as a premise. -/
theorem normalForm_finite_recurrence {κ : Type*} [Fintype κ]
    (n r m : ℕ) (a₀ : α) (c : α → κ → ℂ) (v : α → κ → Fin (r + 1) → α)
    (x : TensorHilbert (n + r + 1) α) (hs : IsSymmetric x) (hmn : m ≤ n)
    (hkernel : ∀ j, j ≠ a₀ → normalFormOperator n r a₀ j (c j) (v j) x = 0) :
    sectorAmplitude (excitationNumber a₀) x (m + 1) ≤
      ∑ j ∈ Finset.univ.erase a₀, ∑ k,
        (‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) / leadingFactor n r m) *
          sectorAmplitude (excitationNumber a₀) x (m + excitationNumber a₀ (v j k)) := by
  have h := normalForm_finite_inequality n r m a₀ c v x hs hmn hkernel
  have hf := leadingFactor_pos n r m hmn
  calc
    _ ≤ (∑ j ∈ Finset.univ.erase a₀, ∑ k,
        ‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) *
          sectorAmplitude (excitationNumber a₀) x (m + excitationNumber a₀ (v j k))) /
          leadingFactor n r m := (le_div_iff₀ hf).mpr (by simpa [mul_comm] using h)
    _ = _ := by
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- The polynomial kernel equations give the recurrence. The explicit
coefficient row bound supplies the numerical hypothesis for iteration. -/
theorem normalForm_stepBound {κ : Type*} [Fintype κ]
    (n r M : ℕ) (a₀ : α) (c : α → κ → ℂ) (v : α → κ → Fin (r + 1) → α)
    (x : TensorHilbert (n + r + 1) α) (hs : IsSymmetric x) (hM : M ≤ n + 1)
    (hkernel : ∀ j, j ≠ a₀ → normalFormOperator n r a₀ j (c j) (v j) x = 0)
    (hforward : ∀ j, j ≠ a₀ → ∀ k, 2 ≤ excitationNumber a₀ (v j k))
    (q : ℝ)
    (hbudget : ∀ m, m + 1 ≤ M →
      (∑ j ∈ Finset.univ.erase a₀, ∑ k,
        ‖c j k‖ * wordWeight (n + r + 1) (r + 1) m a₀ (v j k) / leadingFactor n r m) ≤ q) :
    StepBound (sectorAmplitude (excitationNumber a₀) x) M r q := by
  intro l hl hlM B hB hsucc
  have hlid : l - 1 + 1 = l := by omega
  have hmn : l - 1 ≤ n := by omega
  have hrec := normalForm_finite_recurrence n r (l - 1) a₀ c v x hs hmn hkernel
  rw [hlid] at hrec
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase a₀, ∑ k,
        (‖c j k‖ * wordWeight (n + r + 1) (r + 1) (l - 1) a₀ (v j k) /
          leadingFactor n r (l - 1)) *
          sectorAmplitude (excitationNumber a₀) x (l - 1 + excitationNumber a₀ (v j k)) := hrec
    _ ≤ ∑ j ∈ Finset.univ.erase a₀, ∑ k,
        (‖c j k‖ * wordWeight (n + r + 1) (r + 1) (l - 1) a₀ (v j k) /
          leadingFactor n r (l - 1)) * B := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      have he2 := hforward j (Finset.ne_of_mem_erase hj) k
      have her := excitationNumber_le (r + 1) a₀ (v j k)
      have hsuc := hsucc (excitationNumber a₀ (v j k) - 2) (Finset.mem_range.mpr (by omega))
      have heq : l + (excitationNumber a₀ (v j k) - 2) + 1 =
          l - 1 + excitationNumber a₀ (v j k) := by omega
      rw [heq] at hsuc
      apply mul_le_mul_of_nonneg_left hsuc
      unfold wordWeight leadingFactor
      positivity
    _ = (∑ j ∈ Finset.univ.erase a₀, ∑ k,
        ‖c j k‖ * wordWeight (n + r + 1) (r + 1) (l - 1) a₀ (v j k) /
          leadingFactor n r (l - 1)) * B := by simp only [Finset.sum_mul]
    _ ≤ q * B := mul_le_mul_of_nonneg_right (hbudget (l - 1) (by omega)) hB

/-- The standard falling-factorial coefficient of an annihilation word. -/
def wordNormalization (n r : ℕ) : ℂ :=
  (Real.sqrt ((n + r).descFactorial r : ℝ) : ℂ)

@[simp] theorem wordNormalization_zero (n : ℕ) : wordNormalization n 0 = 1 := by
  simp [wordNormalization]

theorem wordNormalization_succ (n r : ℕ) :
    wordNormalization n (r + 1) =
      wordNormalization n r * (Real.sqrt (n + r + 1 : ℝ) : ℂ) := by
  unfold wordNormalization
  rw [show n + (r + 1) = (n + r) + 1 by omega,
    Nat.succ_descFactorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  ring

/-- Literal coefficient formula matching the existing bosonic polynomial
word formula, on every input, with no occupation-basis equivalence assumed. -/
theorem annihilateWord_coeff (n r : ℕ) (v : Fin r → α)
    (x : TensorHilbert (n + r) α) (w : Fin n → α) :
    annihilateWord n r v x w = wordNormalization n r * x (Fin.append w v) := by
  induction r with
  | zero =>
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      simp [Fin.append_elim0]
  | succ r ih =>
      rw [annihilateWord_succ, ih, annihilate_apply,
        ← Fin.append_snoc, Fin.snoc_init_self, wordNormalization_succ]
      push_cast
      ring

/-- The finite polynomial word sum is the actual normalized coefficient
contraction, not a map specified only by its kernel or norm. -/
theorem homogeneousTransverseOperator_coeff {κ : Type*} [Fintype κ]
    (n r : ℕ) (c : κ → ℂ) (v : κ → Fin r → α)
    (x : TensorHilbert (n + r) α) (w : Fin n → α) :
    homogeneousTransverseOperator n r c v x w =
      wordNormalization n r * ∑ k, c k * x (Fin.append w (v k)) := by
  simp only [homogeneousTransverseOperator, LinearMap.sum_apply, LinearMap.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, annihilateWord_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

end
end AdditiveDichotomyRebuild.PolynomialExcitationRecurrence
