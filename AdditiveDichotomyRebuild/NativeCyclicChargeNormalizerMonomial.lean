import AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

/-! Singleton algebras force one flip pattern, and placed charge-preserving
pair units force that pattern to be constant. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NumberConservingTower ProjectiveTower PauliSamplingCoordinates
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

def bitFlip (b : Bool) (x : Bit) : Bit := if b then flipBit x else x

@[simp] theorem bitFlip_self (b : Bool) (x : Bit) : bitFlip b (bitFlip b x) = x := by
  cases b <;> simp [bitFlip]

def flipPattern {n : ℕ} (e : Fin n → Bool) : Equiv.Perm (Bits n) where
  toFun x i := bitFlip (e i) (x i)
  invFun x i := bitFlip (e i) (x i)
  left_inv x := by funext i; exact bitFlip_self (e i) (x i)
  right_inv x := by funext i; exact bitFlip_self (e i) (x i)

@[simp] theorem flipPattern_apply {n : ℕ} (e : Fin n → Bool) (x : Bits n) (i : Fin n) :
    flipPattern e x i = bitFlip (e i) (x i) := rfl

def digitMatrix {n : ℕ} (i : Fin n) (d : Bit → ℂ) : QubitMatrix n :=
  Matrix.diagonal (fun x => d (x i))

private def digit (b : Bit) : ℂ := (b.val : ℂ)

private theorem bits_one_const (x : Bits 1) : (fun _ : Fin 1 => x 0) = x := by
  funext j
  fin_cases j
  rfl

private theorem charge_one (x : Bits 1) : charge x = (x 0).val := by
  unfold charge weight
  rw [Fin.sum_univ_one, Nat.mod_eq_of_lt (by have h := (x 0).isLt; omega)]

private theorem localDigit {n : ℕ} (i : Fin n) (d : Bit → ℂ) :
    BlockCharge (Set.range (oneWirePlacement i)) (digitMatrix i d) := by
  classical
  apply (blockCharge_range _ _).mpr
  refine ⟨Matrix.diagonal (fun u => d (u 0)), ?_, ?_⟩
  · intro y x hyx
    have hn : y ≠ x := fun he => hyx (congrArg charge he)
    simp [Matrix.diagonal, hn]
  · rw [place_diagonal]
    rfl

private theorem localDigit_iff {n : ℕ} (i : Fin n) (A : QubitMatrix n) :
    BlockCharge (Set.range (oneWirePlacement i)) A → ∃ d : Bit → ℂ, A = digitMatrix i d := by
  classical
  intro h
  obtain ⟨U,hU,rfl⟩ := (blockCharge_range _ _).mp h
  let d : Bit → ℂ := fun b => U (fun _ => b) (fun _ => b)
  have he : U = Matrix.diagonal (fun x => d (x 0)) := by
    ext x y
    by_cases hxy : x = y
    · subst y
      rw [Matrix.diagonal_apply_eq]
      simp only [d,bits_one_const]
    · have hq : charge x ≠ charge y := by
        intro hq
        rw [charge_one, charge_one] at hq
        exact hxy (by rw [← bits_one_const x, ← bits_one_const y, Fin.ext hq])
      rw [hU x y hq, Matrix.diagonal_apply_ne _ hxy]
  refine ⟨d, ?_⟩
  rw [he, place_diagonal]
  rfl

private theorem digitMatrix_idempotent {n : ℕ} (i : Fin n) :
    digitMatrix i digit * digitMatrix i digit = digitMatrix i digit := by
  classical
  unfold digitMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  have hg (b : Bit) : digit b * digit b = digit b := by fin_cases b <;> norm_num [digit]
  exact hg (x i)

private theorem digitMatrix_constant {n : ℕ} (i : Fin n) (d : Bit → ℂ)
    (h : d 0 = d 1) : digitMatrix i d = d 0 • 1 := by
  classical
  have hd (b : Bit) : d b = d 0 := by fin_cases b <;> simp_all
  ext x y
  by_cases he : x = y <;> simp [digitMatrix, Matrix.diagonal, he, hd]

private theorem digitMatrix_not_constant {n : ℕ} (i : Fin n) (c : ℂ) :
    digitMatrix i digit ≠ c • 1 := by
  classical
  intro h
  have h0 := congrFun (congrFun h (vacuum n)) (vacuum n)
  have h1 := congrFun (congrFun h (oneHot i)) (oneHot i)
  simp [digitMatrix, digit, vacuum] at h0
  simp [digitMatrix, digit, oneHot, ← h0] at h1

private theorem digit_conjugation_support {n : ℕ} {C : QubitMatrix n} (hC : IsUnitary C)
    (i : Fin n) (h : BlockCharge (Set.range (oneWirePlacement i))
      (C * digitMatrix i digit * C.conjTranspose)) :
    ∃ b : Bool, ∀ x y, C y x ≠ 0 → y i = bitFlip b (x i) := by
  classical
  obtain ⟨d, hd⟩ := localDigit_iff i _ h
  let P := digitMatrix i digit
  let Q := digitMatrix i d
  change C * P * C.conjTranspose = Q at hd
  have hQ : Q * Q = Q := by
    calc
      _ = C * P * (C.conjTranspose * C) * P * C.conjTranspose := by
        simp only [← hd, mul_assoc]
      _ = C * (P * P) * C.conjTranspose := by rw [hC.1]; simp only [mul_one, mul_assoc]
      _ = _ := by rw [digitMatrix_idempotent i, hd]
  have h01 (b : Bit) : d b = 0 ∨ d b = 1 := by
    let x : Bits n := fun _ => b
    have he := congrFun (congrFun hQ x) x
    change ((digitMatrix i d) * (digitMatrix i d)) x x = (digitMatrix i d) x x at he
    simp only [digitMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, x] at he
    have hzero : d b * (d b - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    exact (mul_eq_zero.mp hzero).imp_right (sub_eq_zero.mp)
  have hne : d 0 ≠ d 1 := by
    intro hsame
    have hq : Q = d 0 • 1 := digitMatrix_constant i d hsame
    apply digitMatrix_not_constant i (d 0)
    calc
      P = (C.conjTranspose * C) * P * (C.conjTranspose * C) := by rw [hC.1, one_mul, mul_one]
      _ = C.conjTranspose * Q * C := by simp only [← hd, mul_assoc]
      _ = d 0 • 1 := by rw [hq, Matrix.mul_smul, Matrix.smul_mul, mul_one, hC.1]
  have hinter : C * P = Q * C := by
    rw [← hd, mul_assoc (C*P), hC.1, mul_one]
  have hcoeff (x y : Bits n) (hxy : C y x ≠ 0) : d (y i) = digit (x i) := by
    have he := congrFun (congrFun hinter y) x
    change (C * Matrix.diagonal (fun w : Bits n => digit (w i))) y x =
      (Matrix.diagonal (fun w : Bits n => d (w i)) * C) y x at he
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    exact (mul_left_cancel₀ hxy (he.trans (mul_comm _ _))).symm
  rcases h01 0 with h₀ | h₀ <;> rcases h01 1 with h₁ | h₁
  · exact False.elim (hne (h₀.trans h₁.symm))
  · refine ⟨false, fun x y hxy => ?_⟩
    have he := hcoeff x y hxy
    generalize (x i) = a at he ⊢
    generalize (y i) = b at he ⊢
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [digit, h₀, h₁] at he
  · refine ⟨true, fun x y hxy => ?_⟩
    have he := hcoeff x y hxy
    generalize (x i) = a at he ⊢
    generalize (y i) = b at he ⊢
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [digit, h₀, h₁] at he
  · exact False.elim (hne (h₀.trans h₁.symm))

private theorem range_placement_finset {n r : ℕ} (p : Placement r n) :
    ((Finset.univ.map p : Finset (Fin n)) : Set (Fin n)) = Set.range p := by
  ext i
  simp

theorem preserves_small_placement {n k : ℕ} {C : QubitMatrix n} (hk : k < n)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose))
    {r : ℕ} (hr : r ≤ k) (p : Placement r n) (A : QubitMatrix n)
    (hA : BlockCharge (Set.range p) A) :
    BlockCharge (Set.range p) (C*A*C.conjTranspose) := by
  rw [← range_placement_finset p] at hA ⊢
  exact preserves_smaller hk h _ (by simpa) hA

/-- The singleton charge algebras force (C) to be a pointwise bit flip
followed, on each input string, by a unit-modulus coefficient. -/
theorem flipPattern_of_blockCharge {n k : ℕ} {C : QubitMatrix n} (hC : IsUnitary C)
    (hk₁ : 1 ≤ k) (hk : k < n)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose)) :
    ∃ e : Fin n → Bool, ∃ f : Bits n → ℂ, (∀ x, ‖f x‖ = 1) ∧
      C = permutationMatrix (flipPattern e) * Matrix.diagonal f := by
  classical
  have hlocal (i : Fin n) := digit_conjugation_support hC i
    (preserves_small_placement hk h hk₁ (oneWirePlacement i) _ (localDigit i digit))
  choose e he using hlocal
  let f : Bits n → ℂ := fun x => C (flipPattern e x) x
  have hzero (y x : Bits n) (hne : y ≠ flipPattern e x) : C y x = 0 := by
    by_contra hn
    apply hne
    funext i
    exact he i x y hn
  refine ⟨e,f, ?_, ?_⟩
  · intro x
    have hc := congrFun (congrFun hC.1 x) x
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipPattern e x)] at hc
    · simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hc
      change (starRingEnd ℂ) (f x) * f x = 1 at hc
      rw [Complex.conj_mul'] at hc
      have hn : ‖f x‖ ^ (2 : ℕ) = 1 := by exact_mod_cast hc
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 2 ≠ 0)).mp hn
    · intro y _ hy
      rw [hzero y x hy, mul_zero]
    · simp
  · ext y x
    rw [Matrix.mul_diagonal]
    by_cases heq : y = flipPattern e x
    · subst y
      simp [permutationMatrix, f]
    · simp [permutationMatrix, heq, hzero y x heq]

private theorem flipped_agreeOff {n r : ℕ} (e : Fin n → Bool) {p : Placement r n}
    {x y : Bits n} (h : AgreeOff p y x) : AgreeOff p (flipPattern e y) (flipPattern e x) := by
  intro w hw
  simp [h w hw]

private theorem flip_conj_entry {n : ℕ} (e : Fin n → Bool) (f : Bits n → ℂ)
    {C A : QubitMatrix n} (hC : C = permutationMatrix (flipPattern e) * Matrix.diagonal f)
    (y x : Bits n) :
    (C * A * C.conjTranspose) (flipPattern e y) (flipPattern e x) =
      f y * A y x * star (f x) := by
  classical
  have he : (Matrix.diagonal f).conjTranspose = Matrix.diagonal (fun z => star (f z)) := by
    ext a b
    by_cases h : a = b
    · subst b; simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, h, Ne.symm h]
  let σ := flipPattern e
  have hfact : C * A * C.conjTranspose =
      permutationMatrix σ * ((Matrix.diagonal f * A) * Matrix.diagonal (fun z => star (f z))) *
        permutationMatrix σ⁻¹ := by
    rw [hC, Matrix.conjTranspose_mul, permutationMatrix_conjTranspose, he]
    simp only [σ, mul_assoc]
  rw [hfact, permutationMatrix_right_apply, permutationMatrix_left_apply]
  change (((Matrix.diagonal f * A) * Matrix.diagonal (fun z => star (f z))) (σ.symm (σ y))
    (σ.symm (σ x))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem spectatorRatios_of_flipPattern {n k : ℕ} (hk₃ : 3 ≤ k) (hk : k < n)
    {C : QubitMatrix n} {e : Fin n → Bool} {f : Bits n → ℂ}
    (hf : ∀ x, ‖f x‖ = 1) (he : C = permutationMatrix (flipPattern e) * Matrix.diagonal f)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose)) :
    SpectatorRatios f := by
  classical
  intro r hr p u v huv x y
  let E : QubitMatrix r := Matrix.single u v 1
  have hE : BlockCharge (Set.range p) (place p E) :=
    (blockCharge_range p _).mpr ⟨E, preservesCharge_single huv, rfl⟩
  obtain ⟨V,_,hV⟩ := (blockCharge_range p _).mp
    (preserves_small_placement hk h (hr.trans hk₃) p _ hE)
  let onPorts : Bits r → Bits r := fun w i => bitFlip (e (p i)) (w i)
  have hrst (z : Bits n) (w : Bits r) :
      restrict p (flipPattern e (fillPlacement p z w)) = onPorts w := by
    funext i
    change bitFlip (e (p i)) (restrict p (fillPlacement p z w) i) = _
    rw [restrict_fillPlacement]
  have entry (z : Bits n) :
      f (fillPlacement p z u) / f (fillPlacement p z v) = V (onPorts u) (onPorts v) := by
    have hoff := (fillPlacement_agreeOff p z u).trans (fillPlacement_agreeOff p z v).symm
    have h0 : place p E (fillPlacement p z u) (fillPlacement p z v) = 1 := by
      simp only [place, ite_eq_left hoff, restrict_fillPlacement, E, Matrix.single_apply_same]
    rw [div_eq_mul_inv, ← unitPhase_star_eq_inv (hf _), ← mul_one (f (fillPlacement p z u)),
      ← h0, ← flip_conj_entry e f he, ← hV, place, ite_eq_left (flipped_agreeOff e hoff), hrst, hrst]
  exact (entry x).trans (entry y).symm

theorem flipPattern_constant {n k : ℕ} (hk₂ : 2 ≤ k) (hk : k < n)
    {C : QubitMatrix n} {e : Fin n → Bool} {f : Bits n → ℂ}
    (hf : ∀ x, ‖f x‖ = 1) (he : C = permutationMatrix (flipPattern e) * Matrix.diagonal f)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose)) :
    ∃ b : Bool, e = fun _ => b := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨e i₀, ?_⟩
  funext i
  by_contra hi
  have hij : i ≠ i₀ := fun he => hi (he ▸ rfl)
  let p := pairPorts i i₀ hij
  let u : Bits 2 := oneHot 0
  let v : Bits 2 := oneHot 1
  have hq : charge u = charge v := by decide
  let E : QubitMatrix 2 := Matrix.single u v 1
  let z := vacuum n
  let x := fillPlacement p z v
  let y := fillPlacement p z u
  have hoff : AgreeOff p y x :=
    (fillPlacement_agreeOff p z u).trans (fillPlacement_agreeOff p z v).symm
  have hE : BlockCharge (Set.range p) (place p E) :=
    (blockCharge_range p _).mpr ⟨E, preservesCharge_single hq, rfl⟩
  have hcharge : charge (flipPattern e y) ≠ charge (flipPattern e x) := by
    have hrst (w : Bits 2) :
        restrict p (flipPattern e (fillPlacement p z w)) =
          (fun j => bitFlip (e (p j)) (w j) : Bits 2) := by
      funext j
      change bitFlip (e (p j)) (restrict p (fillPlacement p z w) j) = _
      rw [restrict_fillPlacement]
    intro hsame
    have hlocal := (charge_eq_iff_restrict (flipped_agreeOff e hoff)).mp hsame
    change charge (restrict p (flipPattern e (fillPlacement p z u))) =
      charge (restrict p (flipPattern e (fillPlacement p z v))) at hlocal
    rw [hrst, hrst] at hlocal
    simp only [charge, weight, Fin.sum_univ_two, p, pairPorts_zero, pairPorts_one] at hlocal
    cases hiL : e i <;> cases hiR : e i₀ <;>
      first | exact hi (hiL.trans hiR.symm)
            | norm_num [u, v, oneHot, bitFlip, flipBit, hiL, hiR] at hlocal
  have h0 : place p E y x = 1 := by
    simp only [place, ite_eq_left hoff, y, x, restrict_fillPlacement, E, Matrix.single_apply_same]
  have hc := (preserves_small_placement hk h hk₂ p _ hE).2 _ _ hcharge
  rw [flip_conj_entry e f he, h0, mul_one, unitPhase_star_eq_inv (hf x)] at hc
  have hn (w : Bits n) : f w ≠ 0 := fun he => by simpa [he] using hf w
  exact (mul_ne_zero (hn y) (inv_ne_zero (hn x))) hc

def unaryPhase (b : Bool) (z : ℂ) : UnaryMatrix :=
  fun y x => if y = bitFlip b x then z ^ x.val else 0

theorem unaryPhase_unitary (b : Bool) (z : ℂ) (hz : ‖z‖ = 1) :
    IsUnitary (unaryPhase b z) := by
  classical
  have hl : (starRingEnd ℂ) z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  have hr : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm, hl]
  constructor <;> ext x y <;> fin_cases x <;> fin_cases y <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, unaryPhase, bitFlip,
      flipBit, hl, hr]

def chargePhases {n : ℕ} (t : Fin 3 → ℂ) : QubitMatrix n :=
  Matrix.diagonal (fun x => t ⟨charge x, Nat.mod_lt _ (by decide)⟩)

theorem chargePhases_unitary {n : ℕ} (t : Fin 3 → ℂ) (ht : ∀ r, ‖t r‖ = 1) :
    IsUnitary (chargePhases (n := n) t) := by
  classical
  let f : Bits n → ℂ := fun x => t ⟨charge x, Nat.mod_lt _ (by decide)⟩
  have hf (x : Bits n) : ‖f x‖ = 1 := ht _
  change IsUnitary (Matrix.diagonal f)
  constructor <;> rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  · funext x
    change (starRingEnd ℂ) (f x) * f x = 1
    rw [Complex.conj_mul', hf]
    norm_num
  · funext x
    change f x * (starRingEnd ℂ) (f x) = 1
    rw [Complex.mul_conj', hf]
    norm_num

theorem chargePhases_function {n : ℕ} (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (t : Fin 3 → ℂ) :
    ∃ F : ℂ → ℂ, chargePhases (n := n) t = Matrix.diagonal (fun x => F (ω ^ weight x)) := by
  classical
  have hpow (a b : ℕ) : ω ^ a = ω ^ b ↔ a % 3 = b % 3 := by
    rw [(hω.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq, ← hω.eq_orderOf]
    rfl
  let eigen : Fin 3 → ℂ := fun a => ω ^ a.val
  have hinj : Function.Injective eigen := by
    intro a b h
    have he := (hpow a.val b.val).mp h
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using he)
  refine ⟨Function.extend eigen t (fun _ => 1), ?_⟩
  unfold chargePhases
  congr 1
  funext x
  let a : Fin 3 := ⟨charge x, Nat.mod_lt _ (by decide)⟩
  change t a = Function.extend eigen t (fun _ => 1) (ω ^ weight x)
  have he : eigen a = ω ^ weight x := by
    change ω ^ charge x = ω ^ weight x
    apply (hpow _ _).mpr
    change (weight x % 3) % 3 = weight x % 3
    exact Nat.mod_mod _ _
  rw [← he, hinj.extend_apply]

theorem chargePhases_commutes {n : ℕ} (t : Fin 3 → ℂ) {A : QubitMatrix n}
    (hA : PreservesCharge A) : A * chargePhases t = chargePhases t * A := by
  classical
  ext y x
  unfold chargePhases
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : charge y = charge x
  · have hidx : (⟨charge y, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨charge x, Nat.mod_lt _ (by decide)⟩ := Fin.ext he
    rw [hidx, mul_comm]
  · simp [hA y x he]

private theorem tensor_unaryPhase {n : ℕ} (b : Bool) (z : Fin n → ℂ) :
    tensor (fun i => unaryPhase b (z i)) =
      permutationMatrix (flipPattern (fun _ => b)) * Matrix.diagonal (unaryProduct z) := by
  classical
  ext y x
  rw [Matrix.mul_diagonal]
  by_cases h : y = flipPattern (fun _ => b) x
  · subst y
    simp [tensor, unaryPhase, unaryProduct, permutationMatrix]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ bitFlip b (x i) := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    have hz : unaryPhase b (z i) (y i) (x i) = 0 := by simp [unaryPhase, hi]
    unfold tensor
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [permutationMatrix, h]

/-- The full charge-net normalizer in the unary (D\)-eigenbasis, with one
common decision to preserve or exchange the two unary eigenspaces. -/
theorem chargeNetNormalizer {n k : ℕ} {C : QubitMatrix n} (hC : IsUnitary C)
    (hk₃ : 3 ≤ k) (hk : k < n)
    (h : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (C*A*C.conjTranspose)) :
    ∃ b : Bool, ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧
      ∃ t : Fin 3 → ℂ, (∀ r, ‖t r‖ = 1) ∧
        C = tensor (fun i => unaryPhase b (z i)) * chargePhases t := by
  obtain ⟨e,f,hf,he⟩ := flipPattern_of_blockCharge hC (by omega) hk h
  obtain ⟨b,rfl⟩ := flipPattern_constant (by omega) hk hf he h
  obtain ⟨z,hz,t,ht,hform⟩ := factor_spectatorRatios (by omega) hf
    (spectatorRatios_of_flipPattern hk₃ hk hf he h)
  refine ⟨b,z,hz,t,ht,?_⟩
  rw [he, tensor_unaryPhase, mul_assoc, chargePhases, Matrix.diagonal_mul_diagonal]
  congr 2
  exact funext hform

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
