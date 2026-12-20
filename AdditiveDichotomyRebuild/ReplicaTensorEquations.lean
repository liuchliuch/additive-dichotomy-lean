import AdditiveDichotomyRebuild.LiteralTensorCoordinates
import AdditiveDichotomyRebuild.ProjectiveTower

/-!
# Replica tensor equations and width groups

The alphabet at one site is `Bits t`. Exchanging the site and replica indices
identifies the two coordinate orders. In these coordinates we describe
replicated gates, ordered placements and physical wire permutations entrywise.

A one-site matrix satisfies `NativeTensorEquations` exactly when its
homogeneous tensor powers commute with the replicated width group at every
width. This equivalence allows singular matrices, including zero, and
requires no positivity assumption.
-/

namespace AdditiveDichotomyRebuild.ReplicaTensorEquations

open GateSemantics ProjectiveTower HomogeneousRayReflection
open TensorMonomialReflection TensorFrameReflection
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ## Actual coordinate transpose and repeated matrices -/

/-- There are `n` physical sites, each carrying `t` replica bits. -/
abbrev SiteBits (n t : ℕ) := Fin n → Bits t
abbrev SiteMatrix (n t : ℕ) := Matrix (SiteBits n t) (SiteBits n t) ℂ
abbrev ReplicaBits (n t : ℕ) := Fin t → Bits n
abbrev LocalMatrix (t : ℕ) := QubitMatrix t

/-- This is the concrete site/replica regrouping, not a representation oracle. -/
def siteReplicaEquiv (n t : ℕ) : SiteBits n t ≃ ReplicaBits n t where
  toFun x := fun a i => x i a
  invFun x := fun i a => x a i
  left_inv x := rfl
  right_inv x := rfl

@[simp] theorem siteReplicaEquiv_apply (n t : ℕ) (x : SiteBits n t)
    (a : Fin t) (i : Fin n) : siteReplicaEquiv n t x a i = x i a := rfl

@[simp] theorem siteReplicaEquiv_symm_apply (n t : ℕ) (x : ReplicaBits n t)
    (i : Fin n) (a : Fin t) : (siteReplicaEquiv n t).symm x i a = x a i := rfl

theorem matrixTensorPower_mul {ι κ μ : Type*} [Fintype κ]
    (U : Matrix ι κ ℂ) (V : Matrix κ μ ℂ) (t : ℕ) :
    matrixTensorPower (U * V) t = matrixTensorPower U t * matrixTensorPower V t := by
  classical
  ext y x
  calc
    matrixTensorPower (U * V) t y x =
        ∏ a : Fin t, ∑ z : κ, U (y a) z * V z (x a) := rfl
    _ = ∑ z : Fin t → κ, ∏ a : Fin t, U (y a) (z a) * V (z a) (x a) := by
      rw [Fintype.prod_sum]
    _ = (matrixTensorPower U t * matrixTensorPower V t) y x := by
      simp only [Matrix.mul_apply, matrixTensorPower, Finset.prod_mul_distrib]

@[simp] theorem matrixTensorPower_one {ι : Type*} [DecidableEq ι] (t : ℕ) :
    matrixTensorPower (1 : Matrix ι ι ℂ) t = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp [matrixTensorPower, Matrix.one_apply]
  · obtain ⟨a, ha⟩ : ∃ a, y a ≠ x a := by
      by_contra hn
      apply h
      funext a
      by_contra ha
      exact hn ⟨a, ha⟩
    simp only [matrixTensorPower, Matrix.one_apply, if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

/-- `U` acts independently on every replica, then both endpoints are
regrouped by physical site. This is the manuscript's `W_U`. -/
def replicated {n : ℕ} (t : ℕ) (U : QubitMatrix n) : SiteMatrix n t :=
  reindex (siteReplicaEquiv n t) (siteReplicaEquiv n t) (matrixTensorPower U t)

@[simp] theorem replicated_apply {n : ℕ} (t : ℕ) (U : QubitMatrix n)
    (y x : SiteBits n t) :
    replicated t U y x = ∏ a : Fin t, U (fun i => y i a) (fun i => x i a) := rfl

@[simp] theorem replicated_one (n t : ℕ) : replicated t (1 : QubitMatrix n) = 1 := by
  unfold replicated
  rw [matrixTensorPower_one, reindex_one]

theorem replicated_mul {n : ℕ} (t : ℕ) (U V : QubitMatrix n) :
    replicated t (U * V) = replicated t U * replicated t V := by
  unfold replicated
  rw [matrixTensorPower_mul]
  exact reindex_mul _ _ _ _ _

@[simp] theorem replicated_conjTranspose {n : ℕ} (t : ℕ) (U : QubitMatrix n) :
    replicated t U.conjTranspose = (replicated t U).conjTranspose := by
  ext y x
  simp [replicated_apply, Matrix.conjTranspose_apply]

theorem replicated_isUnitary {n : ℕ} (t : ℕ) {U : QubitMatrix n} (hU : IsUnitary U) :
    IsUnitary (replicated t U) := by
  constructor
  · rw [← replicated_conjTranspose, ← replicated_mul, hU.1, replicated_one]
  · rw [← replicated_conjTranspose, ← replicated_mul, hU.2, replicated_one]

def replicatedHom (n t : ℕ) : QubitMatrix n →* SiteMatrix n t where
  toFun := replicated t
  map_one' := replicated_one n t
  map_mul' := replicated_mul t

/-- Matrix units are mapped by the proved multiplication/identity laws. -/
def replicatedUnitHom (n t : ℕ) : AmbientGroup n →* (SiteMatrix n t)ˣ :=
  Units.map (replicatedHom n t)

@[simp] theorem replicatedUnitHom_val {n t : ℕ} (u : AmbientGroup n) :
    (replicatedUnitHom n t u : SiteMatrix n t) = replicated t (u : QubitMatrix n) := rfl

/-- The unknown matrix may be zero, singular, non-Hermitian, or nonpositive. -/
def homogeneous {t : ℕ} (A : LocalMatrix t) (n : ℕ) : SiteMatrix n t :=
  matrixTensorPower A n

@[simp] theorem homogeneous_apply {t : ℕ} (A : LocalMatrix t) (n : ℕ)
    (y x : SiteBits n t) : homogeneous A n y x = ∏ i : Fin n, A (y i) (x i) := rfl

theorem homogeneous_smul {t : ℕ} (z : ℂ) (A : LocalMatrix t) (n : ℕ) :
    homogeneous (z • A) n = (z ^ n) • homogeneous A n :=
  matrixTensorPower_smul z A n

@[simp] theorem homogeneous_zero_width {t : ℕ} (A : LocalMatrix t) :
    homogeneous A 0 = 1 := by
  classical
  ext y x
  have h : y = x := Subsingleton.elim _ _
  simp [homogeneous, matrixTensorPower, Matrix.one_apply, h]

@[simp] theorem homogeneous_zero_succ (t n : ℕ) :
    homogeneous (0 : LocalMatrix t) (n + 1) = 0 := by
  ext y x
  simp [homogeneous, matrixTensorPower, Fin.prod_univ_succ]

theorem homogeneous_ne_zero {t : ℕ} {A : LocalMatrix t} (hA : A ≠ 0) (n : ℕ) :
    homogeneous A n ≠ 0 := by
  classical
  obtain ⟨y, x, hentry⟩ : ∃ y x, A y x ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hA (Matrix.ext hn)
  intro hz
  have he := congrArg (fun M : SiteMatrix n t => M (fun _ => y) (fun _ => x)) hz
  have hp : A y x ^ n = 0 := by simpa [homogeneous, matrixTensorPower] using he
  exact pow_ne_zero n hentry hp

/-! ## An ordered placement with a general finite one-site alphabet -/

def siteRestrict {r n t : ℕ} (p : Placement r n) (x : SiteBits n t) : SiteBits r t :=
  fun i => x (p i)

def SiteAgreeOff {r n t : ℕ} (p : Placement r n) (y x : SiteBits n t) : Prop :=
  ∀ w, w ∉ Set.range p → y w = x w

def sitePlace {r n t : ℕ} (p : Placement r n) (W : SiteMatrix r t) : SiteMatrix n t := by
  classical
  exact fun y x => if SiteAgreeOff p y x then W (siteRestrict p y) (siteRestrict p x) else 0

theorem siteAgreeOff_iff_replicas {r n t : ℕ} (p : Placement r n)
    (y x : SiteBits n t) :
    SiteAgreeOff p y x ↔ ∀ a : Fin t,
      AgreeOff p (siteReplicaEquiv n t y a) (siteReplicaEquiv n t x a) := by
  constructor
  · intro h a w hw
    exact congrFun (h w hw) a
  · intro h w hw
    funext a
    exact h a w hw

/-- Replicating a literal ordered qubit placement is exactly placing its
replicated local matrix on the same ordered sites. Unused-site deltas are
proved by the entrywise product; even `t = 0` is included. -/
theorem replicated_place {r n t : ℕ} (p : Placement r n) (U : QubitMatrix r) :
    replicated t (place p U) = sitePlace p (replicated t U) := by
  classical
  ext y x
  by_cases h : SiteAgreeOff p y x
  · have ha := (siteAgreeOff_iff_replicas p y x).mp h
    change (∏ a : Fin t, if AgreeOff p (siteReplicaEquiv n t y a)
      (siteReplicaEquiv n t x a) then _ else 0) = _
    simp only [ha, ite_true]
    simp only [sitePlace, ite_eq_left h, replicated_apply]
    rfl
  · have hn : ¬ ∀ a : Fin t,
        AgreeOff p (siteReplicaEquiv n t y a) (siteReplicaEquiv n t x a) :=
      fun ha => h ((siteAgreeOff_iff_replicas p y x).mpr ha)
    obtain ⟨a, ha⟩ := not_forall.mp hn
    rw [replicated_apply]
    have hz : (∏ a : Fin t, place p U (fun i => y i a) (fun i => x i a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (place_apply_of_disagree p U ha)
    rw [hz]
    simp [sitePlace, h]

/-- The untouched sites retain their actual physical labels. -/
abbrev OffSite {r n : ℕ} (p : Placement r n) := {w : Fin n // w ∉ Set.range p}

noncomputable instance offSiteFintype {r n : ℕ} (p : Placement r n) : Fintype (OffSite p) :=
  Fintype.ofFinite _

def siteFill {r n t : ℕ} (p : Placement r n)
    (u : SiteBits r t) (v : OffSite p → Bits t) : SiteBits n t := by
  classical
  exact fun w => if h : w ∈ Set.range p then u (Classical.choose h) else v ⟨w, h⟩

@[simp] theorem siteFill_port {r n t : ℕ} (p : Placement r n)
    (u : SiteBits r t) (v : OffSite p → Bits t) (i : Fin r) :
    siteFill p u v (p i) = u i := by
  classical
  have hi : p i ∈ Set.range p := ⟨i, rfl⟩
  have hc : Classical.choose hi = i := p.injective (Classical.choose_spec hi)
  simp only [siteFill, dif_pos hi, hc]

@[simp] theorem siteFill_off {r n t : ℕ} (p : Placement r n)
    (u : SiteBits r t) (v : OffSite p → Bits t) (w : OffSite p) :
    siteFill p u v w.val = v w := by
  classical
  simp [siteFill, w.property]

/-- Explicit decomposition into ordered native ports and their complement. -/
def placementSplit {r n t : ℕ} (p : Placement r n) :
    SiteBits n t ≃ SiteBits r t × (OffSite p → Bits t) where
  toFun x := (siteRestrict p x, fun w => x w.val)
  invFun x := siteFill p x.1 x.2
  left_inv x := by
    classical
    funext w
    by_cases h : w ∈ Set.range p
    · obtain ⟨i, rfl⟩ := h
      exact siteFill_port p _ _ i
    · simp [siteFill, h]
  right_inv x := by
    apply Prod.ext
    · funext i
      exact siteFill_port p _ _ i
    · funext w
      exact siteFill_off p _ _ w

theorem siteAgreeOff_iff_split {r n t : ℕ} (p : Placement r n)
    (y x : SiteBits n t) :
    SiteAgreeOff p y x ↔ (placementSplit p y).2 = (placementSplit p x).2 := by
  constructor
  · intro h
    funext w
    exact h w.val w.property
  · intro h w hw
    exact congrFun h ⟨w, hw⟩

/-- A bijection of actual site labels, retaining the order of native ports. -/
def portComplementEquiv {r n : ℕ} (p : Placement r n) : Fin r ⊕ OffSite p ≃ Fin n :=
  Equiv.ofBijective (Sum.elim p Subtype.val) (by
    classical
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (p.injective h)
        | inr w => exact False.elim (w.property ⟨i, h⟩)
      | inr w =>
        cases b with
        | inl i => exact False.elim (w.property ⟨i, h.symm⟩)
        | inr v => exact congrArg Sum.inr (Subtype.ext h)
    · intro w
      by_cases h : w ∈ Set.range p
      · obtain ⟨i, hi⟩ := h
        exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr ⟨w, h⟩, rfl⟩)

theorem product_ports_complement {r n : ℕ} (p : Placement r n) (f : Fin n → ℂ) :
    (∏ w : Fin n, f w) = (∏ i : Fin r, f (p i)) * ∏ w : OffSite p, f w.val := by
  classical
  calc
    (∏ w : Fin n, f w) = ∏ a : Fin r ⊕ OffSite p, f (portComplementEquiv p a) :=
      (prod_equiv (portComplementEquiv p) f).symm
    _ = (∏ i : Fin r, f (p i)) * ∏ w : OffSite p, f w.val := by
      simp only [Fintype.prod_sum_type]
      rfl

/-! ## Concrete two-factor multiplication and placement commutation -/

def pairTensor {α β : Type*} (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ := fun y x => U y.1 x.1 * V y.2 x.2

theorem pairTensor_mul {α β : Type*} [Fintype α] [Fintype β]
    (U U' : Matrix α α ℂ) (V V' : Matrix β β ℂ) :
    pairTensor (U * U') (V * V') = pairTensor U V * pairTensor U' V' := by
  classical
  ext y x
  simp only [pairTensor, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem pairTensor_commute {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W H : Matrix α α ℂ) (K : Matrix β β ℂ) (h : W * H = H * W) :
    pairTensor W (1 : Matrix β β ℂ) * pairTensor H K =
      pairTensor H K * pairTensor W 1 := by
  rw [← pairTensor_mul, ← pairTensor_mul, one_mul, mul_one, h]

def complementTensor {r n t : ℕ} (p : Placement r n) (A : LocalMatrix t) :
    Matrix (OffSite p → Bits t) (OffSite p → Bits t) ℂ :=
  fun y x => ∏ w : OffSite p, A (y w) (x w)

theorem homogeneous_split {r n t : ℕ} (p : Placement r n) (A : LocalMatrix t) :
    homogeneous A n = reindex (placementSplit p) (placementSplit p)
      (pairTensor (homogeneous A r) (complementTensor p A)) := by
  ext y x
  exact product_ports_complement p (fun w => A (y w) (x w))

theorem sitePlace_split {r n t : ℕ} (p : Placement r n) (W : SiteMatrix r t) :
    sitePlace p W = reindex (placementSplit p) (placementSplit p)
      (pairTensor W (1 : Matrix (OffSite p → Bits t) (OffSite p → Bits t) ℂ)) := by
  classical
  ext y x
  change (if SiteAgreeOff p y x then W (siteRestrict p y) (siteRestrict p x) else 0) =
    W (siteRestrict p y) (siteRestrict p x) *
      (if (placementSplit p y).2 = (placementSplit p x).2 then 1 else 0)
  by_cases h : SiteAgreeOff p y x
  · have he := (siteAgreeOff_iff_split p y x).mp h
    rw [if_pos h, if_pos he, mul_one]
  · have he : (placementSplit p y).2 ≠ (placementSplit p x).2 :=
      fun he => h ((siteAgreeOff_iff_split p y x).mpr he)
    rw [if_neg h, if_neg he, mul_zero]

/-- The local equation extends to every ordered placement by a proved
two-factor decomposition. No cancellation of `A` or its complement is used. -/
theorem sitePlace_commutes_homogeneous {r n t : ℕ}
    (p : Placement r n) (W : SiteMatrix r t) (A : LocalMatrix t)
    (h : W * homogeneous A r = homogeneous A r * W) :
    sitePlace p W * homogeneous A n = homogeneous A n * sitePlace p W := by
  rw [sitePlace_split, homogeneous_split p A, ← reindex_mul, ← reindex_mul]
  exact congrArg (reindex (placementSplit p) (placementSplit p))
    (pairTensor_commute W (homogeneous A r) (complementTensor p A) h)

theorem replicated_placement_commutes {r n t : ℕ} (p : Placement r n)
    (U : QubitMatrix r) (A : LocalMatrix t)
    (h : replicated t U * homogeneous A r = homogeneous A r * replicated t U) :
    replicated t (place p U) * homogeneous A n =
      homogeneous A n * replicated t (place p U) := by
  rw [replicated_place]
  exact sitePlace_commutes_homogeneous p (replicated t U) A h

/-! ## Physical wire permutations, not arbitrary basis permutations -/

def siteWireAction {n t : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (SiteBits n t) where
  toFun x := fun i => x (σ.symm i)
  invFun x := fun i => x (σ i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def basisPermutation {α : Type*} (e : Equiv.Perm α) : Matrix α α ℂ := by
  classical
  exact fun y x => if y = e x then 1 else 0

theorem basisPermutation_left {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (M : Matrix α α ℂ) (y x : α) :
    (basisPermutation e * M) y x = M (e.symm y) x := by
  classical
  have he (z : α) : y = e z ↔ z = e.symm y := by
    constructor
    · intro h
      simpa using (congrArg e.symm h).symm
    · intro h
      simpa using (congrArg e h).symm
  simp only [Matrix.mul_apply, basisPermutation]
  simp_rw [he]
  simp

theorem basisPermutation_right {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (M : Matrix α α ℂ) (y x : α) :
    (M * basisPermutation e) y x = M y (e x) := by
  classical
  simp [Matrix.mul_apply, basisPermutation, mul_ite]

theorem replicated_physicalPermutation {n t : ℕ} (σ : Equiv.Perm (Fin n)) :
    replicated t (physicalPermutation σ) = basisPermutation (siteWireAction (t := t) σ) := by
  classical
  ext y x
  by_cases h : y = siteWireAction σ x
  · have ha (a : Fin t) :
        (fun i => y i a) = wireAction σ (fun i => x i a) := by
      funext i
      exact congrFun (congrFun h i) a
    simp only [replicated_apply, physicalPermutation, permutationMatrix, ha, ite_true,
      Finset.prod_const_one, basisPermutation, ite_eq_left h]
  · obtain ⟨a, ha⟩ : ∃ a : Fin t,
        (fun i => y i a) ≠ wireAction σ (fun i => x i a) := by
      by_contra hn
      apply h
      funext i a
      have he : (fun j => y j a) = wireAction σ (fun j => x j a) := by
        by_contra he
        exact hn ⟨a, he⟩
      exact congrFun he i
    rw [replicated_apply]
    have hz : (∏ a : Fin t, physicalPermutation σ (fun i => y i a) (fun i => x i a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [physicalPermutation, permutationMatrix, ha])
    rw [hz]
    simp [basisPermutation, h]

/-- Physical permutations impose no extra equation on a homogeneous power. -/
theorem replicated_physicalPermutation_commutes {n t : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : LocalMatrix t) :
    replicated t (physicalPermutation σ) * homogeneous A n =
      homogeneous A n * replicated t (physicalPermutation σ) := by
  rw [replicated_physicalPermutation]
  ext y x
  rw [basisPermutation_left, basisPermutation_right]
  change (∏ i : Fin n, A (y (σ i)) (x i)) =
    ∏ i : Fin n, A (y i) (x (σ.symm i))
  simpa using prod_equiv σ (fun i => A (y i) (x (σ.symm i)))

/-! ## Finite coordinate equations and their actual polynomials -/

def localResidual {r t : ℕ} (U : QubitMatrix r) (A : LocalMatrix t) : SiteMatrix r t :=
  replicated t U * homogeneous A r - homogeneous A r * replicated t U

def NativeTensorEquations (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) : Prop :=
  ∀ g : Fin G.size, replicated t (G.matrix g) * homogeneous A (G.arity g) =
    homogeneous A (G.arity g) * replicated t (G.matrix g)

/-- Nonzero is a separate condition, not part of the matrix equations. -/
def TensorSolution (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) : Prop :=
  A ≠ 0 ∧ NativeTensorEquations G t A

/-- The equation set contains zero, even with zero-arity native gates;
the separate nonzero condition in `TensorSolution` is therefore essential. -/
theorem zero_satisfies_nativeTensorEquations (G : GateLibrary) (t : ℕ) :
    NativeTensorEquations G t (0 : LocalMatrix t) := by
  have aux (r : ℕ) (W : SiteMatrix r t) :
      W * homogeneous (0 : LocalMatrix t) r = homogeneous (0 : LocalMatrix t) r * W := by
    cases r with
    | zero => rw [homogeneous_zero_width, mul_one, one_mul]
    | succ n => rw [homogeneous_zero_succ, mul_zero, zero_mul]
  intro g
  exact aux (G.arity g) (replicated t (G.matrix g))

abbrev EquationIndex (G : GateLibrary) (t : ℕ) :=
  Σ g : Fin G.size, SiteBits (G.arity g) t × SiteBits (G.arity g) t

def tensorEquation (G : GateLibrary) (t : ℕ) (e : EquationIndex G t)
    (A : LocalMatrix t) : ℂ := localResidual (G.matrix e.1) A e.2.1 e.2.2

theorem nativeTensorEquations_iff_coordinates (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    NativeTensorEquations G t A ↔ ∀ e : EquationIndex G t, tensorEquation G t e A = 0 := by
  constructor
  · intro h e
    simp [tensorEquation, localResidual, h e.1]
  · intro h g
    apply sub_eq_zero.mp
    ext y x
    exact h ⟨g, y, x⟩

theorem localResidual_smul {r t : ℕ} (U : QubitMatrix r) (A : LocalMatrix t) (z : ℂ) :
    localResidual U (z • A) = (z ^ r) • localResidual U A := by
  unfold localResidual
  rw [homogeneous_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem tensorEquation_smul (G : GateLibrary) (t : ℕ) (e : EquationIndex G t)
    (A : LocalMatrix t) (z : ℂ) :
    tensorEquation G t e (z • A) = z ^ G.arity e.1 * tensorEquation G t e A := by
  simp only [tensorEquation, localResidual_smul, Matrix.smul_apply, smul_eq_mul]

abbrev EntryPolynomial (t : ℕ) := MvPolynomial (Bits t × Bits t) ℂ

def homogeneousEntryPolynomial {t : ℕ} (n : ℕ) (y x : SiteBits n t) : EntryPolynomial t :=
  ∏ i : Fin n, MvPolynomial.X (y i, x i)

/-- A literal finite multivariate polynomial, with native replicated entries
as coefficients and the entries of `A` as commuting variables. -/
def tensorEquationPolynomial (G : GateLibrary) (t : ℕ) (e : EquationIndex G t) :
    EntryPolynomial t :=
  (∑ z : SiteBits (G.arity e.1) t,
    MvPolynomial.C (replicated t (G.matrix e.1) e.2.1 z) *
      homogeneousEntryPolynomial (G.arity e.1) z e.2.2) -
  (∑ z : SiteBits (G.arity e.1) t,
    homogeneousEntryPolynomial (G.arity e.1) e.2.1 z *
      MvPolynomial.C (replicated t (G.matrix e.1) z e.2.2))

theorem eval_tensorEquationPolynomial (G : GateLibrary) (t : ℕ)
    (e : EquationIndex G t) (A : LocalMatrix t) :
    MvPolynomial.eval (fun b : Bits t × Bits t => A b.1 b.2)
      (tensorEquationPolynomial G t e) = tensorEquation G t e A := by
  simp [tensorEquationPolynomial, homogeneousEntryPolynomial, tensorEquation,
    localResidual, Matrix.mul_apply, homogeneous, matrixTensorPower]

theorem nativeTensorEquations_iff_polynomials (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    NativeTensorEquations G t A ↔ ∀ e : EquationIndex G t,
      MvPolynomial.eval (fun b : Bits t × Bits t => A b.1 b.2)
        (tensorEquationPolynomial G t e) = 0 := by
  simp only [eval_tensorEquationPolynomial]
  exact nativeTensorEquations_iff_coordinates G t A

/-! ## Closure under products and inverses without inverting the unknown -/

def matrixCommutingSubgroup {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℂ) : Subgroup (Matrix α α ℂ)ˣ where
  carrier := {u | (u : Matrix α α ℂ) * X = X * (u : Matrix α α ℂ)}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change ((u : Matrix α α ℂ) * (v : Matrix α α ℂ)) * X =
      X * ((u : Matrix α α ℂ) * (v : Matrix α α ℂ))
    calc
      _ = (u : Matrix α α ℂ) * ((v : Matrix α α ℂ) * X) := mul_assoc _ _ _
      _ = (u : Matrix α α ℂ) * (X * (v : Matrix α α ℂ)) := by rw [hv]
      _ = ((u : Matrix α α ℂ) * X) * (v : Matrix α α ℂ) := (mul_assoc _ _ _).symm
      _ = _ := by rw [hu, mul_assoc]
  inv_mem' := by
    intro u hu
    change ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ) * X =
      X * ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ)
    calc
      _ = ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ) *
          (X * (u : Matrix α α ℂ)) * ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ) := by
        simp [mul_assoc]
      _ = ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ) *
          ((u : Matrix α α ℂ) * X) * ((u⁻¹ : (Matrix α α ℂ)ˣ) : Matrix α α ℂ) := by
        rw [hu]
      _ = _ := by simp [← mul_assoc]

/-- The group is the image of the existing, literal permutation-augmented
`widthGroup`. It is not postulated as an independent replica group. -/
def replicatedWidthGroup (G : GateLibrary) (n t : ℕ) : Subgroup (SiteMatrix n t)ˣ :=
  (widthGroup G n).map (replicatedUnitHom n t)

def CommutesWithReplicatedWidthGroup (G : GateLibrary) (n t : ℕ) (X : SiteMatrix n t) : Prop :=
  ∀ u ∈ replicatedWidthGroup G n t, (u : SiteMatrix n t) * X = X * (u : SiteMatrix n t)

theorem commutesWithReplicatedWidthGroup_iff (G : GateLibrary) (n t : ℕ) (X : SiteMatrix n t) :
    CommutesWithReplicatedWidthGroup G n t X ↔
      ∀ u ∈ widthGroup G n, replicated t (u : QubitMatrix n) * X =
        X * replicated t (u : QubitMatrix n) := by
  constructor
  · intro h u hu
    exact h (replicatedUnitHom n t u) ⟨u, hu, rfl⟩
  · intro h u hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact h v hv

/-- A general generated-group bridge for any matrix, including singular
ones. Both native placements AND physical permutations appear as generators. -/
theorem commutesWithReplicatedWidthGroup_iff_generators (G : GateLibrary)
    (n t : ℕ) (X : SiteMatrix n t) :
    CommutesWithReplicatedWidthGroup G n t X ↔
      (∀ a : GateApplication G n, replicated t a.matrix * X = X * replicated t a.matrix) ∧
      (∀ σ : Equiv.Perm (Fin n),
        replicated t (physicalPermutation σ) * X = X * replicated t (physicalPermutation σ)) := by
  rw [commutesWithReplicatedWidthGroup_iff]
  constructor
  · intro h
    exact ⟨fun a => h (nativeGateUnit a) (nativeGateUnit_mem_widthGroup a),
      fun σ => h (physicalPermutationHom n σ) (physicalPermutation_mem_widthGroup G σ)⟩
  · rintro ⟨hnative, hperm⟩
    have hle : widthGroup G n ≤
        (matrixCommutingSubgroup X).comap (replicatedUnitHom n t) := by
      apply (Subgroup.closure_le _).mpr
      intro u hu
      rcases hu with ⟨a, rfl⟩ | ⟨σ, rfl⟩
      · exact hnative a
      · exact hperm σ
    intro u hu
    exact hle hu

/-- For a homogeneous matrix the permutation condition is derived, not
dropped from the definition of the width group. -/
theorem homogeneous_commutes_widthGroup_iff_placements (G : GateLibrary)
    (n t : ℕ) (A : LocalMatrix t) :
    CommutesWithReplicatedWidthGroup G n t (homogeneous A n) ↔
      ∀ a : GateApplication G n, replicated t a.matrix * homogeneous A n =
        homogeneous A n * replicated t a.matrix := by
  rw [commutesWithReplicatedWidthGroup_iff_generators]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, fun σ => replicated_physicalPermutation_commutes σ A⟩

theorem nativeTensorEquations_commutes_all_widths {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} (h : NativeTensorEquations G t A) (n : ℕ) :
    CommutesWithReplicatedWidthGroup G n t (homogeneous A n) := by
  apply (homogeneous_commutes_widthGroup_iff_placements G n t A).mpr
  intro a
  exact replicated_placement_commutes a.placement (G.matrix a.gate) A (h a.gate)

/-- Recover each native equation by placing that gate at its own arity with
the identity ordered injection. There is no nonzero hypothesis on `A`. -/
theorem nativeTensorEquations_iff_all_widths (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    NativeTensorEquations G t A ↔
      ∀ n : ℕ, CommutesWithReplicatedWidthGroup G n t (homogeneous A n) := by
  constructor
  · exact fun h n => nativeTensorEquations_commutes_all_widths h n
  · intro h g
    let a : GateApplication G (G.arity g) :=
      ⟨g, Function.Embedding.refl (Fin (G.arity g))⟩
    have ha := (homogeneous_commutes_widthGroup_iff_placements G (G.arity g) t A).mp
      (h (G.arity g)) a
    simpa only [a, GateApplication.matrix, place_refl] using ha

theorem tensorSolution_iff_nonzero_all_widths (G : GateLibrary) (t : ℕ) (A : LocalMatrix t) :
    TensorSolution G t A ↔ A ≠ 0 ∧
      ∀ n : ℕ, CommutesWithReplicatedWidthGroup G n t (homogeneous A n) := by
  rw [TensorSolution, nativeTensorEquations_iff_all_widths]

end

end AdditiveDichotomyRebuild.ReplicaTensorEquations
