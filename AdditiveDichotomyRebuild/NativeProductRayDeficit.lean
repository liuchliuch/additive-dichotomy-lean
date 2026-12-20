import AdditiveDichotomyRebuild.NativeProductRayCapture
import AdditiveDichotomyRebuild.NativeFullCommutantDimension
import AdditiveDichotomyRebuild.FiniteOrderScalarArithmetic
import AdditiveDichotomyRebuild.SparseDegreeArithmetic

/-! A native product eigenray provides a positive trivial-character deficit
along the progression killing every unary stabilizer phase. -/
namespace AdditiveDichotomyRebuild.NativeProductRayDeficit

open GateSemantics Representation Filter
open ProjectiveTower HomogeneousRayReflection NativeProductRayCapture
open NativeUnaryBootstrapAssembly FiniteCharacterAsymptotics FiniteMomentCommutant
open RestrictedBulkCommutant CoherentExcitationDecay NativeFullCommutantDimension
open FiniteOrderScalarArithmetic
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem eventually_sum_inner_powers_ne_zero {L H : Type*} [Group L] [Fintype L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ L H) (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (z : H) (hz : ‖z‖ = 1) :
    ∀ᶠ k : ℕ in atTop, ∑ g : L, (inner ℂ z (ρ g z)) ^ (Fintype.card L * k) ≠ 0 := by
  classical
  let a (g : L) := inner ℂ z (ρ g z)
  let b (g : L) : ℂ := if ‖a g‖ = 1 then 1 else 0
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hu (g : L) : ‖ρ g z‖ = 1 := by
    have heq := hρ g z z
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at heq
    change (‖ρ g z‖ : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 at heq
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hz] at heq
    have hn := Complex.ofReal_injective heq
    nlinarith [norm_nonneg (ρ g z)]
  have hlim (g : L) :
      Tendsto (fun k : ℕ => a g ^ (Fintype.card L * k)) atTop (𝓝 (b g)) := by
    by_cases he : ‖a g‖ = 1
    · obtain ⟨c,_,hcz⟩ := (norm_inner_eq_norm_iff hz0
        (norm_ne_zero_iff.mp ((hu g).trans_ne one_ne_zero))).mp
          (by simpa only [hz, hu g, mul_one] using he)
      have hp := pow_card_eq_one_of_eigenvector ρ g hz0 hcz
      have ha : a g = c := by
        change inner ℂ z (ρ g z) = c
        rw [hcz, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
        norm_num
      simp only [b, ite_eq_left he, ha, pow_mul, hp, one_pow]
      exact tendsto_const_nhds
    · have hle : ‖a g‖ ≤ 1 := by
        simpa only [a, hz, hu g, mul_one] using norm_inner_le_norm (𝕜 := ℂ) z (ρ g z)
      rw [show b g = 0 from ite_eq_right he]
      exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_ne hle he)).comp
        (by simpa only [zero_add] using (SparseDegreeArithmetic.progression_tendsto 0
          (Fintype.card_pos : 0 < Fintype.card L)))
  have hb : (0 : ℝ) < (∑ g, b g).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro g _
      dsimp [b]
      split <;> norm_num
    · refine ⟨1,Finset.mem_univ _,?_⟩
      simp [b, a, inner_self_eq_norm_sq_to_K, hz]
  have hne : ∑ g, b g ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hb
    exact (lt_irrefl _ hb)
  exact (tendsto_finsetSum _ (fun g _ => hlim g)).eventually
    (IsOpen.mem_nhds isOpen_compl_singleton hne)

private def baseRepresentation (L : Subgroup U2) :
    Representation ℂ L (EuclideanSpace ℂ (Fin 2)) :=
  euclideanRepresentation
    { toFun := fun g => matrix g.val
      map_one' := by simp
      map_mul' := fun g h => matrix_mul g.val h.val }

private theorem tensor_action_product (L : Subgroup U2) (g : L)
    (v : UnaryState) (n : ℕ) :
    ActualUnaryBootstrap.liftRepresentation L n g (productVector v n) =
      coherentTensor n (baseRepresentation L g (WithLp.toLp 2 v)) := by
  apply WithLp.ofLp_injective 2
  exact SingularUnarySolutions.applyMatrix_tensorPower_homogeneousState (matrix g.val) v n

/-- Exponent widths kill the scalar central character of the actual unary
lift. The proof uses its two-dimensional matrix representation. -/
theorem trivial_allowedAt_card_mul (L : Subgroup U2) [Fintype L] (k : ℕ) :
    AllowedAt (Representation.trivial ℂ L ℂ) (Fintype.card L * k) := by
  intro a ha
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hx : x ≠ 0 := by
    intro h
    have hf := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) h
    simp [x] at hf
  have hact : baseRepresentation L a x = scalarCoefficient a • x := by
    change Matrix.toEuclideanLin (matrix a.val) x = _
    rw [scalar_matrix ha, map_smul]
    change scalarCoefficient a • Matrix.toLpLin 2 2 (1 : UnaryMatrix) x =
      scalarCoefficient a • x
    rw [Matrix.toLpLin_one]
    rfl
  have hp := pow_card_eq_one_of_eigenvector (baseRepresentation L) a hx hact
  apply LinearMap.ext
  intro c
  simp [Representation.trivial_apply, pow_mul, hp]

theorem eventually_trivial_discardedMultiplicity_pos
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : TensorSquareReduction.HasExactUnaryCharacters G)
    {v : UnaryState} (hv : CommonHomogeneousEigenray G v) (hvnorm : ‖WithLp.toLp 2 v‖ = 1)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let L := characterLift G hf hm
    ∀ᶠ k : ℕ in atTop, 0 < (sourceHypotheses G hf hm he).discardedMultiplicity κ
      (Representation.trivial ℂ L ℂ) (Fintype.card L * k) := by
  let L := characterLift G hf hm
  let source := sourceHypotheses G hf hm he
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hρ : CanonicalExceptionalSpace.IsUnitary (baseRepresentation L) :=
    ActualUnaryBootstrap.euclideanRepresentation_isUnitary _ (fun g => (matrix_isUnitary g.val).1)
  filter_upwards [eventually_sum_inner_powers_ne_zero (baseRepresentation L) hρ z hvnorm]
    with k hk
  let n := Fintype.card L * k
  let E := source.liftExceptional κ n
  let y : E.toSubmodule := ⟨productVector v n, native_product_eigenray_captured hv κ hκ n⟩
  let s := reynolds E.toRepresentation y
  have hfix : s ∈ E.toRepresentation.invariants := by
    rw [← reynolds_range]
    exact ⟨y,rfl⟩
  have hs : s ≠ 0 := by
    intro hs0
    apply hk
    have hzsum := congrArg (fun x : E.toSubmodule => inner ℂ (productVector v n) x.val) hs0
    simp only [s, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
      Submodule.coe_sum, inner_smul_right, inner_sum, Submodule.coe_zero, inner_zero_right] at hzsum
    have hzterm (g : L) :
        inner ℂ (productVector v n) (E.toRepresentation g y).val =
          (inner ℂ z (baseRepresentation L g z)) ^ n := by
      change inner ℂ (coherentTensor n z)
        (ActualUnaryBootstrap.liftRepresentation L n g (productVector v n)) = _
      rw [tensor_action_product, coherentTensor_inner]
    simp only [hzterm] at hzsum
    exact (mul_eq_zero.mp hzsum).resolve_left (inv_ne_zero group_card_complex_ne_zero)
  let f : IntertwiningMap (Representation.trivial ℂ L ℂ) E.toRepresentation :=
    (LinearMap.toSpanSingleton ℂ _ s).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g c
      change c • s = E.toRepresentation g (c • s)
      rw [map_smul, hfix g])
  have hf0 : f ≠ 0 := by
    intro h0
    apply hs
    simpa [f] using congrArg (fun T : IntertwiningMap
      (Representation.trivial ℂ L ℂ) E.toRepresentation => T 1) h0
  let : Nontrivial (IntertwiningMap (Representation.trivial ℂ L ℂ) E.toRepresentation) :=
    ⟨⟨f,0,hf0⟩⟩
  exact Module.finrank_pos

/-- A one-dimensional representation retaining the actual chosen character
on the finite lift. -/
def unaryCharacterRepresentation {L : Type*} [Group L]
    (χ : L →* ℂˣ) : Representation ℂ L ℂ where
  toFun g := (χ g : ℂ) • 1
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]

private def inverseCharacterTwist {L V : Type*} [Group L] [AddCommGroup V] [Module ℂ V]
    (χ : L →* ℂˣ) (ρ : Representation ℂ L V) : Representation ℂ L V where
  toFun g := ((χ g : ℂ)⁻¹) • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, Units.val_mul, map_mul, mul_inv_rev, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm ((χ g : ℂ)⁻¹)]

private theorem eventually_weighted_sum_inner_powers_ne_zero {L V : Type*} [Group L] [Fintype L]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ L V) (hρ : CanonicalExceptionalSpace.IsUnitary ρ)
    (z : V) (hz : ‖z‖ = 1) (w : L → ℂ) (r : ℕ)
    (hphase : ∀ g c, ρ g z = c • z → w g * c^r = 1) :
    ∀ᶠ k : ℕ in atTop,
      ∑ g : L, w g * (inner ℂ z (ρ g z))^(r+Fintype.card L*k) ≠ 0 := by
  classical
  let a (g : L) := inner ℂ z (ρ g z)
  let b (g : L) : ℂ := if ‖a g‖ = 1 then 1 else 0
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hu (g : L) : ‖ρ g z‖ = 1 := by
    have he := hρ g z z
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    change (‖ρ g z‖ : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 at he
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hz] at he
    have hn := Complex.ofReal_injective he
    nlinarith [norm_nonneg (ρ g z)]
  have hlim (g : L) :
      Tendsto (fun k : ℕ => w g * a g ^ (r+Fintype.card L*k)) atTop (𝓝 (b g)) := by
    by_cases he : ‖a g‖ = 1
    · obtain ⟨c, _, hcz⟩ := (norm_inner_eq_norm_iff hz₀
        (norm_ne_zero_iff.mp ((hu g).trans_ne one_ne_zero))).mp
          (by simpa only [hz, hu g, mul_one] using he)
      have hp := pow_card_eq_one_of_eigenvector ρ g hz₀ hcz
      have ha : a g = c := by
        change inner ℂ z (ρ g z) = c
        rw [hcz, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
        norm_num
      have hconst (k : ℕ) : w g * a g ^ (r+Fintype.card L*k) = 1 := by
        rw [ha, pow_add, pow_mul, hp, one_pow, mul_one]
        exact hphase g c hcz
      simp only [b, ite_eq_left he, hconst]
      exact tendsto_const_nhds
    · have hle : ‖a g‖ ≤ 1 := by
        simpa only [a, hz, hu g, mul_one] using norm_inner_le_norm (𝕜 := ℂ) z (ρ g z)
      rw [show b g = 0 from ite_eq_right he]
      have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_ne hle he)).comp
        (SparseDegreeArithmetic.progression_tendsto r (Fintype.card_pos : 0 < Fintype.card L))
      simpa only [Function.comp_def, mul_zero] using h.const_mul (w g)
  have hpos : (0 : ℝ) < (∑ g, b g).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro g _
      dsimp [b]
      split <;> norm_num
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      simp [b, a, inner_self_eq_norm_sq_to_K, hz]
  have hne : ∑ g, b g ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hpos
    exact (lt_irrefl _ hpos)
  exact (tendsto_finsetSum _ (fun g _ => hlim g)).eventually
    (IsOpen.mem_nhds isOpen_compl_singleton hne)

/-- A product ray yields a discarded copy of the actual one-dimensional
character whenever its stabilizer phases agree on the chosen progression. -/
theorem eventually_character_discardedMultiplicity_pos
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : TensorSquareReduction.HasExactUnaryCharacters G)
    {v : UnaryState} (hv : CommonHomogeneousEigenray G v) (hvnorm : ‖WithLp.toLp 2 v‖ = 1)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : characterLift G hf hm →* ℂˣ) (r : ℕ)
    (hphase : ∀ g c, (matrix g.val).mulVec v = c • v → (χ g : ℂ) = c^r) :
    let L := characterLift G hf hm
    ∀ᶠ k : ℕ in atTop, 0 < (sourceHypotheses G hf hm he).discardedMultiplicity κ
      (unaryCharacterRepresentation χ) (r+Fintype.card L*k) := by
  let L := characterLift G hf hm
  let source := sourceHypotheses G hf hm he
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hρ : CanonicalExceptionalSpace.IsUnitary (baseRepresentation L) :=
    ActualUnaryBootstrap.euclideanRepresentation_isUnitary _ (fun g => (matrix_isUnitary g.val).1)
  have hmatch (g : L) (c : ℂ) (h : baseRepresentation L g z = c • z) : (χ g : ℂ) = c^r :=
    hphase g c (congrArg WithLp.ofLp h)
  filter_upwards [eventually_weighted_sum_inner_powers_ne_zero
    (baseRepresentation L) hρ z hvnorm (fun g => (χ g : ℂ)⁻¹) r (fun g c h => by
      rw [← hmatch g c h]
      exact inv_mul_cancel₀ (χ g).ne_zero)] with k hk
  let n := r+Fintype.card L*k
  let E := source.liftExceptional κ n
  let y : E.toSubmodule := ⟨productVector v n, native_product_eigenray_captured hv κ hκ n⟩
  let R := inverseCharacterTwist χ E.toRepresentation
  let s := reynolds R y
  have hfix : s ∈ R.invariants := by
    rw [← reynolds_range]
    exact ⟨y, rfl⟩
  have hs : s ≠ 0 := by
    intro hs0
    apply hk
    have hzsum := congrArg (fun x : E.toSubmodule => inner ℂ (productVector v n) x.val) hs0
    simp only [s, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
      Submodule.coe_sum, inner_smul_right, inner_sum, Submodule.coe_zero, inner_zero_right] at hzsum
    have hzterm (g : L) :
        inner ℂ (productVector v n) (R g y).val =
          ((χ g : ℂ)⁻¹) * (inner ℂ z (baseRepresentation L g z))^n := by
      change inner ℂ (coherentTensor n z)
        (((χ g : ℂ)⁻¹) • (ActualUnaryBootstrap.liftRepresentation L n g (productVector v n))) = _
      rw [inner_smul_right, tensor_action_product, coherentTensor_inner]
    simp only [hzterm] at hzsum
    exact (mul_eq_zero.mp hzsum).resolve_left (inv_ne_zero group_card_complex_ne_zero)
  have heig (g : L) : E.toRepresentation g s = (χ g : ℂ) • s := by
    have h : ((χ g : ℂ)⁻¹) • E.toRepresentation g s = s := hfix g
    have hh := congrArg (fun v : E.toSubmodule => (χ g : ℂ) • v) h
    rwa [smul_smul, mul_inv_cancel₀ (χ g).ne_zero, one_smul] at hh
  let f : IntertwiningMap (unaryCharacterRepresentation χ) E.toRepresentation :=
    (LinearMap.toSpanSingleton ℂ _ s).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g c
      change ((χ g : ℂ) * c) • s = E.toRepresentation g (c • s)
      rw [map_smul, heig, smul_smul, mul_comm c])
  have hf₀ : f ≠ 0 := by
    intro h
    apply hs
    simpa [f] using congrArg (fun T : IntertwiningMap
      (unaryCharacterRepresentation χ) E.toRepresentation => T 1) h
  let : Nontrivial (IntertwiningMap (unaryCharacterRepresentation χ) E.toRepresentation) :=
    ⟨⟨f, 0, hf₀⟩⟩
  exact Module.finrank_pos

/-- A nonzero stabilizer-fixed vector in an actual finite-lift
representation forces its multiplicity in the original discarded space.
The ambient ray is retained by an actual averaged intertwining map. -/
theorem eventually_discardedMultiplicity_pos_of_stabilizer_invariants
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hm : ¬ SatisfiesMonomialCondition G) (he : TensorSquareReduction.HasExactUnaryCharacters G)
    {v : UnaryState} (hv : CommonHomogeneousEigenray G v) (hvnorm : ‖WithLp.toLp 2 v‖ = 1)
    (κ : ℝ) (hκ : 0 ≤ κ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (characterLift G hf hm) V)
    (x : V) (hx : x ≠ 0)
    (hfix : ∀ (g : characterLift G hf hm) (c : ℂ),
      (matrix g.val).mulVec v = c • v → τ g x = x) :
    let L := characterLift G hf hm
    ∀ᶠ k : ℕ in atTop, 0 < (sourceHypotheses G hf hm he).discardedMultiplicity κ τ
      (Fintype.card L*k) := by
  classical
  let L := characterLift G hf hm
  let source := sourceHypotheses G hf hm he
  let z := WithLp.toLp 2 v
  obtain ⟨ℓ₀, hℓ₀⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  let ℓ : Module.Dual ℂ V := (ℓ₀ x)⁻¹ • ℓ₀
  have hℓ : ℓ x = 1 := by
    change (ℓ₀ x)⁻¹ * ℓ₀ x = 1
    exact inv_mul_cancel₀ hℓ₀
  let w (g : L) := ℓ (τ g⁻¹ x)
  have hρ : CanonicalExceptionalSpace.IsUnitary (baseRepresentation L) :=
    ActualUnaryBootstrap.euclideanRepresentation_isUnitary _ (fun g => (matrix_isUnitary g.val).1)
  have hmatch (g : L) (c : ℂ) (h : baseRepresentation L g z = c • z) : w g * c ^ 0 = 1 := by
    have hfix' := congrArg (τ g⁻¹) (hfix g c (congrArg WithLp.ofLp h))
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hfix'
    change ℓ (τ g⁻¹ x) * c ^ 0 = 1
    rw [← hfix', hℓ, pow_zero, one_mul]
  filter_upwards [eventually_weighted_sum_inner_powers_ne_zero
    (baseRepresentation L) hρ z hvnorm w 0 hmatch] with k hk
  let n := Fintype.card L*k
  let E := source.liftExceptional κ n
  let y : E.toSubmodule := ⟨productVector v n, native_product_eigenray_captured hv κ hκ n⟩
  let T : V →ₗ[ℂ] E.toSubmodule := (LinearMap.toSpanSingleton ℂ _ y).comp ℓ
  let R := Representation.linHom τ E.toRepresentation
  let S := reynolds R T
  have hS : S ∈ R.invariants := by rw [← reynolds_range]; exact ⟨T,rfl⟩
  have hne : S ≠ 0 := by
    intro h0
    apply hk
    simp only [zero_add]
    have hsum := congrArg (fun A : V →ₗ[ℂ] E.toSubmodule =>
      inner ℂ (productVector v n) (A x).val) h0
    simp only [S, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
      Submodule.coe_sum, inner_smul_right, inner_sum, LinearMap.zero_apply, Submodule.coe_zero,
      inner_zero_right] at hsum
    have hterm (g : L) :
        inner ℂ (productVector v n) ((R g T) x).val =
          w g * (inner ℂ z (baseRepresentation L g z))^n := by
      rw [show R g T = E.toRepresentation g ∘ₗ T ∘ₗ τ g⁻¹ from Representation.linHom_apply ..]
      change inner ℂ (coherentTensor n z) (E.toRepresentation g (w g • y)).val = _
      rw [map_smul, Submodule.coe_smul, inner_smul_right]
      change w g * inner ℂ (coherentTensor n z)
        (ActualUnaryBootstrap.liftRepresentation L n g (productVector v n)) = _
      rw [tensor_action_product, coherentTensor_inner]
    simp only [hterm] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero group_card_complex_ne_zero)
  let a : R.invariants := ⟨S,hS⟩
  let e := Representation.invariantsEquivIntertwiningMap τ E.toRepresentation
  let f := e a
  have hf₀ : f ≠ 0 := by
    intro hf
    have ha : a = 0 := e.injective (hf.trans (map_zero e).symm)
    exact hne (congrArg (fun b : R.invariants => b.val) ha)
  let : Nontrivial (IntertwiningMap τ E.toRepresentation) := ⟨⟨f, 0, hf₀⟩⟩
  exact Module.finrank_pos

end
end AdditiveDichotomyRebuild.NativeProductRayDeficit
