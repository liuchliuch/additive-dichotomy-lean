import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicCubicFrame
import AdditiveDichotomyRebuild.NativeDihedralSectorMoments
import AdditiveDichotomyRebuild.NativeCyclicWeilChargeCRT

/-! The three literal cubic eigenspaces are the three physical
multiplicity modules of the determinant-one unary lift. -/
namespace AdditiveDichotomyRebuild.NativeCyclicActualGauge

open GateSemantics ProjectiveTower Representation TensorSquareReduction
open UnarySymmetryGroups UnaryCharacterExactification
open NativeFiniteUnaryAlgebraicCubicFrame NativeCyclicChargeNormalizer
open NativeCanonicalWeilCenter NativeUnaryBootstrapAssembly
open NativeFiniteUnaryLift FiniteCharacterUnaryAdapter
open FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeFusionVisibility NativeDihedralSocleExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def c : UnarySymmetryGroups.U2 := ofFrame canonicalCubicFrame
private abbrev p := UnarySymmetryGroups.projectivize c

private theorem c_cube : c ^ 3 = 1 := by
  apply UnarySymmetryGroups.U2.ext
  change UnarySymmetryGroups.matrix (c ^ 3) = UnarySymmetryGroups.matrix 1
  simpa only [pow_succ, pow_zero, UnarySymmetryGroups.matrix_mul,
    UnarySymmetryGroups.matrix_one, one_mul, c, canonicalCubicFrame,
    UnarySymmetryGroups.matrix_ofFrame] using
      (show canonicalCubicUnary ^ 3 = 1 from canonicalCubicUnary_cube)

private theorem p_ne_one : p ≠ 1 := by
  intro hp
  obtain ⟨z,hz⟩ := (UnarySymmetryGroups.projectivize_eq_one_iff c).mp hp
  have he := congrArg Complex.re (congrFun (congrFun hz (0 : Bit)) (1 : Bit))
  norm_num [c,canonicalCubicFrame,UnarySymmetryGroups.matrix,ofFrame,
    canonicalCubicUnary,Matrix.one_apply,Complex.sub_re,Complex.div_re,Complex.I_re,
    Complex.I_im] at he

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
  (hm : ¬ SatisfiesMonomialCondition G)

abbrev FramedCyclic := H G = Subgroup.closure ({p} : Set PU2)

private def d (hH : FramedCyclic G) : H G :=
  ⟨p,hH.symm ▸ Subgroup.subset_closure (Set.mem_singleton p)⟩

private theorem d_order (hH : FramedCyclic G) : orderOf (d G hH) = 3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · apply Subtype.ext
    change p^3 = 1
    rw [← map_pow,c_cube,map_one]
  · intro h
    exact p_ne_one (congrArg Subtype.val h)

private theorem d_generates (hH : FramedCyclic G) (b : H G) :
    b ∈ Subgroup.zpowers (d G hH) := by
  have hHG : H G = Subgroup.zpowers p := hH.trans (Subgroup.zpowers_eq_closure p).symm
  have hb : (b : PU2) ∈ Subgroup.zpowers p := (le_of_eq hHG) b.property
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact Subgroup.mem_zpowers_iff.mpr ⟨j,Subtype.ext hj⟩

/-- Projection of the actual determinant-one gauge lift to its framed
projective group. Its cubic generator is lifted by the specified matrix. -/
def gaugeProjection : characterLift G hf hm →* H G :=
  (liftProjection (H G)).comp (pullbackLiftEquiv (lift G)).toMonoidHom

def cubicGaugeGenerator (hH : FramedCyclic G) : characterLift G hf hm :=
  (pullbackLiftEquiv (lift G)).symm
    ⟨c,⟨canonicalCubicUnary_det,(d G hH).property⟩⟩

private theorem projection_generator (hH : FramedCyclic G) :
    gaugeProjection G hf hm (cubicGaugeGenerator G hf hm hH) = d G hH := by
  change liftProjection (H G) ((pullbackLiftEquiv (lift G))
    ((pullbackLiftEquiv (lift G)).symm _)) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

private theorem gaugeProjection_eq_one_iff (a : characterLift G hf hm) :
    gaugeProjection G hf hm a = 1 ↔ a ∈ scalarKernel (characterLift G hf hm) := by
  rw [mem_scalarKernel_iff]
  constructor
  · intro ha
    exact (UnarySymmetryGroups.projectivize_eq_one_iff _).mp (congrArg Subtype.val ha)
  · intro ha
    apply Subtype.ext
    exact (UnarySymmetryGroups.projectivize_eq_one_iff _).mpr ha

/-- The character on the actual unary lift taking the prescribed
value on the literal cubic matrix. -/
def chargeCharacter (hH : FramedCyclic G) (ζ : ℂˣ) (hζ : ζ^3 = 1) :
    characterLift G hf hm →* ℂˣ :=
  (monoidHomOfForallMemZpowers (d_generates G hH)
    ((d_order G hH).symm ▸ orderOf_dvd_of_pow_eq_one hζ)).comp (gaugeProjection G hf hm)

theorem chargeCharacter_generator (hH : FramedCyclic G) (ζ : ℂˣ) (hζ : ζ^3 = 1) :
    chargeCharacter G hf hm hH ζ hζ (cubicGaugeGenerator G hf hm hH) = ζ := by
  rw [chargeCharacter,MonoidHom.comp_apply,projection_generator]
  exact monoidHomOfForallMemZpowers_apply_gen _ _

def chargeType (hH : FramedCyclic G) (ζ : ℂˣ) (hζ : ζ^3 = 1) :
    Representation ℂ (characterLift G hf hm) ℂ where
  toFun a := (chargeCharacter G hf hm hH ζ hζ a : ℂ) • 1
  map_one' := by simp
  map_mul' a b := by
    ext x
    simp [Module.End.mul_apply,LinearMap.smul_apply,mul_assoc,mul_comm]

instance chargeType_irreducible (hH : FramedCyclic G) (ζ : ℂˣ) (hζ : ζ^3 = 1) :
    (chargeType G hf hm hH ζ hζ).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

theorem chargeType_allowed_even (hH : FramedCyclic G) (ζ : ℂˣ) (hζ : ζ^3 = 1)
    {n : ℕ} (hn : Even n) : AllowedAt (chargeType G hf hm hH ζ hζ) n := by
  intro a ha
  have h := (gaugeProjection_eq_one_iff G hf hm a).mpr ha
  have hdet (b : characterLift G hf hm) : (FiniteCharacterAsymptotics.matrix b.val).det = 1 :=
    b.property.1
  have hpow := scalar_coefficient_even_pow hdet ha hn
  simp [chargeType,chargeCharacter,h,hpow,Module.End.one_eq_id]

private abbrev gaugePhysical (n : ℕ) :=
  FiniteCharacterMultiplicity.physicalRepresentation (characterLift G hf hm) n

private theorem gaugePhysical_generator (hH : FramedCyclic G) (n : ℕ) :
    gaugePhysical G hf hm n (cubicGaugeGenerator G hf hm hH) =
      collectiveOperator canonicalCubicUnary n := rfl

private theorem exists_scalar_generator_power (hH : FramedCyclic G)
    (a : characterLift G hf hm) :
    ∃ (b : characterLift G hf hm) (j : ℕ), b ∈ scalarKernel (characterLift G hf hm) ∧
      a = b * cubicGaugeGenerator G hf hm hH ^ j := by
  let D := cubicGaugeGenerator G hf hm hH
  have hZ := d_generates G hH (gaugeProjection G hf hm a)
  have hFinite : IsOfFinOrder (d G hH) := by
    rw [← orderOf_pos_iff,d_order]
    decide
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp
    (hFinite.mem_powers_iff_mem_zpowers.mpr hZ)
  let b := a * (D^j)⁻¹
  refine ⟨b,j,(gaugeProjection_eq_one_iff G hf hm b).mp ?_,?_⟩
  · simp only [b,map_mul,map_inv,map_pow,D,projection_generator,hj,mul_inv_cancel]
  · change a = a * (D^j)⁻¹ * (D^j)
    group

private theorem cubicCharge_vector_has_character (hH : FramedCyclic G)
    {n : ℕ} (hn : Even n) (ζ : ℂˣ) (hζ : ζ^3 = 1)
    (v : (collectiveOperator canonicalCubicUnary n).eigenspace (ζ : ℂ))
    (a : characterLift G hf hm) :
    gaugePhysical G hf hm n a v.val = (chargeCharacter G hf hm hH ζ hζ a : ℂ) • v.val := by
  let D := cubicGaugeGenerator G hf hm hH
  let ρ := gaugePhysical G hf hm n
  let χ := chargeCharacter G hf hm hH ζ hζ
  have hdet (x : characterLift G hf hm) : (FiniteCharacterAsymptotics.matrix x.val).det = 1 :=
    x.property.1
  obtain ⟨b,j,hb,hab⟩ := exists_scalar_generator_power G hf hm hH a
  have hρb : ρ b = 1 := by
    simpa only [ρ,gaugePhysical,scalar_coefficient_even_pow hdet hb hn,one_smul,
      Module.End.one_eq_id] using
      BulkMultiplicityOccurrence.physicalRepresentation_allowedAt n b hb
  have hχb : χ b = 1 := by simp [χ,chargeCharacter,(gaugeProjection_eq_one_iff G hf hm b).mpr hb]
  have hχD : χ D = ζ := chargeCharacter_generator G hf hm hH ζ hζ
  have hρD : ρ D v.val = (ζ : ℂ) • v.val := Module.End.mem_eigenspace_iff.mp v.property
  change ρ a v.val = (χ a : ℂ) • v.val
  rw [hab,map_mul,map_mul,hρb,hχb,one_mul,one_mul,map_pow,map_pow,hχD,Units.val_pow_eq_pow_val]
  clear hab
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,hρD,smul_smul,pow_succ]

/-- Evaluation at one identifies a physical Hom space with the literal
charge eigenspace and intertwines the entire original width action. -/
def cubicMultiplicityEquiv (he : HasExactUnaryCharacters G) (hH : FramedCyclic G)
    {n : ℕ} (hn : Even n) (ζ : ℂˣ) (hζ : ζ^3 = 1)
    (hC : ∀ g : widthGroup G n,
      Commute (cubicChargeUnit n) g.val) :
    Representation.Equiv
      (multiplicityAction (commutingAction (physicalWidthAction G n)
        (physicalWidthAction_commutes G hf hm he n)) (chargeType G hf hm hH ζ hζ))
      (actualCubicChargeAction (widthGroup G n).subtype hC (ζ : ℂ)) where
  toLinearEquiv :=
    { toFun := fun f => ⟨f 1,Module.End.mem_eigenspace_iff.mpr (by
        have hi := congrArg (fun A : ℂ →ₗ[ℂ] State n => A (1 : ℂ))
          (f.isIntertwining' (cubicGaugeGenerator G hf hm hH))
        rw [gaugePhysical_generator G hf hm hH] at hi
        have hfζ : f (ζ : ℂ) = (ζ : ℂ) • f (1 : ℂ) := by
          simpa only [smul_eq_mul,mul_one] using map_smul f (ζ : ℂ) (1 : ℂ)
        simpa [chargeType,chargeCharacter_generator,hfζ] using hi.symm)⟩
      invFun := fun v =>
        { toLinearMap := LinearMap.toSpanSingleton ℂ (State n) v.val
          isIntertwining' := fun a => by
            apply LinearMap.ext
            intro z
            change (((chargeCharacter G hf hm hH ζ hζ a : ℂ) • z) • v.val) =
              gaugePhysical G hf hm n a (z • v.val)
            rw [map_smul,cubicCharge_vector_has_character G hf hm hH hn ζ hζ v a]
            simp only [smul_smul,smul_eq_mul,mul_comm] }
      left_inv := by
        intro f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro z
        change z • f 1 = f z
        rw [← map_smul]
        simp
      right_inv := fun v => Subtype.ext (one_smul ℂ v.val)
      map_add' := fun f g => Subtype.ext rfl
      map_smul' := fun a f => Subtype.ext rfl }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext rfl

def chargeRoot (a : ℂ) (ha : IsPrimitiveRoot a 3) (i : Fin 3) : ℂˣ :=
  (Units.mk0 a (ha.ne_zero (by decide))) ^ (i : ℕ)

@[simp] theorem chargeRoot_coe (a : ℂ) (ha : IsPrimitiveRoot a 3) (i : Fin 3) :
    (chargeRoot a ha i : ℂ) = a ^ (i : ℕ) := rfl

theorem chargeRoot_cube (a : ℂ) (ha : IsPrimitiveRoot a 3) (i : Fin 3) :
    chargeRoot a ha i ^ 3 = 1 := by
  apply Units.ext
  change (a ^ (i : ℕ)) ^ 3 = 1
  rw [← pow_mul,Nat.mul_comm,pow_mul,ha.pow_eq_one,one_pow]

abbrev cubicGaugeTypes (hH : FramedCyclic G) (a : ℂ) (ha : IsPrimitiveRoot a 3) (i : Fin 3) :=
  chargeType G hf hm hH (chargeRoot a ha i) (chargeRoot_cube a ha i)

/-- At even widths every irreducible constituent of the actual physical
gauge action is one of the three cubic types. -/
theorem lists_cubic_gauge_types (hH : FramedCyclic G) (a : ℂ) (ha : IsPrimitiveRoot a 3)
    {n : ℕ} (hn : Even n) :
    ListsConstituents (gaugePhysical G hf hm n) (cubicGaugeTypes G hf hm hH a ha) := by
  classical
  intro W _ _ σ _ f hf₀
  let D := collectiveOperator canonicalCubicUnary n
  let ρ := gaugePhysical G hf hm n
  have hdet (x : characterLift G hf hm) : (FiniteCharacterAsymptotics.matrix x.val).det = 1 :=
    x.property.1
  have hD : D ^ 3 = 1 := by
    change collectiveOperator canonicalCubicUnary n ^ 3 = 1
    rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  let E := cubicChargeFourierEquiv D hD a ha
  have hDx (b : characterLift G hf hm) : Commute (ρ b) D := by
    obtain ⟨z,j,hz,hb⟩ := exists_scalar_generator_power G hf hm hH b
    have hz₁ : ρ z = 1 := by
      simpa only [ρ,gaugePhysical,scalar_coefficient_even_pow hdet hz hn,one_smul,
        Module.End.one_eq_id] using
        BulkMultiplicityOccurrence.physicalRepresentation_allowedAt n z hz
    rw [hb,map_mul,hz₁,one_mul,map_pow,gaugePhysical_generator G hf hm hH]
    exact (Commute.refl D).pow_left j
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf₀ (IntertwiningMap.ext (LinearMap.ext fun x => h x))
  obtain ⟨i,hi⟩ : ∃ i, E (f x) i ≠ 0 := by
    by_contra! h
    exact hx (E.injective (by funext j; simpa only [map_zero,Pi.zero_apply] using h j))
  obtain ⟨s,hs⟩ : ∃ s : Bits n, (E (f x) i).val s ≠ 0 := by
    by_contra! h
    exact hi (Subtype.ext (funext h))
  let ζ := chargeRoot a ha i
  have hζ : ζ^3 = 1 := chargeRoot_cube a ha i
  have hζC : (ζ : ℂ)^3 = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun u : ℂˣ => (u : ℂ)) hζ
  let τ := cubicGaugeTypes G hf hm hH a ha i
  let Q := cubicProjection D (ζ : ℂ)
  let p : IntertwiningMap σ τ :=
    { toLinearMap := (LinearMap.proj s).comp (Q.comp f.toLinearMap)
      isIntertwining' := fun b => by
        ext w
        change Q (f (σ b w)) s =
          (chargeCharacter G hf hm hH ζ hζ b : ℂ) • Q (f w) s
        rw [f.isIntertwining]
        have hQ := congrArg (fun U : Module.End ℂ (State n) => U (f w))
          (commute_cubic_projection (hDx b) (ζ : ℂ)).eq
        have hy : Q (f w) ∈ D.eigenspace (ζ : ℂ) :=
          (cubicProjection_isProj D _ hD hζC).map_mem (f w)
        change ρ b (Q (f w)) = Q (ρ b (f w)) at hQ
        rw [← hQ, cubicCharge_vector_has_character G hf hm hH hn ζ hζ ⟨Q (f w),hy⟩ b]
        rfl }
  have hp : p ≠ 0 := by
    intro h
    have hp₀ := congrArg (fun v : IntertwiningMap σ τ => v x) h
    exact hs hp₀
  exact ⟨i,⟨p.ofBijective ((IsIrreducible.bijective_or_eq_zero p).resolve_right hp)⟩⟩

end
end AdditiveDichotomyRebuild.NativeCyclicActualGauge
