import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCover
import CFSG.RankThree.PartOne.CTP.SeitzSpClosure
import CFSG.RankThree.PartOne.KC.SymplecticSubfieldSemilinear
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBSymplecticTwoGeneration
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBSymplecticTwoTypePreservation

/-! The original almost-simple group transports standard long-root
subgroups between projective lines. The transport holds on the actual
odd-order elements of the original perfect layer. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open CFSG.RankThree.PartOne.KCSpComm
open CFSG.ClassicalGroups.Alternating NativeResidualAlmostSimple NativeResidualTensorFactorsCentral
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

abbrev LongRootSpace (a : ℕ) (F : Type) := Fin a ⊕ Fin a → F

/-- A standard similitude acts linearly on the natural space. -/
def gspNatural {F : Type} [Field F] {a : ℕ} (D : gsp a F) :
    LongRootSpace a F ≃ₗ[F] LongRootSpace a F :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin (D : GL (Fin a ⊕ Fin a) F))

theorem gspNatural_apply {F : Type} [Field F] {a : ℕ} (D : gsp a F) (v : LongRootSpace a F) :
    gspNatural D v = (D : GL (Fin a ⊕ Fin a) F).val *ᵥ v := rfl

private theorem spTransvection_add {F : Type} [Field F] {a : ℕ}
    (v : LongRootSpace a F) (t s : F) :
    spTransvection v t * spTransvection v s = spTransvection v (t + s) := by
  apply spLin_injective
  rw [map_mul, spLin_spTransvection, spLin_spTransvection, spLin_spTransvection,
    symplecticTransvection_mul]

/-- The additive parameter of an actual long-root group. -/
def longRootHom {F : Type} [Field F] {a : ℕ} (v : LongRootSpace a F) :
    Multiplicative F →* StatedSp a F where
  toFun t := spTransvection v t.toAdd
  map_one' := by
    apply spLin_injective
    change spLin a F (spTransvection v 0) = _
    rw [spLin_spTransvection, symplecticTransvection_zero, map_one]
  map_mul' x y := (spTransvection_add v x.toAdd y.toAdd).symm

theorem longRoot_pow_prime {F : Type} [Field F] {a p : ℕ} [CharP F p]
    (v : LongRootSpace a F) (t : F) : spTransvection v t ^ p = 1 := by
  change longRootHom v (Multiplicative.ofAdd t) ^ p = 1
  rw [← map_pow]
  have hp : Multiplicative.ofAdd t ^ p = 1 := by
    change p • t = (0 : F)
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  rw [hp, map_one]

private theorem conjSp_spTransvection {F : Type} [Field F] {a : ℕ} [NeZero a]
    (A : gsp a F) (v : LongRootSpace a F) (t : F) :
    conjSp a F A (spTransvection v t) =
      spTransvection (((A : GL (Fin a ⊕ Fin a) F) : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) F) *ᵥ v)
        ((↑((multiplier a F A)⁻¹) : F) * t) := by
  let M : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) F := (A : GL (Fin a ⊕ Fin a) F).val
  let κ := (multiplier a F A : Fˣ)
  have hiso (x y : LongRootSpace a F) :
      spForm a F (M *ᵥ x) (M *ᵥ y) = (κ : F) * spForm a F x y := by
    rw [spForm_mulVec]
    change Matrix.toBilin' (Mᵀ * formJ a F * M) x y = _
    simp only [show Mᵀ * formJ a F * M = (κ : F) • formJ a F from multiplier_spec A,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  apply eq_of_spEnd_eq
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, M *ᵥ x = y := by
    refine ⟨((A : GL (Fin a ⊕ Fin a) F)⁻¹).val *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec]
    change ((A : GL (Fin a ⊕ Fin a) F) * (A : GL (Fin a ⊕ Fin a) F)⁻¹ :
      GL (Fin a ⊕ Fin a) F).val *ᵥ y = y
    rw [mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  change spEnd (conjSp a F A (spTransvection v t)) (M *ᵥ x) =
    spEnd (spTransvection (M *ᵥ v) ((↑κ⁻¹ : F) * t)) (M *ᵥ x)
  rw [spEnd_conjSp_mulVec, spEnd_spTransvection, spEnd_spTransvection,
    Matrix.mulVec_add, Matrix.mulVec_smul, hiso, Units.val_inv_eq_inv_val]
  congr 2
  field_simp [Units.ne_zero κ]

private theorem eq_of_proj_and_odd_pow {E T : Type*} [Group E] [Group T]
    (π : E →* T) (hc : π.ker ≤ Subgroup.center E) (hsq : ∀ z ∈ π.ker, z ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y : E}
    (hx : x ^ p = 1) (hy : y ^ p = 1) (he : π x = π y) : x = y := by
  let z := x⁻¹ * y
  have hz : z ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    change π (x⁻¹ * y) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hxy : y = x * z := by dsimp [z]; group
  have hcom : Commute x z := Subgroup.mem_center_iff.mp (hc hz) x
  have hzp : z ^ p = 1 := by
    rwa [hxy, hcom.mul_pow, hx, one_mul] at hy
  have h1 := pow_gcd_eq_one.mpr ⟨hsq z hz, hzp⟩
  rw [(Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm, pow_one] at h1
  rw [hxy, h1, mul_one]

private theorem primeFieldAut_eq_one {F : Type} [Field F] {p : ℕ} (hp : p.Prime)
    (hF : Nat.card F = p) (σ : F ≃+* F) : σ = 1 := by
  obtain ⟨-, -, -, -, hc, -⟩ := finite_field_automorphism_fixed_field_cardinality
    hp (n := 1) le_rfl (by simpa only [pow_one] using hF)
  exact (Nat.card_eq_one_iff_unique.mp hc).1.elim _ _

/-- A coefficient automorphism acts on both arguments of a transvection. -/
theorem fieldSp_spTransvection_semilinear {F : Type} [Field F] {a : ℕ}
    (τ : F ≃+* F) (v : LongRootSpace a F) (t : F) :
    fieldSp a F τ (spTransvection v t) = spTransvection (τ ∘ v) (τ t) := by
  apply eq_of_spEnd_eq
  intro y
  obtain ⟨z,rfl⟩ : ∃ z : LongRootSpace a F, τ ∘ z = y :=
    ⟨fun i => τ.symm (y i), by ext i; simp⟩
  rw [spEnd_fieldSp, spEnd_spTransvection, spEnd_spTransvection,
    spForm_comp_ringEquiv]
  ext i
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]

/-- Actual long roots in odd characteristic transform by the field
automorphism and the similitude on their parameter and natural vector. -/
theorem psp_odd_field_original_long_root_transport_with_action {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a) (hp' : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) (hsmall : p^f = 3 → 3 ≤ a) (hK : LieModel K .PSp a p f) :
    letI : NeZero a := ⟨by omega⟩
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p^f ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 ∧
        ∀ g : G, ∃ (D : gsp a F) (τ : F ≃+* F),
          u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup)
            (QuotientGroup.mk' (Subgroup.center G) g)).trans u) = conjAut a F D * fieldAut a F τ ∧
          ∀ (v : LongRootSpace a F) (t : F),
          g * (b (spTransvection v t)).val * g⁻¹ =
            (b (spTransvection (gspNatural D (τ ∘ v))
              ((↑((multiplier a F D)⁻¹) : F) * τ t))).val := by
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F, _, _, hF, u, b, hbs, hb, hker, hkcard⟩ := psp_actual_odd_field_perfect_lift A e ha hp' hp2 hf hsmall hK
  have : CharP F p := finite_field_prime_power_characteristic hp' hf hF
  let E := socleLift A
  let f := socleLiftProjection A
  let q : StatedSp a F →* StatedProj (StatedSp a F) := QuotientGroup.mk' _
  have hb' (x) : u (f (b x)) = q x :=
    congrArg (fun m : StatedSp a F →* StatedProj (StatedSp a F) => m x) hb
  have fker2 (z : E) (hz : z ∈ f.ker) : z ^ 2 = 1 := by
    obtain ⟨x, rfl⟩ := hbs z
    have hq : q x = 1 := by rw [← hb', MonoidHom.mem_ker.mp hz, map_one]
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).mp hq
    change Matrix.GeneralLinearGroup.scalar (Fin a ⊕ Fin a) c = (x : GL (Fin a ⊕ Fin a) F) at hc
    have hc2 : c ^ 2 = 1 := (scalar_mem_statedSp_iff (by omega : 1 ≤ a) c).mp (hc.symm ▸ x.property)
    have hx : x ^ 2 = 1 := by
      apply Subtype.ext
      change (x : GL (Fin a ⊕ Fin a) F) ^ 2 = 1
      rw [← hc, ← map_pow, hc2, map_one]
    rw [← map_pow, hx, map_one]
  have : A.simpleSubgroup.Normal := A.minimalNormal.1
  have : E.Normal := inferInstanceAs ((socleLift A).Normal)
  let π := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨F, inferInstance, inferInstance, hF, u, b, hbs, hb, hker, hkcard, ?_⟩
  intro g
  let α := u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup) (π g)).trans u)
  obtain ⟨D, σ, hα⟩ : ∃ (D : gsp a F) (σ : F ≃+* F),
      α = conjAut a F D * fieldAut a F σ := by
    by_cases ha3 : 3 ≤ a
    · exact (automorphism_generation (K := F) ha3).2 α
    · have ha2 : a = 2 := by omega
      subst a
      have hodd : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
      obtain ⟨-, hform, -, -⟩ :=
        CFSG.ComponentClassification.CatalogueBSymplecticTwo.kernel_generation (K := F)
      obtain ⟨-, htop, -⟩ :=
        CFSG.ComponentClassification.CatalogueBSymplecticTwo.odd_symplectic_two_type_preservation hodd
      exact hform α (htop ▸ Subgroup.mem_top α)
  refine ⟨D, σ, hα, fun v t => ?_⟩
  let w := gspNatural D (σ ∘ v)
  let c := (multiplier a F D)⁻¹
  let x := MulAut.conjNormal (H := E) g (b (spTransvection v t))
  let y := b (spTransvection w ((c : F) * σ t))
  have hx : x ^ p = 1 := by
    dsimp only [x]
    rw [← map_pow, ← map_pow, longRoot_pow_prime, map_one, map_one]
  have hy : y ^ p = 1 := by
    dsimp only [y]
    rw [← map_pow, longRoot_pow_prime, map_one]
  have hact (k : E) : u (f (MulAut.conjNormal (H := E) g k)) = α (u (f k)) := by
    simp only [α, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    congr 1
  have he : f x = f y := u.injective (by
    change u (f (MulAut.conjNormal (H := E) g (b (spTransvection v t)))) = _
    rw [hact, hb', hα, show u (f y) = q (spTransvection w ((c : F) * σ t)) from hb' _]
    rw [MulAut.mul_apply, show fieldAut a F σ (q (spTransvection v t)) =
      q (fieldSp a F σ (spTransvection v t)) from fieldAut_proj _ _,
      show conjAut a F D (q (fieldSp a F σ (spTransvection v t))) =
        q (conjSp a F D (fieldSp a F σ (spTransvection v t))) from conjAut_proj _ _,
      fieldSp_spTransvection_semilinear, conjSp_spTransvection]
    simp only [w, c, gspNatural_apply])
  exact congrArg Subtype.val (eq_of_proj_and_odd_pow f (socleLiftProjection_ker_central A)
    fker2 hp' hp2 hx hy he)

/-- Prime-field specialization of the represented semilinear action. -/
theorem psp_prime_field_original_long_root_transport_with_action {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp' : p.Prime) (hp2 : p ≠ 2)
    (hsmall : p = 3 → 3 ≤ a) (hK : LieModel K .PSp a p 1) :
    letI : NeZero a := ⟨by omega⟩
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 ∧
        ∀ g : G, ∃ D : gsp a F,
          u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup)
            (QuotientGroup.mk' (Subgroup.center G) g)).trans u) = conjAut a F D ∧
          ∀ (v : LongRootSpace a F) (t : F),
          g * (b (spTransvection v t)).val * g⁻¹ =
            (b (spTransvection (gspNatural D v) ((↑((multiplier a F D)⁻¹) : F) * t))).val := by
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F, hfield, hfinite, hF, u, b, hbs, hb, hker, hkcard, htr⟩ :=
    psp_odd_field_original_long_root_transport_with_action A e ha hp' hp2 (f := 1) le_rfl
      (by simpa only [pow_one] using hsmall) hK
  have hFc : Nat.card F = p := by simpa only [pow_one] using hF
  refine ⟨F, hfield, hfinite, hFc, u, b, hbs, hb, hker, hkcard, ?_⟩
  intro g
  obtain ⟨D, τ, hα, hD⟩ := htr g
  have ht : τ = 1 := primeFieldAut_eq_one hp' hFc τ
  subst τ
  refine ⟨D, by simpa only [map_one, mul_one] using hα, ?_⟩
  intro v t
  simpa using hD v t

/-- Actual long-root transport in ranks at least three. -/
theorem psp_odd_prime_original_long_root_transport_with_action {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp' : p.Prime) (hp2 : p ≠ 2)
    (hK : LieModel K .PSp a p 1) :
    letI : NeZero a := ⟨by omega⟩
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 ∧
        ∀ g : G, ∃ D : gsp a F,
          u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup)
            (QuotientGroup.mk' (Subgroup.center G) g)).trans u) = conjAut a F D ∧
          ∀ (v : LongRootSpace a F) (t : F),
          g * (b (spTransvection v t)).val * g⁻¹ =
            (b (spTransvection (gspNatural D v) ((↑((multiplier a F D)⁻¹) : F) * t))).val :=
  psp_prime_field_original_long_root_transport_with_action A e (by omega) hp' hp2
    (fun _ => ha) hK

/-- Actual long-root transport and projective action in characteristic three or five. -/
theorem psp_original_long_root_transport_with_action {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) :
    letI : NeZero a := ⟨by omega⟩
    letI : A.simpleSubgroup.Normal := A.minimalNormal.1
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 ∧
        ∀ g : G, ∃ D : gsp a F,
          u.symm.trans ((MulAut.conjNormal (H := A.simpleSubgroup)
            (QuotientGroup.mk' (Subgroup.center G) g)).trans u) = conjAut a F D ∧
          ∀ (v : LongRootSpace a F) (t : F),
          g * (b (spTransvection v t)).val * g⁻¹ =
            (b (spTransvection (gspNatural D v) ((↑((multiplier a F D)⁻¹) : F) * t))).val :=
  psp_odd_prime_original_long_root_transport_with_action A e ha
    (by rcases hp with rfl|rfl <;> decide) (by omega) hK

/-- Actual long-root transport after forgetting the projective
automorphism equality. -/
theorem psp_original_long_root_transport {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) :
    letI : NeZero a := ⟨by omega⟩
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p ∧
      ∃ (u : A.simpleSubgroup ≃* StatedProj (StatedSp a F))
        (b : StatedSp a F →* socleLift A),
        Function.Surjective b ∧
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _ ∧
        b.ker ≤ SymplecticHigher.spScalars a F ∧ Nat.card b.ker ∣ 2 ∧
        ∀ g : G, ∃ D : gsp a F, ∀ (v : LongRootSpace a F) (t : F),
          g * (b (spTransvection v t)).val * g⁻¹ =
            (b (spTransvection (gspNatural D v) ((↑((multiplier a F D)⁻¹) : F) * t))).val := by
  obtain ⟨F,_,_,hF,u,b,hbs,hb,hker,hcard,h⟩ :=
    psp_original_long_root_transport_with_action A e ha hp hK
  refine ⟨F,inferInstance,inferInstance,hF,u,b,hbs,hb,hker,hcard,?_⟩
  intro g
  obtain ⟨D,_,hD⟩ := h g
  exact ⟨D,hD⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
