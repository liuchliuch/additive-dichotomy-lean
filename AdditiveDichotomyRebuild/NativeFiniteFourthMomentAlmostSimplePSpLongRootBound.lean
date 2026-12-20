import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointIncidence
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointCommute
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPointProjectorMap
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSpectrumArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpDyadicSmall
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLineRadical
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpCenterWeights
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! Averaging over represented long-root subgroups gives one matrix per
natural projective line. The fourth-moment-two condition bounds the
original degree by the number of these lines. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

section Matrices

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] {a : ℕ}

def rootAverage (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (v : LongRootSpace a F) : Mat ι :=
  (Fintype.card F : ℂ)⁻¹ • ∑ t : F, (ρ (β (spTransvection v t))).val

theorem rootAverage_smul (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : StatedSp a F →* G)
    (v : LongRootSpace a F) {s : F} (hs : s ≠ 0) : rootAverage ρ β (s • v) = rootAverage ρ β v := by
  unfold rootAverage
  simp_rw [CFSG.RankThree.PartOne.CTP.spTransvection_smul]
  congr 1
  exact Function.Bijective.sum_comp (Equiv.mulLeft₀ (s*s) (mul_ne_zero hs hs)).bijective
    (fun t : F => (ρ (β (spTransvection v t))).val)

theorem rootAverage_conjugates_permutation (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (g : G) (v w : LongRootSpace a F) (e : Equiv.Perm F)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w (e t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (rootAverage ρ β v) = rootAverage ρ β w := by
  let u := matrixUnitHom ρ
  have ht (t : F) : conjugationRepresentation u g (ρ (β (spTransvection v t))).val =
      (ρ (β (spTransvection w (e t)))).val := by
    change (u g : Mat ι) * (u (β (spTransvection v t)) : Mat ι) * (↑(u g)⁻¹ : Mat ι) =
      (u (β (spTransvection w (e t))) : Mat ι)
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, h]
  unfold rootAverage
  change conjugationRepresentation u g _ = _
  simp only [map_smul, map_sum, ht]
  congr 1
  exact e.bijective.sum_comp
    (fun t : F => (ρ (β (spTransvection w t))).val)

private theorem rootAverage_conjugates (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (β : StatedSp a F →* G) (g : G) (v w : LongRootSpace a F) (c : Fˣ)
    (h : ∀ t : F, g * β (spTransvection v t) * g⁻¹ = β (spTransvection w ((c : F) * t))) :
    conjugationRepresentation (matrixUnitHom ρ) g (rootAverage ρ β v) = rootAverage ρ β w :=
  rootAverage_conjugates_permutation ρ β g v w (Equiv.mulLeft₀ (c : F) c.ne_zero) h

def traceFree [Nonempty ι] (M : Mat ι) : TraceZero ι :=
  ⟨M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1, by
    change Matrix.trace (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]⟩

theorem traceFree_conjugation [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (g : G) (M : Mat ι) :
    conjugationRepresentation (matrixUnitHom ρ) g (traceFree M).val =
      (traceFree (conjugationRepresentation (matrixUnitHom ρ) g M)).val := by
  let u := matrixUnitHom ρ
  let L := conjugationRepresentation u g
  have h1 : L 1 = 1 := by
    change (u g : Mat ι) * 1 * (↑(u g)⁻¹ : Mat ι) = 1
    rw [mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have htr : Matrix.trace (L M) = Matrix.trace M := Matrix.trace_units_conj (u g) M
  change L (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1) =
    L M - (Matrix.trace (L M) / (Fintype.card ι : ℂ)) • 1
  rw [map_sub, map_smul, h1, htr]

theorem rootAverage_not_scalar_of_center_invariants {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hP : IsPGroup p P) (hZ : 1 < Nat.card (Subgroup.center P))
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
    (b : StatedSp a F →* socleLift A) (hb : Nat.card b.ker ∣ 2)
    (f : P →* StatedSp a F) (hf : Function.Injective f)
    (c : F → Subgroup.center P) (hc : Function.Bijective c) (v : LongRootSpace a F)
    (hvc : ∀ t : F, f (c t).val = spTransvection v t)
    (hbot : Representation.invariants
      ((MultiplicityBellForms.representation ((ρ.comp ((socleLift A).subtype.comp b)).comp f)).comp
        (Subgroup.center P).subtype) ≠ ⊥) :
    ∀ z : ℂ, rootAverage ρ ((socleLift A).subtype.comp b) v ≠ z • 1 := by
  classical
  let β := (socleLift A).subtype.comp b
  let α := (ρ.comp β).comp f
  let τ := MultiplicityBellForms.representation α
  have hinj : Function.Injective τ := by
    have hi : Function.Injective (b.comp f) := injective_comp_odd_pGroup hp2 hP f hf b hb
    intro x y h
    exact hi (Subtype.ext (hρ (Subtype.ext (Matrix.toLin'.injective h))))
  let Z := Subgroup.center P
  let η : Representation ℂ Z (ι → ℂ) := τ.comp Z.subtype
  have hη : Function.Injective η := hinj.comp Subtype.val_injective
  have htop : η.invariants ≠ ⊤ := by
    intro h
    have : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp hZ
    obtain ⟨z, hz⟩ := exists_ne (1 : Z)
    apply hz (hη ?_)
    rw [map_one]
    apply LinearMap.ext
    intro x
    have hx : x ∈ η.invariants := h.symm ▸ Submodule.mem_top
    exact hx z
  let : Fintype Z := Fintype.ofFinite Z
  let : Invertible (Fintype.card Z : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let e : F ≃ Z := Equiv.ofBijective c hc
  have hCard : Fintype.card F = Fintype.card Z := Fintype.card_congr e
  have hS : (∑ t : F, η (c t)) = ∑ z : Z, η z := e.bijective.sum_comp _
  have hA : Matrix.toLin' (rootAverage ρ β v) = η.averageMap := by
    have hcoord (t : F) : Matrix.toLin' (ρ (β (spTransvection v t))).val = η (c t) := by
      change _ = Matrix.toLin' (ρ (β (f (c t).val))).val
      rw [hvc]
    unfold rootAverage
    rw [map_smul, map_sum]
    simp only [hcoord, Representation.averageMap, GroupAlgebra.average,
      map_smul, map_sum, Representation.asAlgebraHom_of, invOf_eq_inv, hS,
      hCard]
  intro z hz
  have hAvg : η.averageMap = z • (1 : Module.End ℂ (ι → ℂ)) := by
    rw [← hA, hz, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
  have hbot' : η.invariants ≠ ⊥ := hbot
  obtain ⟨x, hx, hx0⟩ := (η.invariants.ne_bot_iff).mp hbot' 
  have hfix := η.averageMap_id x hx
  rw [hAvg] at hfix
  have hz1 : z = 1 := smul_left_injective ℂ hx0 (by simpa using hfix)
  have he : η.averageMap = 1 := by rw [hAvg, hz1, one_smul]
  apply htop
  apply eq_top_iff.mpr
  intro y _
  have hy := η.averageMap_invariant y
  rw [he, Module.End.one_apply] at hy
  exact hy

private theorem rootAverage_not_scalar {P : Type*} [Group P] [Finite P]
    {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hP : CFSG.IsExtraspecialPGroup p P) (hcard : Nat.card P = p ^ (1 + 2 * r))
    (hnd : ¬ p^r ∣ Fintype.card ι) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
    (b : StatedSp a F →* socleLift A) (hb : Nat.card b.ker ∣ 2)
    (f : P →* StatedSp a F) (hf : Function.Injective f)
    (c : F → Subgroup.center P) (hc : Function.Bijective c) (v : LongRootSpace a F)
    (hvc : ∀ t : F, f (c t).val = spTransvection v t) :
    ∀ z : ℂ, rootAverage ρ ((socleLift A).subtype.comp b) v ≠ z • 1 := by
  have hZ : 1 < Nat.card (Subgroup.center P) := by
    rw [hP.2.2.2]
    exact (Fact.out : p.Prime).one_lt
  apply rootAverage_not_scalar_of_center_invariants hp2 hP.1 hZ ρ hρ b hb f hf c hc v hvc
  apply extraspecial_invariants_ne_bot_of_pow_not_dvd hP hcard
  simpa only [Module.finrank_fintype_fun_eq_card] using hnd

end Matrices

theorem span_eq_top_of_irreducible_orbit {G V I : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ] {x : V} (hx : x ≠ 0)
    (f : I → V) (hf : ∀ g, σ g x ∈ Set.range f) : Submodule.span ℂ (Set.range f) = ⊤ := by
  let S : Set V := Set.range fun g : G => σ g x
  let U : Subrepresentation σ := ⟨Submodule.span ℂ S, by
    intro g v hv
    refine Submodule.span_induction (p := fun w _ => σ g w ∈ Submodule.span ℂ S) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun c _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ c ha) hv
    rintro _ ⟨h, rfl⟩
    apply Submodule.subset_span
    exact ⟨g * h, by change σ (g * h) x = σ g (σ h x); rw [map_mul]; rfl⟩⟩
  have hU : U ≠ ⊥ := by
    intro h
    apply hx
    have hxU : x ∈ U := Submodule.subset_span ⟨1, by change σ 1 x = x; rw [map_one]; rfl⟩
    rw [h] at hxU
    change x ∈ (⊥ : Submodule ℂ V) at hxU
    simpa using hxU
  have ht : U = ⊤ := (eq_bot_or_eq_top U).resolve_left hU
  have he : Submodule.span ℂ S = ⊤ := congrArg Subrepresentation.toSubmodule ht
  have hsub : S ⊆ Set.range f := by rintro _ ⟨g, rfl⟩; exact hf g
  apply top_unique
  rw [← he]
  exact Submodule.span_mono hsub

/-- An actual source of fourth moment two and degree prime to the
defining odd prime has a trace-zero dimension bounded by the number of
natural projective lines of its symplectic socle. -/
theorem psp_higher_moment_two_longRoot_bound {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p ∣ Fintype.card ι) :
    (Fintype.card ι ^ 2 - 1) * (p - 1) ≤ p ^ (2 * a) - 1 := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp' : p.Prime := by rcases hp with rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hp'⟩
  have hp2 : p ≠ 2 := by omega
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F, _, _, hF, -, b, -, -, -, hb, htr⟩ := psp_original_long_root_transport A e ha hp hK
  have := Fintype.ofFinite F
  let V := LongRootSpace a F
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0, by omega⟩
  let v : V := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he : v i = (0 : F) := congrFun h i
    exact one_ne_zero (by simpa only [v, Pi.single_eq_same] using he)
  obtain ⟨P, _, _, hP, hPcard, f, c, hf, hc, hvc⟩ :=
    statedSp_point_radical_center_parameter (by omega) hp' hp2 hF hv
  have hndPow : ¬ p^(a-1) ∣ Fintype.card ι :=
    fun h => hnd ((dvd_pow_self p (by omega : a-1 ≠ 0)).trans h)
  let β := (socleLift A).subtype.comp b
  let x : TraceZero ι := traceFree (rootAverage ρ β v)
  have hx : x ≠ 0 := by
    intro h
    have he : rootAverage ρ β v = (Matrix.trace (rootAverage ρ β v) / (Fintype.card ι : ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    exact rootAverage_not_scalar hp2 hP hPcard hndPow ρ hρ b hb f hf c hc v hvc _ he
  let σ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  have : IsIrreducible σ := traceZero_irreducible ρ hd hm
  let L : Projectivization F V → TraceZero ι :=
    Projectivization.lift (fun w => traceFree (rootAverage ρ β w.val)) (by
      intro s t k h
      have hk : k ≠ 0 := by rintro rfl; exact s.property (by simpa using h)
      have h' : s.val = k • t.val := h
      rw [h', rootAverage_smul ρ β t.val hk])
  have horb (g : G) : σ g x ∈ Set.range L := by
    obtain ⟨D, hD⟩ := htr g
    let w := gspNatural D v
    let c := (multiplier a F D)⁻¹
    have hw : w ≠ 0 := fun hz => hv ((gspNatural D).injective (hz.trans (map_zero _).symm))
    have hwc (t : F) : g * β (spTransvection v t) * g⁻¹ =
        β (spTransvection w ((c : F) * t)) := hD v t
    refine ⟨Projectivization.mk F w hw, ?_⟩
    change traceFree (rootAverage ρ β w) = σ g (traceFree (rootAverage ρ β v))
    apply Subtype.ext
    change (traceFree (rootAverage ρ β w)).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (rootAverage ρ β v)).val
    rw [traceFree_conjugation ρ g, rootAverage_conjugates ρ β g v w c hwc]
  let : Fintype (Projectivization F V) := Fintype.ofFinite _
  have dim : finrank ℂ (TraceZero ι) ≤ Nat.card (Projectivization F V) := by
    rw [Nat.card_eq_fintype_card]
    exact finrank_le_of_span_eq_top (span_eq_top_of_irreducible_orbit σ hx L horb)
  change finrank ℂ (TraceZero ι) ≤ _ at dim
  rw [finrank_traceZero] at dim
  have hCard : Nat.card V = p ^ (2 * a) := by
    change Nat.card ((Fin a ⊕ Fin a) → F) = _
    rw [Nat.card_fun, Nat.card_sum, Nat.card_fin, hF]
    congr 1
    omega
  have hl := Projectivization.card F V
  rw [hCard, hF] at hl
  exact hl ▸ Nat.mul_le_mul_right (p - 1) dim

/-- The higher-rank PSp alternatives over three and five are excluded
in the original fourth-moment-two action at dyadic degrees 16–64. -/
theorem no_psp_higher_small_dyadic_socle_of_moment_two {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hj6 : j ≤ 6) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) : False := by
  have hp' : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hnd : ¬ p ∣ Fintype.card ι := by
    rw [hd]
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h)
    omega
  obtain ⟨rfl, h | h⟩ := psp_higher_moment_two_dyadic_small_candidates ρ hρ hm hj hj6 hd A e ha hp hK
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    have h2 : 2 ≤ Fintype.card ι := by rw [hd]; decide
    have he := psp_higher_moment_two_longRoot_bound ρ hρ h2 hm A e ha hp hK hnd
    rw [hd] at he
    exact (by decide : ¬ (_ ≤ _)) he

def linearPointPermutation {F : Type} [Field F] {a : ℕ}
    (v : LongRootSpace a F ≃ₗ[F] LongRootSpace a F) : Equiv.Perm (SpPoint a F) where
  toFun x := ⟨x.line.map v.toLinearMap,
    (Submodule.equivMapOfInjective _ v.injective x.line).finrank_eq.symm.trans x.finrank_line⟩
  invFun x := ⟨x.line.map v.symm.toLinearMap,
    (Submodule.equivMapOfInjective _ v.symm.injective x.line).finrank_eq.symm.trans x.finrank_line⟩
  left_inv x := SpPoint.ext (by
    have h : v.symm.toLinearMap.comp v.toLinearMap = LinearMap.id :=
      LinearMap.ext v.symm_apply_apply
    change (x.line.map v.toLinearMap).map v.symm.toLinearMap = x.line
    rw [← Submodule.map_comp, h, Submodule.map_id])
  right_inv x := SpPoint.ext (by
    have h : v.toLinearMap.comp v.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext v.apply_symm_apply
    change (x.line.map v.symm.toLinearMap).map v.toLinearMap = x.line
    rw [← Submodule.map_comp, h, Submodule.map_id])

theorem linearPointPermutation_ofVec {F : Type} [Field F] {a : ℕ}
    (v : LongRootSpace a F ≃ₗ[F] LongRootSpace a F) (x : LongRootSpace a F) (hx : x ≠ 0) :
    linearPointPermutation v (SpPoint.ofVec x hx) =
      SpPoint.ofVec (v x) (fun h => hx (v.injective (h.trans (map_zero v).symm))) := by
  apply SpPoint.ext
  change (Submodule.span F {x}).map v.toLinearMap = Submodule.span F {v x}
  rw [Submodule.map_span, Set.image_singleton]
  rfl

theorem invariant_eq_zero_of_irreducible {G W : Type*}
    [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) [IsIrreducible σ] (hW : 1 < finrank ℂ W)
    (x : W) (hx : ∀ g, σ g x = x) : x = 0 := by
  by_contra hne
  let S : Subrepresentation σ := ⟨Submodule.span ℂ {x}, fun g y hy => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)⟩
  have hS : S ≠ ⊥ := by
    intro h
    apply hne
    have hm : x ∈ S := Submodule.mem_span_singleton_self x
    rw [h] at hm
    change x ∈ (⊥ : Submodule ℂ W) at hm
    simpa using hm
  have hs := congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top S).resolve_left hS)
  change Submodule.span ℂ {x} = ⊤ at hs
  have hf := finrank_span_singleton (K := ℂ) hne
  rw [hs, finrank_top] at hf
  omega

/-- The unsigned point spectrum of a spanning, zero-sum orbit of
the actual natural symplectic points. -/
theorem psp_point_trace_cases_of_spanning_orbit {F : Type} [Field F] [Fintype F] {a : ℕ}
    [Fintype (SpPoint a F)] [DecidableEq (SpPoint a F)]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ha : 2 ≤ a) (σ : Representation ℂ (StatedSp a F) W)
    (L : SpPoint a F → W) (hS : ∀ s x, L (s • x) = σ s (L x))
    (hspan : Submodule.span ℂ (Set.range L) = ⊤) (hsum : ∑ x, L x = 0)
    (hW : 0 < finrank ℂ W) :
    let x := (Nat.card F : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((Nat.card F : ℂ) - 1)
    let D := (finrank ℂ W : ℂ)
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  classical
  let X := SpPoint a F
  obtain ⟨Q,hQQ,hQJ,htrQ,hAQ⟩ := point_orbit_projection σ L hS hspan hsum
  obtain ⟨u,w,z,hcoords⟩ := spPoint_invariant_matrix_coefficients (ha) Q hAQ
  have hQ : Q = u • 1 + w • pointIncidence a F + z • rankThreeAllOnes X := by
    ext x y
    rw [hcoords]
    simp [Matrix.one_apply, pointIncidence_row_apply, rankThreeAllOnes]
  have hdg (x : X) : pointIncidence a F x x = 1 := by simp
  obtain ⟨hOrth,hNonorth⟩ := (symplectic_projective_orbits (r := a) (K := F)).2.2.2 (by omega)
  obtain ⟨x,y,hxy,hO⟩ := hOrth
  obtain ⟨x',y',hxy',hNO⟩ := hNonorth
  let : Nonempty X := ⟨x⟩
  let q := (Nat.card F : ℂ)
  have hN : (Fintype.card X : ℂ) = pointCount F (2 * a) := by
    rw [Fintype.card_eq_nat_card]
    exact pointCount_all
  have hδ : (Fintype.card X : ℂ) - pointCount F (2*a-1) = q^(a-1) * q^a := by
    have he : pointCount F (2*a) = q^(2*a-1) + pointCount F (2*a-1) := by
      conv_lhs => rw [show 2*a=(2*a-1)+1 by omega]
      exact pointCount_succ (2*a-1)
    rw [hN, he, add_sub_cancel_right, ← pow_add]
    congr 1
    omega
  have hAA : pointIncidence a F * pointIncidence a F =
      (q^(a-1))^2 • 1 + pointCount F (2*a-2) • rankThreeAllOnes X := by
    have h := pointIncidence_mul_self (K := F) (r := a) (by omega)
    change _ = _ • (1 : Matrix X X ℂ) + _ • rankThreeAllOnes X at h
    rw [show 2*a-2=(a-1)*2 by omega, pow_mul] at h
    simpa only [show (a-1)*2=2*a-2 by omega] using h
  have htr0 : Q.trace ≠ 0 := by
    rw [htrQ]
    exact Nat.cast_ne_zero.mpr hW.ne'
  have hcases := point_projection_trace_cases (pointIncidence a F) Q
    (pointCount F (2*a-1)) (pointCount F (2*a-2)) (q^(a-1)) (q^a) u w z hdg
    ⟨x,y,hxy,by simp [pointIncidence_row_apply, hO]⟩
    ⟨x',y',hxy',by simp [pointIncidence_row_apply, hNO]⟩
    (pointIncidence_mul_allOnes (r := a) (K := F)) (pointAllOnes_mul_incidence (r := a) (K := F))
    hAA hδ hQ hQQ hQJ htr0
  dsimp only
  dsimp only [q] at hcases
  rw [htrQ, hN, pointCount, show 2*a=a*2 by omega, pow_mul] at hcases
  exact hcases

/-- Every nontrivial irreducible component that contains the actual
traceless long-root averages has one of the rank-three point traces. -/
theorem psp_odd_prime_point_trace_cases_of_component {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp' : p.Prime) (hp2 : p ≠ 2)
    (hsmall : p = 3 → 3 ≤ a) (hK : LieModel K .PSp a p 1) (hnd : ¬ p^(a-1) ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  classical
  have : Fact p.Prime := ⟨hp'⟩
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F, _, _, hF, u, b, -, -, -, hb, htr⟩ :=
    psp_prime_field_original_long_root_transport_with_action A e ha hp' hp2 hsmall hK
  let : Fintype F := Fintype.ofFinite F
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0, by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he : v i = (0 : F) := congrFun h i
    exact one_ne_zero (by simpa only [v, Pi.single_eq_same] using he)
  have : Nonempty X := ⟨SpPoint.ofVec v hv⟩
  obtain ⟨P, _, _, hP, hPcard, f, c, hf, hc, hvc⟩ :=
    statedSp_point_radical_center_parameter (by omega) hp' hp2 hF hv
  let β := (socleLift A).subtype.comp b
  let σ := W.toRepresentation
  let avg (v : LongRootSpace a F) : W.toSubmodule :=
    ⟨(traceFree (rootAverage ρ β v)).val, hmem β v⟩
  let L : X → W.toSubmodule := fun z => avg (Classical.choose z.exists_ofVec)
  have hL (w : LongRootSpace a F) (hw : w ≠ 0) :
      L (SpPoint.ofVec w hw) = avg w := by
    let z := Classical.choose (SpPoint.ofVec w hw).exists_ofVec
    obtain ⟨hz, hzw⟩ := Classical.choose_spec (SpPoint.ofVec w hw).exists_ofVec
    have hmem : z ∈ Submodule.span F {w} := by
      change z ∈ (SpPoint.ofVec w hw).line
      rw [hzw]
      exact Submodule.mem_span_singleton_self z
    obtain ⟨k, hkw⟩ := Submodule.mem_span_singleton.mp hmem
    have hk : k ≠ 0 := by rintro rfl; exact hz (hkw.symm.trans (zero_smul F w))
    apply Subtype.ext
    change (traceFree (rootAverage ρ β z)).val = (traceFree (rootAverage ρ β w)).val
    rw [← hkw, rootAverage_smul ρ β w hk]
  have hne : L (SpPoint.ofVec v hv) ≠ 0 := by
    rw [hL]
    intro h
    have he : rootAverage ρ β v = (Matrix.trace (rootAverage ρ β v) / (Fintype.card ι : ℂ)) • 1 :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    exact rootAverage_not_scalar hp2 hP hPcard hnd ρ hρ b hb f hf c hc v hvc _ he
  have hG (g : G) : ∃ u : Equiv.Perm X, ∀ x : X, σ g (L x) = L (u x) := by
    obtain ⟨u, _, hu⟩ := htr g
    refine ⟨linearPointPermutation (gspNatural u), ?_⟩
    intro x
    obtain ⟨w, hw, rfl⟩ := x.exists_ofVec
    rw [linearPointPermutation_ofVec, hL, hL]
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree (rootAverage ρ β w)).val =
      (traceFree (rootAverage ρ β (gspNatural u w))).val
    rw [traceFree_conjugation ρ g (rootAverage ρ β w),
      rootAverage_conjugates ρ β g w (gspNatural u w) (multiplier a F u)⁻¹ (hu w)]
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ := span_eq_top_of_irreducible_orbit σ hne L (by
    intro g
    obtain ⟨u, hu⟩ := hG g
    exact ⟨u (SpPoint.ofVec v hv), (hu _).symm⟩)
  have hsum : ∑ x : X, L x = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    obtain ⟨u,hu⟩ := hG g
    rw [map_sum]
    simp only [hu]
    exact u.bijective.sum_comp L)
  have hS (s : StatedSp a F) (x : X) : L (s • x) = σ (β s) (L x) := by
    obtain ⟨w,hw,rfl⟩ := x.exists_ofVec
    rw [smul_ofVec, hL, hL]
    apply Subtype.ext
    change (traceFree (rootAverage ρ β (spAct s w))).val =
      conjugationRepresentation (matrixUnitHom ρ) (β s) (traceFree (rootAverage ρ β w)).val
    rw [traceFree_conjugation ρ (β s) (rootAverage ρ β w)]
    have ht (t : F) : β s * β (spTransvection w t) * (β s)⁻¹ =
        β (spTransvection (spEnd s w) ((1 : Fˣ).val * t)) := by
      have he := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj s w t)
      rw [map_mul, map_mul, map_inv] at he
      simpa only [Units.val_one, one_mul] using he
    rw [rootAverage_conjugates ρ β (β s) w (spEnd s w) 1 ht]
    rw [show spAct s w = spEnd s w from rfl]
  have hc := psp_point_trace_cases_of_spanning_orbit (by omega : 2 ≤ a) (σ.comp β) L hS
    hspan hsum (Nat.zero_lt_of_lt hW)
  dsimp only at hc ⊢
  rwa [hF] at hc

/-- Point traces over the defining fields of orders three and five. -/
theorem psp_higher_point_trace_cases_of_component_of_pow_not_dvd {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p^(a-1) ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x :=
  psp_odd_prime_point_trace_cases_of_component ρ hρ W hW hmem A e (by omega)
    (by rcases hp with rfl|rfl <;> decide) (by omega) (fun _ => ha) hK hnd

/-- Point traces for an actual component at a degree prime to the
defining prime. -/
theorem psp_higher_point_trace_cases_of_component {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (finrank ℂ W.toSubmodule : ℂ)
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x :=
  psp_higher_point_trace_cases_of_component_of_pow_not_dvd ρ hρ W hW hmem A e ha hp hK
    (fun h => hnd ((dvd_pow_self p (by omega : a-1 ≠ 0)).trans h))

/-- The actual trace-zero representation at moment two is a quotient
of the long-root point orbit. Its dimension satisfies one of the three
rank-three projection trace formulas. -/
theorem psp_odd_prime_moment_two_point_trace_cases {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsmall : p = 3 → 3 ≤ a) (hK : LieModel K .PSp a p 1) (hnd : ¬ p ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) ^ 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let T := traceZeroSubrepresentation (matrixUnitHom ρ)
  have : IsIrreducible T.toRepresentation := traceZero_irreducible ρ hd hm
  have hT : 1 < finrank ℂ T.toSubmodule := by
    change 1 < finrank ℂ (TraceZero ι)
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    norm_num at this
    omega
  have hc := psp_odd_prime_point_trace_cases_of_component ρ hρ T hT
    (fun β v => (traceFree (rootAverage ρ β v)).property) A e ha hp hp2 hsmall hK
    (fun h => hnd ((dvd_pow_self p (by omega : a-1 ≠ 0)).trans h))
  have hx : (finrank ℂ T.toSubmodule : ℂ) = (Fintype.card ι : ℂ)^2 - 1 := by
    change (finrank ℂ (TraceZero ι) : ℂ) = _
    rw [finrank_traceZero, Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    norm_num
  dsimp only at hc ⊢
  rwa [hx] at hc

/-- The moment-two point traces over the defining fields of orders three and five. -/
theorem psp_higher_moment_two_point_trace_cases {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) (hnd : ¬ p ∣ Fintype.card ι) :
    let x := (p : ℂ) ^ a
    let N := (x ^ 2 - 1) / ((p : ℂ) - 1)
    let D := (Fintype.card ι : ℂ) ^ 2 - 1
    D = N - 1 ∨ 2 * D = N - 1 + x ∨ 2 * D = N - 1 - x :=
  psp_odd_prime_moment_two_point_trace_cases ρ hρ hd hm A e (by omega)
    (by rcases hp with rfl|rfl <;> decide) (by omega) (fun _ => ha) hK hnd

/-- For all ranks \(a≥3\), the actual odd-prime symplectic socles over
three and five are excluded from dyadic fourth-moment-two actions. -/
theorem no_psp_higher_dyadic_socle_of_moment_two {G ι : Type*}
    [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {j : ℕ} (hj : 4 ≤ j) (hd : Fintype.card ι = 2 ^ j)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 3 ≤ a) (hp : p = 3 ∨ p = 5)
    (hK : LieModel K .PSp a p 1) : False := by
  have hp' : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hnd : ¬ p ∣ Fintype.card ι := by
    rw [hd]
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h)
    omega
  have h2 : 2 ≤ Fintype.card ι := by
    rw [hd, ← pow_one 2]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hcases := psp_higher_moment_two_point_trace_cases ρ hρ h2 hm A e ha hp hK hnd
  dsimp only at hcases
  rw [hd, Nat.cast_pow, Nat.cast_ofNat] at hcases
  exact no_dyadic_psp_point_trace_cases hp ha hj hcases

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
