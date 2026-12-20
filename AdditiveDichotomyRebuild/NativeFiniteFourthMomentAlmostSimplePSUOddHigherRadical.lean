import CFSG.LieType.Steinberg.CentralExt.SUOddFieldThreeRadical
import CFSG.LieType.Steinberg.CentralExt.UnitaryField

/-! The Heisenberg radical in the Axiom antidiagonal model of odd-characteristic SU. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Matrix
open scoped Matrix commutatorElement

noncomputable section
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] {m : ℕ}
variable {σ : F ≃+* F} (hσ : ∀ x, σ (σ x) = x)

include hσ in
private theorem radParam_of_traceZero (h2 : (2 : F) ≠ 0)
    (w : Fin m → F) (c : traceZero σ) :
    IsRadParam σ (midExt w) ((c : F) - aform σ (midExt w) (midExt w) / 2) := by
  refine ⟨midExt_zero_apply _, midExt_last _, ?_⟩
  have hc := (mem_traceZero σ).1 c.property
  rw [map_sub, map_div₀, map_ofNat, map_aform σ hσ]
  field_simp [h2]
  linear_combination 2 * hc

/-- The coordinates of the radical consist of a middle vector and a trace-zero scalar. -/
def oddRadicalCoordinates (h2 : (2 : F) ≠ 0) :
    (Fin m → F) × traceZero σ ≃ radical σ hσ (m := m) := by
  let param (q : (Fin m → F) × traceZero σ) := radParam_of_traceZero hσ h2 q.1 q.2
  let Φ : (Fin m → F) × traceZero σ → radical σ hσ (m := m) := fun q =>
    ⟨eSU σ hσ (param q).2.1 (param q).2.2, _, _, param q, rfl⟩
  have hθ (q) : qθ σ (Φ q : SU σ (m + 2)) = q.1 := by
    rw [qθ_of_eq (param q).1 (mat_eSU σ hσ (param q).2.1 (param q).2.2)]
    funext j
    exact midExt_mid _ j
  have hc (q) : qc σ (Φ q : SU σ (m + 2)) =
      (q.2 : F) - aform σ (midExt q.1) (midExt q.1) / 2 :=
    qc_of_eq (param q).1 (mat_eSU σ hσ (param q).2.1 (param q).2.2)
  refine Equiv.ofBijective Φ ⟨fun q q' h => ?_, fun g => ?_⟩
  · have h1 : q.1 = q'.1 := by rw [← hθ q, ← hθ q', h]
    have h2 := hc q
    rw [h, hc q', h1] at h2
    exact Prod.ext h1 (Subtype.ext (sub_left_inj.mp h2).symm)
  · let w := qθ σ (g : SU σ (m + 2))
    let a := aform σ (midExt w) (midExt w)
    have ht : qc σ (g : SU σ (m + 2)) + a / 2 ∈ traceZero σ := by
      rw [mem_traceZero σ, map_add, map_div₀, map_ofNat]
      rw [show σ a = a from map_aform σ hσ _ _]
      have hg : qc σ (g : SU σ (m + 2)) + σ (qc σ (g : SU σ (m + 2))) + a = 0 :=
        trace_qc g.property
      field_simp [h2]
      linear_combination 2 * hg
    refine ⟨(w, ⟨_, ht⟩), Subtype.ext (eq_of_qθ_qc (Φ _).2 g.2 (hθ _) ?_)⟩
    rw [hc]
    dsimp
    ring

private theorem exists_qθ_eq (h2 : (2 : F) ≠ 0) (w : Fin m → F) :
    ∃ x : radical σ hσ (m := m), qθ σ x.val = w := by
  have h := radParam_of_traceZero hσ h2 w 0
  refine ⟨⟨eSU σ hσ h.2.1 h.2.2, _, _, h, rfl⟩, ?_⟩
  rw [qθ_of_eq h.1 (mat_eSU σ hσ h.2.1 h.2.2)]
  funext j
  exact midExt_mid _ _

/-- The top-right entry identifies the root subgroup with the additive trace-zero line. -/
def rootCoordinate : center0 σ hσ (m := m) ≃* Multiplicative (traceZero σ) := by
  let Φ : center0 σ hσ (m := m) →* Multiplicative (traceZero σ) :=
    { toFun := fun z => Multiplicative.ofAdd
        ⟨qc σ z.val, (mem_traceZero σ).2 (trace_qc_of_mem_center0 z.property)⟩
      map_one' := Subtype.ext qc_one
      map_mul' := fun z z' => Subtype.ext (qc_mul_of_mem_center0 z.property z'.property.1) }
  refine MulEquiv.ofBijective Φ ⟨?_, ?_⟩
  · intro z z' h
    have hc := congrArg (fun t : Multiplicative (traceZero σ) => (t.toAdd : F)) h
    apply Subtype.ext
    exact eq_of_qθ_qc z.2.1 z'.2.1 (z.2.2.trans z'.2.2.symm) hc
  · intro c
    have hc : IsRadParam σ (0 : Fin (m + 2) → F) (c.toAdd : F) := by
      refine ⟨rfl, rfl, ?_⟩
      simpa [aform_zero_left] using (mem_traceZero σ).1 c.toAdd.property
    let g := eSU σ hσ hc.2.1 hc.2.2
    have hmat := mat_eSU σ hσ hc.2.1 hc.2.2
    refine ⟨⟨g, ⟨_, _, hc, hmat⟩, ?_⟩, Subtype.ext (qc_of_eq hc.1 hmat)⟩
    simpa using qθ_of_eq hc.1 hmat

theorem rootCoordinate_apply (z : center0 σ hσ (m := m)) :
    ((rootCoordinate hσ z).toAdd : F) = qc σ z.val := rfl

private theorem midExt_single (i : Fin m) (c : F) :
    midExt (Pi.single i c) = Pi.single (mid i) c := by
  funext j
  by_cases hj : j ∈ Set.range (mid (m := m))
  · obtain ⟨k, rfl⟩ := hj
    rw [midExt_mid]
    by_cases hk : k = i
    · subst k
      simp
    · have hmid : mid k ≠ mid i := fun h => hk (mid_injective h)
      simp only [Pi.single_eq_of_ne hk,Pi.single_eq_of_ne hmid]
  · have hne : j ≠ mid i := fun h => hj ⟨i, h.symm⟩
    rw [Pi.single_eq_of_ne hne]
    have hj' : ¬ (0 < (j : ℕ) ∧ (j : ℕ) < m+1) :=
      fun h => hj (mem_range_mid.mpr h)
    rw [midExt,dite_eq_right hj']

theorem aform_midExt_right_surjective {w : Fin m → F} (hw : w ≠ 0) :
    Function.Surjective (fun v : Fin m → F => aform σ (midExt w) (midExt v)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  intro t
  refine ⟨Pi.single (Fin.rev i) (t / σ (w i)), ?_⟩
  change aform σ (midExt w) (midExt (Pi.single (Fin.rev i) (t / σ (w i)))) = t
  rw [midExt_single, aform, antidiag_mulVec]
  have hv : (fun j => (Pi.single (mid (Fin.rev i)) (t / σ (w i)) : Fin (m+2) → F)
      (Fin.rev j)) = Pi.single (mid i) (t / σ (w i)) := by
    funext j
    by_cases h : j = mid i
    · subst j
      simp [rev_mid]
    · have hh : Fin.rev j ≠ mid (Fin.rev i) := by
        rw [← rev_mid]
        exact fun he => h (Fin.rev_injective he)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hh]
  rw [hv, dotProduct_single, midExt_mid, mul_div_cancel₀]
  exact fun h => hi (σ.injective (by simpa using h))

/-- Every element away from the root center has its commutators cover that center. -/
theorem radical_exists_commutator_eq_of_trace
    (hθ : Function.Surjective (fun x : radical σ hσ (m := m) => qθ σ x.val))
    (hskew : ∀ c ∈ traceZero σ, ∃ t : F, t-σ t=c)
    (x : radical σ hσ (m := m)) (hx : qθ σ x.val ≠ 0) (z : center0 σ hσ (m := m)) :
    ∃ y : radical σ hσ (m := m), (⁅y, x⁆ : radical σ hσ (m := m)).val = z.val := by
  have hz : qc σ z.val ∈ traceZero σ := (mem_traceZero σ).2 (trace_qc_of_mem_center0 z.property)
  obtain ⟨t,ht⟩ := hskew _ hz
  obtain ⟨w, hw⟩ := aform_midExt_right_surjective (σ := σ) hx t
  change aform σ (midExt (qθ σ x.val)) (midExt w) = t at hw
  obtain ⟨y,hy⟩ := hθ w
  change qθ σ y.val = w at hy
  have hdiff : aform σ (midExt (qθ σ x.val)) (midExt w) -
      aform σ (midExt w) (midExt (qθ σ x.val)) = qc σ z.val := by
    rw [← map_aform σ hσ (midExt (qθ σ x.val)) (midExt w), hw,ht]
  have hxy : y.val * x.val = z.val * (x.val * y.val) := by
    apply eq_of_qθ_qc (mul_mem y.2 x.2) (mul_mem z.2.1 (mul_mem x.2 y.2))
    · rw [qθ_mul y.2 x.2, qθ_mul z.2.1 (mul_mem x.2 y.2), z.2.2, zero_add,
        qθ_mul x.2 y.2, add_comm]
    · rw [qc_mul y.2 x.2, qc_mul_of_mem_center0 z.2 (mul_mem x.2 y.2), qc_mul x.2 y.2, hy]
      linear_combination hdiff
  refine ⟨y, ?_⟩
  change y.val * x.val * y.val⁻¹ * x.val⁻¹ = z.val
  rw [hxy]
  group

/-- The odd-field trace section is scalar division by two. -/
theorem radical_exists_commutator_eq (h2 : (2 : F) ≠ 0)
    (x : radical σ hσ (m := m)) (hx : qθ σ x.val ≠ 0) (z : center0 σ hσ (m := m)) :
    ∃ y : radical σ hσ (m := m), (⁅y, x⁆ : radical σ hσ (m := m)).val = z.val := by
  apply radical_exists_commutator_eq_of_trace hσ (exists_qθ_eq hσ h2) _ x hx z
  intro c hc
  refine ⟨c/2,?_⟩
  rw [mem_traceZero] at hc
  rw [map_div₀,map_ofNat]
  field_simp [h2]
  linear_combination -hc

theorem mem_center_radical_iff_of_trace [Nontrivial (traceZero σ)]
    (hθ : Function.Surjective (fun x : radical σ hσ (m := m) => qθ σ x.val))
    (hskew : ∀ c ∈ traceZero σ, ∃ t : F, t-σ t=c)
    (x : radical σ hσ (m := m)) :
    x ∈ Subgroup.center (radical σ hσ (m := m)) ↔ qθ σ x.val = 0 := by
  constructor
  · intro hx
    by_contra h
    letI : Nontrivial (center0 σ hσ (m := m)) :=
      (rootCoordinate (m := m) hσ).symm.injective.nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : center0 σ hσ (m := m))
    obtain ⟨y, hy⟩ := radical_exists_commutator_eq_of_trace hσ hθ hskew x h z
    have hcomm := Subgroup.mem_center_iff.mp hx y
    rw [commutatorElement_eq_one_iff_mul_comm.mpr hcomm] at hy
    exact hz (Subtype.ext hy.symm)
  · intro hx
    apply Subgroup.mem_center_iff.mpr
    exact fun y => Subtype.ext (center0_comm ⟨x.2, hx⟩ y.2).symm

/-- The center of the Axiom radical is the long root, with no choice of generators. -/
def radicalCenterEquivRoot_of_trace [Nontrivial (traceZero σ)]
    (hθ : Function.Surjective (fun x : radical σ hσ (m := m) => qθ σ x.val))
    (hskew : ∀ c ∈ traceZero σ, ∃ t : F, t-σ t=c) :
    Subgroup.center (radical σ hσ (m := m)) ≃* center0 σ hσ (m := m) where
  toFun x := ⟨x.val.val, x.val.property, (mem_center_radical_iff_of_trace hσ hθ hskew x.val).mp x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, (mem_center_radical_iff_of_trace hσ hθ hskew _).mpr x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem mem_center_radical_iff [Nontrivial (traceZero σ)] (h2 : (2 : F) ≠ 0)
    (x : radical σ hσ (m := m)) :
    x ∈ Subgroup.center (radical σ hσ (m := m)) ↔ qθ σ x.val = 0 := by
  apply mem_center_radical_iff_of_trace hσ (exists_qθ_eq hσ h2) _ x
  intro c hc
  refine ⟨c/2,?_⟩
  rw [mem_traceZero] at hc
  rw [map_div₀,map_ofNat]
  field_simp [h2]
  linear_combination -hc

/-- The center of the Axiom radical is the long root, with no choice of generators. -/
def radicalCenterEquivRoot [Nontrivial (traceZero σ)] (h2 : (2 : F) ≠ 0) :
    Subgroup.center (radical σ hσ (m := m)) ≃* center0 σ hσ (m := m) where
  toFun x := ⟨x.val.val, x.val.property, (mem_center_radical_iff hσ h2 x.val).mp x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, (mem_center_radical_iff hσ h2 _).mpr x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
