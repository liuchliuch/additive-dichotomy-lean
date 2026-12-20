import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixed

/-! In the moment-three case the adjoint and the scalar-trace operator
exhaust the ordinary conjugation commutant together with the identity. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem one_lt_finrank_formFixedTraceless (B : MatUnit ι) (hd : 3 ≤ Fintype.card ι)
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    1 < finrank ℂ (formFixedTraceless B) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hF := finrank_formFixedTraceless B hs2 hB
  have h : 2 * ((finrank ℂ (formFixedTraceless B) : ℂ) + 1) =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + s) := by
    linear_combination 2 * hF
  rcases hs with rfl | rfl
  · have hnat : 2 * (finrank ℂ (formFixedTraceless B) + 1) =
        Fintype.card ι * (Fintype.card ι + 1) := by exact_mod_cast h
    have hsize := Nat.mul_le_mul hd (show 4 ≤ Fintype.card ι + 1 by omega)
    omega
  · have he : ((Fintype.card ι - 1 : ℕ) : ℂ) = (Fintype.card ι : ℂ) + (-1 : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one, sub_eq_add_neg]
    rw [← he] at h
    have hnat : 2 * (finrank ℂ (formFixedTraceless B) + 1) =
        Fintype.card ι * (Fintype.card ι - 1) := by exact_mod_cast h
    have hsize := Nat.mul_le_mul hd (show 2 ≤ Fintype.card ι - 1 by omega)
    omega

private theorem formAdjoint_has_negative (B : MatUnit ι) (hd : 3 ≤ Fintype.card ι)
    {s : ℂ} (hs : s = 1 ∨ s = -1) (hi : Function.Involutive (formAdjoint B))
    (hB : (B : Mat ι).transpose = s • (B : Mat ι)) :
    ∃ y : Mat ι, y ≠ 0 ∧ formAdjoint B y = -y := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hne : formAdjoint B ≠ LinearMap.id := by
    intro h
    have hdim := linearTrace_formAdjoint B hs2 hB
    rw [h, LinearMap.trace_id, finrank_matrix, finrank_self, mul_one, Nat.cast_mul] at hdim
    have hp : (Fintype.card ι : ℂ) = s :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdim
    rcases hs with rfl | rfl
    · have he : Fintype.card ι = 1 := by exact_mod_cast hp
      omega
    · have he : (Fintype.card ι : ℤ) = -1 := by exact_mod_cast hp
      omega
  obtain ⟨x,hx⟩ : ∃ x, formAdjoint B x ≠ x := by
    by_contra! h
    exact hne (LinearMap.ext h)
  refine ⟨x - formAdjoint B x, sub_ne_zero.mpr hx.symm, ?_⟩
  rw [map_sub, hi, neg_sub]

private theorem formTraceScalar_mem_commutant (u : G →* MatUnit ι) :
    (formTraceScalar (ι := ι)) ∈ commutant (conjugationRepresentation u) := by
  rw [mem_commutant_iff]
  intro g
  apply LinearMap.ext
  intro M
  change formTraceScalar (conjugationRepresentation u g M) =
    conjugationRepresentation u g (formTraceScalar M)
  have hone : conjugationRepresentation u g (1 : Mat ι) = 1 := by
    change (u g : Mat ι) * 1 * (↑(u g)⁻¹ : Mat ι) = 1
    rw [Matrix.mul_one]
    exact (u g).val_inv
  have ht : Matrix.trace (conjugationRepresentation u g M) = Matrix.trace M :=
    Matrix.trace_units_conj (u g) M
  rw [formTraceScalar_apply, formTraceScalar_apply, ht, map_smul, hone]

private theorem form_end_coefficients [Nonempty ι] (B : MatUnit ι)
    {x y : Mat ι} (hx : x ∈ formFixedTraceless B) (hx0 : x ≠ 0)
    (hy : formAdjoint B y = - y) (hy0 : y ≠ 0)
    {a b c : ℂ} (h : a • (LinearMap.id : Module.End ℂ (Mat ι)) +
      b • formAdjoint B + c • formTraceScalar = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨hxt,hxa⟩ := (mem_formFixedTraceless _ _).mp hx
  have hyt : Matrix.trace y = 0 := by
    have htr := formAdjoint_trace B y
    rw [hy, Matrix.trace_neg] at htr
    linear_combination (-1/2) * htr
  have hP : a + b = 0 := by
    have he := LinearMap.congr_fun h x
    change a • x + b • formAdjoint B x + c • formTraceScalar x = 0 at he
    rw [hxa, formTraceScalar_apply, hxt, mul_zero, zero_smul, smul_zero, add_zero, ← add_smul] at he
    exact (smul_eq_zero.mp he).resolve_right hx0
  have hM : a - b = 0 := by
    have he := LinearMap.congr_fun h y
    change a • y + b • formAdjoint B y + c • formTraceScalar y = 0 at he
    rw [hy, formTraceScalar_apply, hyt, mul_zero, zero_smul, smul_zero, add_zero,
      smul_neg, ← sub_eq_add_neg, ← sub_smul] at he
    exact (smul_eq_zero.mp he).resolve_right hy0
  have ha : a = 0 := by linear_combination (hP+hM)/2
  have hb : b = 0 := by linear_combination (hP-hM)/2
  have hc : c = 0 := by
    have he := LinearMap.congr_fun h (1 : Mat ι)
    change a • (1 : Mat ι) + b • formAdjoint B 1 + c • formTraceScalar 1 = 0 at he
    rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add, formTraceScalar_one] at he
    exact (smul_eq_zero.mp he).resolve_right one_ne_zero
  exact ⟨ha,hb,hc⟩

/-- The three actual operators spanning the conjugation commutant at moment three. -/
theorem moment_three_form_commutant_eq_span [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : MatUnit ι) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Submodule.span ℂ (Set.range (![LinearMap.id, formAdjoint B, formTraceScalar] : Fin 3 →
      Module.End ℂ (Mat ι))) = commutant (conjugationRepresentation (matrixUnitHom ρ)) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hi := formAdjoint_involutive B hs2 hsB
  let u := matrixUnitHom ρ
  let σ := conjugationRepresentation u
  let W := formFixedTracelessSubrep u B hB
  have hw : 1 < finrank ℂ W.toSubmodule := one_lt_finrank_formFixedTraceless B hd hs hsB
  have : Nontrivial W.toSubmodule := Module.finrank_pos_iff.mp (show
    0 < finrank ℂ W.toSubmodule from Nat.zero_lt_of_lt hw)
  obtain ⟨x, hx⟩ := exists_ne (0 : W.toSubmodule)
  have hx0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨y,hy0,hy⟩ := formAdjoint_has_negative B hd hs hi hsB
  let e : Fin 3 → Module.End ℂ (Mat ι) := ![LinearMap.id, formAdjoint B, formTraceScalar]
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have ht : c 0 • (LinearMap.id : Module.End ℂ (Mat ι)) +
        c 1 • formAdjoint B + c 2 • formTraceScalar = 0 := by
      simpa [e, Fin.sum_univ_three, add_assoc] using hc
    obtain ⟨h0,h1,h2⟩ := form_end_coefficients B x.property hx0 hy hy0 ht
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hθ : formAdjoint B ∈ commutant σ := by
    rw [mem_commutant_iff]
    intro g
    exact LinearMap.ext (formAdjoint_conjugation u B hB g)
  have hT : formTraceScalar ∈ commutant σ := formTraceScalar_mem_commutant u
  have hI : (LinearMap.id : Module.End ℂ (Mat ι)) ∈ commutant σ := by
    rw [mem_commutant_iff]
    intro g
    simp
  change Submodule.span ℂ (Set.range e) = commutant σ
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro Z ⟨i,rfl⟩
    fin_cases i
    · exact hI
    · exact hθ
    · exact hT
  · have hdim := moment_eq_conjugation_commutant_finrank u
      (fun g => ⟨(ρ g).property.1, (ρ g).property.2⟩)
    change FiniteMoment.fourthMoment (fun g => (ρ g).val) = (finrank ℂ (commutant σ) : ℝ) at hdim
    rw [hm] at hdim
    have hc : finrank ℂ (commutant σ) = 3 := by exact_mod_cast hdim.symm
    rw [finrank_span_eq_card hli, Fintype.card_fin, hc]

/-- An equivariantly complemented subspace on which the two form operators
act by scalars has irreducible restriction at moment three. -/
theorem isIrreducible_of_form_commutant_eq_span [Fintype G]
    {u : G →* MatUnit ι} (B : MatUnit ι)
    (hsp : Submodule.span ℂ (Set.range (![LinearMap.id, formAdjoint B, formTraceScalar] :
      Fin 3 → Module.End ℂ (Mat ι))) = commutant (conjugationRepresentation u))
    (W : Subrepresentation (conjugationRepresentation u)) [Nontrivial W.toSubmodule]
    (P : Module.End ℂ (Mat ι)) (hp : LinearMap.IsProj W.toSubmodule P)
    (hP : P ∈ commutant (conjugationRepresentation u)) (s : ℂ)
    (hfix : ∀ v : W.toSubmodule, formAdjoint B v.val = s • v.val)
    (htrace : ∀ v : W.toSubmodule, formTraceScalar v.val = 0) :
    IsIrreducible W.toRepresentation := by
  classical
  let σ := conjugationRepresentation u
  let τ := W.toRepresentation
  let e : Fin 3 → Module.End ℂ (Mat ι) := ![LinearMap.id, formAdjoint B, formTraceScalar]
  change Submodule.span ℂ (Set.range e) = commutant σ at hsp
  let q : Mat ι →ₗ[ℂ] W.toSubmodule := P.codRestrict _ hp.map_mem
  have hq (g : G) (v : Mat ι) : q (σ g v) = τ g (q v) := by
    apply Subtype.ext
    exact LinearMap.congr_fun ((mem_commutant_iff σ P).mp hP g) v
  have hq_id (v : W.toSubmodule) : q v.val = v := Subtype.ext (hp.map_id v.val v.property)
  have hle : finrank ℂ (commutant τ) ≤ 1 := by
    let idW : commutant τ := ⟨LinearMap.id, (mem_commutant_iff _ _).mpr (fun g => by simp)⟩
    apply finrank_le_one idW
    intro T
    let Z := W.toSubmodule.subtype.comp (T.val.comp q)
    have hz : Z ∈ commutant σ := by
      rw [mem_commutant_iff]
      intro g
      apply LinearMap.ext
      intro v
      change (T.val (q (σ g v))).val = σ g (T.val (q v)).val
      rw [hq]
      exact congrArg Subtype.val (LinearMap.congr_fun ((mem_commutant_iff τ T.val).mp T.property g) (q v))
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hsp.symm ▸ hz)
    have ht : c 0 • (LinearMap.id : Module.End ℂ (Mat ι)) +
        c 1 • formAdjoint B + c 2 • formTraceScalar = Z := by
      simpa [e, Fin.sum_univ_three, add_assoc] using hc
    refine ⟨c 0 + c 1 * s, Subtype.ext ?_⟩
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have he := LinearMap.congr_fun ht v.val
    change c 0 • v.val + c 1 • formAdjoint B v.val + c 2 • formTraceScalar v.val =
      (T.val (q v.val)).val at he
    rw [hfix v, htrace v, smul_zero, add_zero, smul_smul, ← add_smul, hq_id] at he
    exact he
  exact SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one τ
    (Nat.le_antisymm hle (SmallMomentIrreducibility.finrank_commutant_pos τ))

/-- At literal fourth moment three, the actual trace-zero adjoint-fixed
part of the conjugation representation is irreducible. -/
theorem formFixedTraceless_irreducible_of_moment_three [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (B : MatUnit ι) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hsB : (B : Mat ι).transpose = s • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    IsIrreducible (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let u := matrixUnitHom ρ
  let W := formFixedTracelessSubrep u B hB
  have hw : 1 < finrank ℂ W.toSubmodule := one_lt_finrank_formFixedTraceless B hd hs hsB
  have : Nontrivial W.toSubmodule := Module.finrank_pos_iff.mp
    (show 0 < finrank ℂ W.toSubmodule from Nat.zero_lt_of_lt hw)
  have hsp := moment_three_form_commutant_eq_span ρ hd B hs hsB hB hm
  let P := formFixedTracelessProjection B
  have hθ : formAdjoint B ∈ commutant (conjugationRepresentation u) := by
    rw [mem_commutant_iff]
    intro g
    exact LinearMap.ext (formAdjoint_conjugation u B hB g)
  have hI : (LinearMap.id : Module.End ℂ (Mat ι)) ∈ commutant (conjugationRepresentation u) := by
    rw [mem_commutant_iff]
    simp
  have hP : P ∈ commutant (conjugationRepresentation u) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hI hθ))
      (formTraceScalar_mem_commutant u)
  refine isIrreducible_of_form_commutant_eq_span B hsp W P
    (formFixedTracelessProjection_isProj B (formAdjoint_involutive B hs2 hsB)) hP 1 ?_ ?_
  · intro v
    rw [one_smul]
    exact ((mem_formFixedTraceless _ _).mp v.property).2
  · intro v
    rw [formTraceScalar_apply, ((mem_formFixedTraceless _ _).mp v.property).1, mul_zero, zero_smul]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
