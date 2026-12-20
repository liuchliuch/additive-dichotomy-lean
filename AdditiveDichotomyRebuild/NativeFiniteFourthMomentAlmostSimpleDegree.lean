import AdditiveDichotomyRebuild.NativePauliMomentOrbits
import AdditiveDichotomyRebuild.NativeClassTwoOperatorSystemRepresentatives
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesLiftProduct
import CFSG.FeitThompson.Representations.IrreducibleDegreeDividesOrder

/-! The trace-zero conjugation action of a finite unitary group of fourth
moment two is irreducible and descends to its actual projective quotient.
Applying CFSG's irreducible-degree divisibility theorem to this action
gives needed divisibility in the projective order, independent of the
scalar center of the original representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open FiniteMomentCommutant NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

abbrev traceMap : Mat ι →ₗ[ℂ] ℂ := Matrix.traceLinearMap ι ℂ ℂ
abbrev TraceZero (ι : Type*) [Fintype ι] := (traceMap (ι := ι)).ker

private theorem trace_conjugation (u : G →* MatUnit ι) (g : G) (A : Mat ι) :
    Matrix.trace (conjugationRepresentation u g A) = Matrix.trace A :=
  Matrix.trace_units_conj (u g) A

/-- Conjugation acts on the literal trace-zero matrices. -/
def traceZeroSubrepresentation (u : G →* MatUnit ι) :
    Subrepresentation (conjugationRepresentation u) :=
  ⟨(traceMap (ι := ι)).ker, fun g A hA => by
    change Matrix.trace (conjugationRepresentation u g A) = 0
    exact (trace_conjugation u g A).trans hA⟩

omit [DecidableEq ι] in
private theorem card_ne_zero_complex [Nonempty ι] : (Fintype.card ι : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem finrank_traceZero [Nonempty ι] :
    finrank ℂ (TraceZero ι) = Fintype.card ι ^ 2 - 1 := by
  have hsurj : Function.Surjective (traceMap (ι := ι)) := by
    intro c
    refine ⟨(c / (Fintype.card ι : ℂ)) • (1 : Mat ι), ?_⟩
    change Matrix.trace ((c / (Fintype.card ι : ℂ)) • (1 : Mat ι)) = c
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ (card_ne_zero_complex (ι := ι))]
  have h := (traceMap (ι := ι)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self,
    finrank_matrix, finrank_self, mul_one, ← pow_two] at h
  change 1 + finrank ℂ (TraceZero ι) = Fintype.card ι ^ 2 at h
  omega

private theorem traceZero_character [Nonempty ι] (u : G →* MatUnit ι) (g : G) :
    (traceZeroSubrepresentation u).toRepresentation.character g =
      (conjugationRepresentation u).character g - 1 := by
  let σ := conjugationRepresentation u
  let T := traceZeroSubrepresentation u
  let s : ℂ →ₗ[ℂ] Mat ι := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1 : Mat ι)
  let t : Mat ι →ₗ[ℂ] ℂ := (Fintype.card ι : ℂ)⁻¹ • traceMap
  have hts (c : ℂ) : t (s c) = c := by
    change (Fintype.card ι : ℂ)⁻¹ * Matrix.trace (c • (1 : Mat ι)) = c
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← mul_comm (Fintype.card ι : ℂ) c,
      ← mul_assoc, inv_mul_cancel₀ (card_ne_zero_complex (ι := ι)), one_mul]
  have htrace (A : Mat ι) : t (σ g A) = t A := by
    change (Fintype.card ι : ℂ)⁻¹ * Matrix.trace (σ g A) =
      (Fintype.card ι : ℂ)⁻¹ * Matrix.trace A
    rw [trace_conjugation]
  let r : Mat ι →ₗ[ℂ] T.toSubmodule :=
    (LinearMap.id - s.comp t).codRestrict T.toSubmodule (fun A => by
      change Matrix.trace (A - s (t A)) = 0
      rw [Matrix.trace_sub, sub_eq_zero]
      change Matrix.trace A = Matrix.trace (t A • (1 : Mat ι))
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      change _ = ((Fintype.card ι : ℂ)⁻¹ * Matrix.trace A) * _
      rw [mul_right_comm, inv_mul_cancel₀ (card_ne_zero_complex (ι := ι)), one_mul])
  have hsplit : s.comp t + T.toSubmodule.subtype.comp r = LinearMap.id := by
    apply LinearMap.ext
    intro A
    change s (t A) + (A - s (t A)) = A
    abel
  have hsc : (t.comp (σ g)).comp s = LinearMap.id := by
    apply LinearMap.ext
    intro c
    change t (σ g (s c)) = c
    rw [htrace, hts]
  have htr : (r.comp (σ g)).comp T.toSubmodule.subtype = T.toRepresentation g := by
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change σ g A.val - s (t (σ g A.val)) = σ g A.val
    have hA : Matrix.trace A.val = 0 := A.property
    have hz : t A.val = 0 := by
      change (Fintype.card ι : ℂ)⁻¹ * Matrix.trace A.val = 0
      rw [hA, mul_zero]
    rw [htrace, hz, map_zero, sub_zero]
  have h : σ.character g = 1 + T.toRepresentation.character g := by
    change LinearMap.trace ℂ (Mat ι) (σ g) = _
    conv_lhs => rw [← LinearMap.id_comp (σ g), ← hsplit]
    rw [LinearMap.add_comp, map_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    rw [LinearMap.trace_comp_comm' (t.comp (σ g)) s,
      LinearMap.trace_comp_comm' (r.comp (σ g)) T.toSubmodule.subtype, hsc, htr]
    simp [Representation.character, ← Module.End.one_eq_id]
  change T.toRepresentation.character g = σ.character g - 1
  rw [h]
  ring

private theorem unitary_hom (ρ : G →* Matrix.unitaryGroup ι ℂ) :
    ∀ g, FiniteFormExtension.IsUnitaryMatrix (matrixUnitHom ρ g : Mat ι) := fun g =>
  ⟨(ρ g).property.1, (ρ g).property.2⟩

variable [Fintype G]

/-- The non-scalar part of conjugation is an actual irreducible
representation under the original unitary fourth-moment condition. -/
theorem traceZero_irreducible (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    IsIrreducible (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let u := matrixUnitHom ρ
  let T := traceZeroSubrepresentation u
  have hfin : finrank ℂ T.toSubmodule = Fintype.card ι ^ 2 - 1 := finrank_traceZero
  have hpos : 0 < finrank ℂ T.toSubmodule := by
    rw [hfin]
    have hsq := Nat.pow_le_pow_left hd 2
    omega
  have : Nontrivial T.toSubmodule := finrank_pos_iff.mp hpos
  have h₂ : SmallMomentIrreducibility.secondMoment u = 1 :=
    SmallMomentIrreducibility.secondMoment_eq_one_of_fourthMoment_lt_four u
      (fun g => (unitary_hom ρ g).1) (by
        change FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4
        rw [hm]
        norm_num)
  let a : G → ℝ := fun g => ‖Matrix.trace (ρ g).val‖ ^ 2
  let m : ℝ := Fintype.card G
  have hmpos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hsum₂ : ∑ g : G, a g = m := by
    have h := (div_eq_iff hmpos.ne').mp h₂
    simpa only [u, matrixValue, matrixUnitHom_val, a, one_mul] using h
  have hsum₄ : ∑ g : G, a g ^ 2 = 2 * m := by
    rw [FiniteMoment.fourthMoment_eq_sum] at hm
    have h := (div_eq_iff hmpos.ne').mp hm
    simpa only [a, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h
  have hsum : ∑ g : G, (a g - 1) ^ 2 = m := by
    simp_rw [sub_sq]
    simp only [mul_one, one_pow]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum₂, hsum₄, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change 2 * m - 2 * m + m = m
    ring
  have hchar (g : G) : T.toRepresentation.character g = ((a g - 1 : ℝ) : ℂ) := by
    rw [traceZero_character]
    change LinearMap.trace ℂ (Mat ι) (conjugateLinear (u g)) - 1 = _
    rw [NativePauliNormalizerTrace.trace_adjoint_action _ (unitary_hom ρ g)]
    push_cast
    simp only [a, matrixUnitHom_val, Complex.ofReal_pow]
  have ha (g : G) : a g⁻¹ = a g := by
    change ‖Matrix.trace (matrixValue u g⁻¹)‖ ^ 2 = ‖Matrix.trace (matrixValue u g)‖ ^ 2
    rw [matrixValue_inv_eq_conjTranspose u (fun h => (unitary_hom ρ h).1),
      Matrix.trace_conjTranspose, norm_star]
  have hw (g : G) : (conjugation T.toRepresentation).character g =
      (((a g - 1) ^ 2 : ℝ) : ℂ) := by
    rw [conjugation, Representation.char_linHom, hchar, hchar, ha]
    push_cast
    ring
  apply SmallMomentIrreducibility.isIrreducible_of_finrank_commutant_eq_one
  have h := mean_character_eq_finrank (conjugation T.toRepresentation)
  simp_rw [hw, ← Complex.ofReal_sum, hsum] at h
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
  have he : (Fintype.card G : ℂ) = (m : ℂ) := by simp [m]
  rw [he, inv_mul_cancel₀ hmc] at h
  exact_mod_cast h.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
