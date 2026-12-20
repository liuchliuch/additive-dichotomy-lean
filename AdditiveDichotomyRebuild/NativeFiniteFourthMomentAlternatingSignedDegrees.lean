import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedCommutant
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedQuotient
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingUnsignedDegrees

/-! The skew constituent is an irreducible quotient of the actual signed
triple action, so its dimension is one of the two signed ranks. Combined
with the unsigned spectrum this excludes the orthogonal alternating case. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Module Representation FiniteMomentCommutant
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

private theorem signed_projection_ker (n : ℕ) :
    (signedTripleProjection n).eigenspace 0 = (signedTripleProjection n).ker := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, zero_smul]

private theorem signed_projection_range (n : ℕ) :
    (signedTripleProjection n).eigenspace 1 = (signedTripleProjection n).range := by
  ext x
  rw [Module.End.mem_eigenspace_iff, one_smul, LinearMap.mem_range]
  constructor
  · exact fun h => ⟨x,h⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.congr_fun (signedTripleProjection_idempotent n) y

private theorem signed_projection_finrank_ker {n : ℕ} (hn : 0 < n) :
    finrank ℂ (signedTripleProjection n).ker = (n - 1).choose 2 := by
  have h := (signedTripleProjection_finranks n hn).2
  have hnEq : n = (n - 1) + 1 := by omega
  have hc : n.choose 3 = (n - 1).choose 2 + (n - 1).choose 3 := calc
    n.choose 3 = ((n - 1) + 1).choose 3 := congrArg (fun m : ℕ => m.choose 3) hnEq
    _ = _ := Nat.choose_succ_succ _ _
  rw [hc] at h
  omega

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

/-- The actual skew-adjoint irreducible constituent at orthogonal moment
three has one of the two signed triple dimensions. -/
theorem alternating_formAntiFixed_dimension_signed_of_form_sign
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 5 ≤ Fintype.card ι)
    (hf : Function.Injective ρ) (B : MatUnit ι)
    {t : ℝ} (hts : t = 1 ∨ t = -1)
    (hSym : (B : Mat ι).transpose = (t : ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    TripleSignedDegree (n : ℝ)
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - t) / 2) := by
  classical
  let σ := (signedTripleRepresentation n).comp s.conjugation
  let τ := (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation
  let P := signedTripleProjection n
  have hp : P ∈ commutant σ := by
    apply (mem_commutant_iff σ P).mpr
    intro g
    exact (signedTripleProjection_commutes (s.conjugation g)).symm
  have hC : finrank ℂ (commutant σ) ≤ 2 := by
    apply le_trans (Submodule.finrank_mono (t :=
      commutant ((signedTripleRepresentation n).comp (alternatingGroup (Fin n)).subtype)) ?_)
      (finrank_signedTriple_alternating_commutant_le_two hn)
    intro X hx
    apply (mem_commutant_iff _ _).mpr
    intro g
    have h := (mem_commutant_iff σ X).mp hx (s.lift g)
    change X.comp (signedTripleRepresentation n (s.conjugation (s.lift g))) =
      (signedTripleRepresentation n (s.conjugation (s.lift g))).comp X at h
    rw [s.conjugation_lift] at h
    exact h
  let v : Fin 2 → ℂ := ![0,1]
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
  have hEig (i : Fin 2) : ∃ x : SignedTriplesSpace n, x ≠ 0 ∧ P x = v i • x := by
    have he : 0 < finrank ℂ (P.eigenspace (v i)) := by
      fin_cases i
      · change 0 < finrank ℂ ((signedTripleProjection n).eigenspace 0)
        rw [signed_projection_ker, signed_projection_finrank_ker (by omega : 0 < n)]
        exact Nat.choose_pos (by omega)
      · change 0 < finrank ℂ ((signedTripleProjection n).eigenspace 1)
        rw [signed_projection_range, (signedTripleProjection_finranks n (by omega)).1]
        exact Nat.choose_pos (by omega)
    let : Nontrivial (P.eigenspace (v i)) := Module.finrank_pos_iff.mp he
    obtain ⟨x,hx⟩ := exists_ne (0 : P.eigenspace (v i))
    exact ⟨x.val, fun h => hx (Subtype.ext h), Module.End.mem_eigenspace_iff.mp x.property⟩
  have hPoly (S : Module.End ℂ (SignedTriplesSpace n)) (hS : S ∈ commutant σ) :=
    exists_polynomial_of_small_commutant σ P hp v hv hEig (by simpa using hC) S hS
  have htc : (t : ℂ) = 1 ∨ (t : ℂ) = -1 := by
    rcases hts with rfl | rfl <;> simp
  let : IsIrreducible τ := formAntiFixed_irreducible_of_moment_three ρ (by omega) B
    htc hSym hB hm
  obtain ⟨F,hF⟩ := signedTriple_surjects_onto_form_antiFixed_of_form_sign s ρ hn (by omega) hf B hts hSym hB hm
  let : Nontrivial (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toSubmodule :=
    CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible τ ‹_›
  obtain ⟨c,⟨E⟩⟩ := irreducible_quotient_equiv_eigenspace_of_polynomial_commutant σ τ P hp hPoly F hF
  obtain ⟨w,hw⟩ := exists_ne (0 : (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toSubmodule)
  let x := E w
  have hx : x.val ≠ 0 := by
    intro h
    have hEq : x = 0 := Subtype.ext h
    apply hw
    exact E.injective (hEq.trans E.map_zero.symm)
  have hPx : P x.val = c • x.val := Module.End.mem_eigenspace_iff.mp x.property
  have he := LinearMap.congr_fun (signedTripleProjection_idempotent n) x.val
  change P (P x.val) = P x.val at he
  rw [hPx, map_smul, hPx, smul_smul] at he
  have hscalar : c * c = c := smul_left_injective ℂ hx he
  have hc : c = 0 ∨ c = 1 := by
    have h : c * (c - 1) = 0 := by rw [mul_sub, hscalar, mul_one, sub_self]
    exact (mul_eq_zero.mp h).imp id sub_eq_zero.mp
  have hdimit := E.finrank_eq
  change finrank ℂ (formAntiFixed B) = finrank ℂ ((signedTripleProjection n).eigenspace c) at hdimit
  have hfD := congrArg Complex.re (finrank_formAntiFixed B (s := (t : ℂ)) (by
    rcases htc with h | h <;> rw [h] <;> norm_num) hSym)
  simp only [Complex.natCast_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
    Complex.natCast_im, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im] at hfD
  norm_num at hfD
  obtain ⟨h₂,h₃⟩ := choose_two_three_real (n - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h₂ h₃
  rcases hc with rfl | rfl
  · rw [signed_projection_ker, signed_projection_finrank_ker (by omega : 0 < n)] at hdimit
    rw [hdimit] at hfD
    exact Or.inl (by nlinarith)
  · rw [signed_projection_range,(signedTripleProjection_finranks n (by omega)).1] at hdimit
    rw [hdimit] at hfD
    exact Or.inr (by nlinarith)


theorem alternating_formAntiFixed_dimension_signed
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 5 ≤ Fintype.card ι)
    (hf : Function.Injective ρ) (B : MatUnit ι)
    (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    TripleSignedDegree (n : ℝ)
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) / 2) := by
  exact alternating_formAntiFixed_dimension_signed_of_form_sign s ρ hn hd hf B (t := 1) (Or.inl rfl)
    (by simpa only [Complex.ofReal_one,one_smul] using hSym) hB hm

end

/-- An actual faithful odd-dimensional orthogonal moment-three image
of degree at least 32 has no alternating simple socle. -/
theorem no_alternating_socle_of_moment_three_odd
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (ho : Odd (Fintype.card ι)) (hd : 32 ≤ Fintype.card ι)
    (B : MatUnit ι) (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {n : ℕ}
    (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  have hlt : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4 := by rw [hm]; norm_num
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_cases hn : 8 ≤ n
  · obtain ⟨s⟩ := nonempty_alternatingSocleLift_odd ρ hf hlt ho A hn e
    have hU := alternating_formFixed_dimension_unsigned s ρ hn (by omega) ho hf B hSym hB hm
    have hS := alternating_formAntiFixed_dimension_signed s ρ hn (by omega) hf B hSym hB hm
    exact triple_orthogonal_dimensions_incompatible (by exact_mod_cast hn)
      (by exact_mod_cast (show 5 ≤ Fintype.card ι by omega)) hU hS
  · exact no_small_alternating_socle_of_small_fourth_moment ρ hlt hd A (by omega) e

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
