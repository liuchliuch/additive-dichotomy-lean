import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingUnsignedQuotient
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleArithmetic
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSpectralQuotient

/-! The actual symmetric-traceless constituent must have one of the
three nonconstant unsigned triple dimensions. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module NativeResidualAlmostSimple FiniteMomentCommutant Representation
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem choose_two_three_real (n : ℕ) (h : 2 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) ∧
      6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h₂ := Nat.descFactorial_eq_factorial_mul_choose n 2
  have h₃ := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h₂ h₃
  norm_num at h₂ h₃
  constructor
  · have he := congrArg (fun t : ℕ => (t : ℝ)) h₂
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at he
    nlinarith
  · have he := congrArg (fun t : ℕ => (t : ℝ)) h₃
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at he
    nlinarith

private theorem unsigned_shape_grows (n : ℕ) (hn : 8 ≤ n) :
    n < n.choose 2 ∧ n.choose 2 < n.choose 3 := by
  obtain ⟨h₂,h₃⟩ := choose_two_three_real n (by omega)
  have hN : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) * ((n : ℝ) - 3) := mul_pos (by linarith) (by linarith)
  have hb : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 5) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨by exact_mod_cast (show (n : ℝ) < n.choose 2 by nlinarith),
    by exact_mod_cast (show (n.choose 2 : ℝ) < n.choose 3 by nlinarith)⟩

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

/-- The actual symmetric-traceless dimension of an odd orthogonal
moment-three alternating socle is in the unsigned triple spectrum. -/
theorem alternating_formFixed_dimension_unsigned_of_form_sign
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 5 ≤ Fintype.card ι) (hPlus : ∀ x, alternatingCycleTracelessPlus s ρ x ≠ 0)
    (B : MatUnit ι)
    {t : ℝ} (hts : t = 1 ∨ t = -1)
    (hSym : (B : Mat ι).transpose = (t : ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    TripleUnsignedDegree (n : ℝ)
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + t) / 2 - 1) := by
  classical
  let σ := (subsetRelabelRepresentation n 3).comp s.conjugation
  let τ := (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation
  let T := unsignedSubsetWalk n 3
  have ht : T ∈ commutant σ := by
    apply (mem_commutant_iff σ T).mpr
    intro g
    exact (unsignedTriple_walk_commutes n (s.conjugation g)).symm
  have hC : finrank ℂ (commutant σ) ≤ 4 := by
    apply le_trans (Submodule.finrank_mono (t :=
      commutant ((subsetRelabelRepresentation n 3).comp (alternatingGroup (Fin n)).subtype)) ?_)
      (finrank_unsignedTriple_alternating_commutant_le_four hn)
    intro X hx
    apply (mem_commutant_iff _ _).mpr
    intro g
    have h := (mem_commutant_iff σ X).mp hx (s.lift g)
    change X.comp (subsetRelabelRepresentation n 3 (s.conjugation (s.lift g))) =
      (subsetRelabelRepresentation n 3 (s.conjugation (s.lift g))).comp X at h
    rw [s.conjugation_lift] at h
    exact h
  let v : Fin 4 → ℂ := ![3*((n:ℂ)-2), 2*((n:ℂ)-3), (n:ℂ)-4, 0]
  have hN : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv : Function.Injective v := by
    intro i j h
    have he := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> norm_num [v] at he ⊢ <;> linarith
  obtain ⟨ha,hb⟩ := unsigned_shape_grows n hn
  have hEig (i : Fin 4) : ∃ x : SubsetVector n 3, x ≠ 0 ∧ T x = v i • x := by
    have hp : 0 < finrank ℂ (T.eigenspace (v i)) := by
      change 0 < finrank ℂ ((unsignedSubsetWalk n 3).eigenspace (v i))
      rw [unsignedTriple_finrank_eigenspace n hn]
      change 0 < (if v i = v 0 then 1 else if v i = v 1 then n - 1
        else if v i = v 2 then n.choose 2 - n else if v i = v 3 then n.choose 3 - n.choose 2 else 0)
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl | rfl
      · rw [ite_eq_left rfl]
        decide
      · rw [ite_eq_right (hv.ne (show (1 : Fin 4) ≠ 0 by decide)), ite_eq_left rfl]
        omega
      · rw [ite_eq_right (hv.ne (show (2 : Fin 4) ≠ 0 by decide)),
          ite_eq_right (hv.ne (show (2 : Fin 4) ≠ 1 by decide)), ite_eq_left rfl]
        omega
      · rw [ite_eq_right (hv.ne (show (3 : Fin 4) ≠ 0 by decide)),
          ite_eq_right (hv.ne (show (3 : Fin 4) ≠ 1 by decide)),
          ite_eq_right (hv.ne (show (3 : Fin 4) ≠ 2 by decide)), ite_eq_left rfl]
        omega
    let : Nontrivial (T.eigenspace (v i)) := Module.finrank_pos_iff.mp hp
    obtain ⟨x,hx⟩ := exists_ne (0 : T.eigenspace (v i))
    exact ⟨x.val, fun h => hx (Subtype.ext h), Module.End.mem_eigenspace_iff.mp x.property⟩
  have hPoly (S : Module.End ℂ (SubsetVector n 3)) (hS : S ∈ commutant σ) :=
    exists_polynomial_of_small_commutant σ T ht v hv hEig (by simpa using hC) S hS
  have htc : (t : ℂ) = 1 ∨ (t : ℂ) = -1 := by
    rcases hts with rfl | rfl <;> simp
  let : IsIrreducible τ := formFixedTraceless_irreducible_of_moment_three ρ (by omega) B
    htc hSym hB hm
  obtain ⟨F,hF⟩ := unsignedTriple_surjects_onto_form_fixed_of_form_sign s ρ hn (by omega) hPlus B hts hSym hB hm
  let : Nontrivial (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toSubmodule :=
    CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible τ ‹_›
  obtain ⟨lam,⟨E⟩⟩ := irreducible_quotient_equiv_eigenspace_of_polynomial_commutant σ τ T ht hPoly F hF
  have he := E.finrank_eq
  change finrank ℂ (formFixedTraceless B) = finrank ℂ ((unsignedSubsetWalk n 3).eigenspace lam) at he
  rw [unsignedTriple_finrank_eigenspace n hn] at he
  have hD := congrArg Complex.re (finrank_formFixedTraceless B (s := (t : ℂ)) (by
    rcases htc with h | h <;> rw [h] <;> norm_num) hSym)
  simp only [Complex.natCast_re, Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.add_re,
    Complex.natCast_im, Complex.one_re, Complex.ofReal_re] at hD
  norm_num at hD
  have hdR : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have htR : (-1 : ℝ) ≤ t := by rcases hts with rfl | rfl <;> norm_num
  have hprod : (5 : ℝ)*4 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + t) :=
    mul_le_mul hdR (by linarith) (by norm_num) (by positivity)
  obtain ⟨h₂,h₃⟩ := choose_two_three_real n (by omega)
  change _ = (if lam = v 0 then 1 else if lam = v 1 then n - 1 else if lam = v 2 then n.choose 2 - n
    else if lam = v 3 then n.choose 3 - n.choose 2 else 0) at he
  rcases (show lam = v 0 ∨ lam ≠ v 0 by exact em _) with h0 | h0
  · rw [ite_eq_left h0] at he
    rw [he] at hD
    norm_num at hD
    nlinarith
  by_cases h1 : lam = v 1
  · rw [ite_eq_right h0, ite_eq_left h1] at he
    rw [he, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hD
    exact Or.inl (by nlinarith)
  by_cases h2 : lam = v 2
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] at he
    rw [he, Nat.cast_sub ha.le] at hD
    exact Or.inr (Or.inl (by nlinarith))
  by_cases h3 : lam = v 3
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at he
    rw [he, Nat.cast_sub hb.le] at hD
    exact Or.inr (Or.inr (by nlinarith))
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at he
    rw [he] at hD
    norm_num at hD
    nlinarith


theorem alternating_formFixed_dimension_unsigned
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 5 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι))
    (hf : Function.Injective ρ) (B : MatUnit ι)
    (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    TripleUnsignedDegree (n : ℝ)
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 - 1) := by
  exact alternating_formFixed_dimension_unsigned_of_form_sign s ρ hn hd (alternatingCycleTracelessPlus_ne_zero s ρ (by omega) ho hf) B (t := 1) (Or.inl rfl)
    (by simpa only [Complex.ofReal_one,one_smul] using hSym) hB hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
