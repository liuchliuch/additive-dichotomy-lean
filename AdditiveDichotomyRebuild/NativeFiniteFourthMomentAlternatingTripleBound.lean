import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleOperators

/-! The size of the actual alternating point set is constrained by
the unsigned 3-cycle operators in both odd-dimensional moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv NativeResidualAlmostSimple
open NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open CFSG.AlternatingAutomorphism
open Representation Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem AlternatingThreeCycles.support_surjective {n : ℕ} :
    Function.Surjective (AlternatingThreeCycles.support (n := n)) := by
  intro t
  obtain ⟨c, hc, hs⟩ := exists_isThreeCycle_support_eq t.property
  refine ⟨⟨⟨c, Equiv.Perm.mem_alternatingGroup.mpr hc.sign⟩, hc⟩, ?_⟩
  exact Subtype.ext hs

instance (n : ℕ) : Fintype (AlternatingTriples n) := inferInstanceAs (Fintype {s : Finset (Fin n) // s.card = 3})

theorem card_alternatingTriples (n : ℕ) :
    Fintype.card (AlternatingTriples n) = n.choose 3 := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3
  let e : AlternatingTriples n ≃ U :=
    ⟨fun t => ⟨t.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.property⟩⟩,
     fun t => ⟨t.val, (Finset.mem_powersetCard.mp t.property).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem span_cycles_eq_top {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (c : G →* Perm (Fin n))
    (f : AlternatingThreeCycles n → V)
    (hcov : ∀ g x, σ g (f x) = f (x.conjugate (c g)))
    (hn : ∃ x, f x ≠ 0) :
    Submodule.span ℂ (Set.range f) = ⊤ := by
  let S : Set V := Set.range f
  let P : Subrepresentation σ := ⟨Submodule.span ℂ S, by
    intro g v hv
    refine Submodule.span_induction (p := fun w _ => σ g w ∈ Submodule.span ℂ S) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun a _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ a ha) hv
    rintro _ ⟨x, rfl⟩
    rw [hcov]
    exact Submodule.subset_span ⟨_, rfl⟩⟩
  have hP : P ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hn
    intro hb
    have hp : f x ∈ P := Submodule.subset_span ⟨x, rfl⟩
    rw [hb] at hp
    exact hx (show f x ∈ (⊥ : Submodule ℂ V) from hp)
  have ht : P = ⊤ := (eq_bot_or_eq_top P).resolve_left hP
  exact congrArg Subrepresentation.toSubmodule ht

private theorem finrank_le_choose_three_of_unsigned_cycles {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (c : G →* Perm (Fin n))
    (f : AlternatingThreeCycles n → V)
    (hrev : ∀ x, f x.reverse = f x)
    (hcov : ∀ g x, σ g (f x) = f (x.conjugate (c g)))
    (hn : ∃ x, f x ≠ 0) :
    finrank ℂ V ≤ n.choose 3 := by
  classical
  have hspan := span_cycles_eq_top σ c f hcov hn
  choose representative hrep using (AlternatingThreeCycles.support_surjective (n := n))
  let F : AlternatingTriples n → V := fun x => f (representative x)
  have hS : Set.range f ⊆ Set.range F := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x.support, ?_⟩
    rcases AlternatingThreeCycles.same_support (hrep x.support).symm with h | h
    · change f (representative x.support) = f x
      rw [h]
    · change f (representative x.support) = f x
      rw [h, hrev]
  rw [← card_alternatingTriples n]
  apply finrank_le_of_span_eq_top
  exact top_unique (hspan ▸ Submodule.span_mono hS)

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

theorem threeCycles_nonempty (hn : 5 ≤ n) : Nonempty (AlternatingThreeCycles n) := by
  have h : 3 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using (show 3 ≤ n by omega)
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa only [Finset.card_univ] using h)
  obtain ⟨x, -⟩ := AlternatingThreeCycles.support_surjective ⟨t, ht⟩
  exact ⟨x⟩

theorem alternating_tracelessPlus_reverse
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (x : AlternatingThreeCycles n) :
    alternatingCycleTracelessPlus s ρ x.reverse = alternatingCycleTracelessPlus s ρ x := by
  apply Subtype.ext
  change alternatingCyclePlus s ρ x.reverse - _ • (1 : Mat ι) =
    alternatingCyclePlus s ρ x - _ • (1 : Mat ι)
  rw [alternatingCyclePlus_reverse]

theorem alternating_tracelessPlus_conjugation
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (g : G) (x : AlternatingThreeCycles n) :
    conjugationRepresentation (matrixUnitHom ρ) g (alternatingCycleTracelessPlus s ρ x).val =
      (alternatingCycleTracelessPlus s ρ (x.conjugate (s.conjugation g))).val := by
  let u := matrixUnitHom ρ g
  let L := conjugationRepresentation (matrixUnitHom ρ) g
  have h₁ : L 1 = 1 := by
    change (u : Mat ι) * 1 * (↑u⁻¹ : Mat ι) = 1
    rw [mul_one]
    exact u.val_inv
  have h := alternatingCyclePlus_conjugate s ρ g x
  have ht := congrArg Matrix.trace h
  change Matrix.trace ((u : Mat ι) * alternatingCyclePlus s ρ x * (↑u⁻¹ : Mat ι)) = _ at ht
  rw [Matrix.trace_units_conj] at ht
  change L (alternatingCyclePlus s ρ x -
      (Matrix.trace (alternatingCyclePlus s ρ x) / (Fintype.card ι : ℂ)) • 1) = _
  rw [map_sub, map_smul, h₁]
  change L (alternatingCyclePlus s ρ x) - _ • 1 =
    alternatingCyclePlus s ρ (x.conjugate (s.conjugation g)) - _ • 1
  rw [h, ht]

/-- In moment two, the actual projective trace-zero action is spanned by
the unsigned 3-cycle operators. -/
theorem alternating_degree_sq_sub_one_le_choose_three
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 2 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι))
    (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    Fintype.card ι ^ 2 - 1 ≤ n.choose 3 := by
  let σ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  let : IsIrreducible σ := traceZero_irreducible ρ hd hm
  rw [← finrank_traceZero]
  refine finrank_le_choose_three_of_unsigned_cycles σ s.conjugation (alternatingCycleTracelessPlus s ρ)
    (alternating_tracelessPlus_reverse s ρ) ?_ ?_
  · intro g x
    exact Subtype.ext (alternating_tracelessPlus_conjugation s ρ g x)
  · obtain ⟨x⟩ := threeCycles_nonempty (n := n) (by omega)
    exact ⟨x, alternatingCycleTracelessPlus_ne_zero s ρ (by omega) ho hf x⟩

/-- In the orthogonal moment-three case, the same unsigned operators
span the actual irreducible symmetric-traceless constituent. -/
theorem alternating_symmetric_traceless_le_choose_three
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 3 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι))
    (hf : Function.Injective ρ) (B : MatUnit ι)
    (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 - 1 ≤ n.choose 3 := by
  let σ := (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation
  have hSym' : (B : Mat ι).transpose = (1 : ℂ) • (B : Mat ι) := by rwa [one_smul]
  let : IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B
    (Or.inl rfl) hSym' hB hm
  let F : AlternatingThreeCycles n → formFixedTraceless B := fun x =>
    ⟨(alternatingCycleTracelessPlus s ρ x).val, (alternatingCycle_in_form_constituents s ρ B hB x).1⟩
  have hdim : finrank ℂ (formFixedTraceless B) ≤ n.choose 3 := by
    apply finrank_le_choose_three_of_unsigned_cycles σ s.conjugation F
    · intro x
      exact Subtype.ext (congrArg (fun v : TraceZero ι => v.val) (alternating_tracelessPlus_reverse s ρ x))
    · intro g x
      exact Subtype.ext (alternating_tracelessPlus_conjugation s ρ g x)
    · obtain ⟨x⟩ := threeCycles_nonempty (n := n) (by omega)
      exact ⟨x, fun he => alternatingCycleTracelessPlus_ne_zero s ρ (by omega) ho hf x
        (Subtype.ext (congrArg (fun v : formFixedTraceless B => v.val) he))⟩
  have h := finrank_formFixedTraceless B (s := 1) (by norm_num) hSym'
  have hreal := congrArg Complex.re h
  push_cast at hreal
  simp only [Complex.add_re, Complex.sub_re, Complex.div_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im] at hreal
  norm_num at hreal
  have hh : ((finrank ℂ (formFixedTraceless B) : ℕ) : ℝ) ≤ n.choose 3 := by exact_mod_cast hdim
  nlinarith

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
