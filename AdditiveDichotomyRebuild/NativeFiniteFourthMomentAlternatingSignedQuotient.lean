import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingSignedBasis
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleBound

/-! The actual antisymmetric 3-cycle operators give a quotient of
the actual signed triple (third exterior power) representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv Equiv.Perm Module Representation
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem signed_cycles_intertwining_surjection
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (c : G →* Perm (Fin n)) (f : AlternatingThreeCycles n → V)
    (hrev : ∀ x, f x.reverse = -f x)
    (hcov : ∀ g x, σ g (f x) = f (x.conjugate (c g)))
    (hne : ∃ x, f x ≠ 0) :
    ∃ T : IntertwiningMap ((signedTripleRepresentation n).comp c) σ,
      Function.Surjective T := by
  classical
  let b := signedTripleBasis n
  let F (t : SignedTripleIndex n) := f (cycleOfOrderedTriple (tripleIndexOrder t))
  let T := b.constr ℂ F
  let U : IntertwiningMap ((signedTripleRepresentation n).comp c) σ :=
    ⟨T, fun g => by
      apply b.ext
      intro t
      obtain ⟨q,hq,hSign⟩ := signedTripleBasis_relabel (c g) t
      change T (signedTripleRepresentation n (c g) (signedTripleBasis n t)) =
        σ g (T (b t))
      rw [hSign,Basis.constr_basis]
      change T (sign q • b (signedTripleIndexRelabel t (c g))) =
        σ g (f (cycleOfOrderedTriple (tripleIndexOrder t)))
      rw [hcov,cycleOfOrdered_conjugate, ← hq, cycleOfOrdered_reindex]
      rcases Int.units_eq_one_or (sign q) with hs | hs
      · rw [ite_eq_left hs,hs,one_smul]
        exact b.constr_basis ℂ F _
      · have hn : sign q ≠ 1 := by rw [hs]; decide
        rw [ite_eq_right hn,hrev,hs]
        have hT : T (b (signedTripleIndexRelabel t (c g))) =
            f (cycleOfOrderedTriple (tripleIndexOrder (signedTripleIndexRelabel t (c g)))) :=
          b.constr_basis ℂ F _
        rw [show (-1 : ℤˣ) • b (signedTripleIndexRelabel t (c g)) =
          -b (signedTripleIndexRelabel t (c g)) by simp [Units.smul_def], map_neg,hT]⟩
  refine ⟨U, ?_⟩
  change Function.Surjective T
  rw [← LinearMap.range_eq_top]
  have hsub : Submodule.span ℂ (Set.range f) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let t : SignedTripleIndex n := ⟨x.support.val,x.support.property⟩
    let y := cycleOfOrderedTriple (tripleIndexOrder t)
    have hs : y.support = x.support := by
      apply Subtype.ext
      rw [cycleOfOrdered_support]
      exact congrArg Subtype.val (orderedTripleIndex_indexOrder t)
    have hT : T (b t) = f y := b.constr_basis ℂ F t
    rcases AlternatingThreeCycles.same_support hs with h | h
    · exact ⟨b t, by rwa [h]⟩
    · refine ⟨-(b t), ?_⟩
      rw [map_neg,hT,h,hrev]
  rw [span_cycles_eq_top σ c f hcov hne] at hsub
  exact top_unique hsub

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

/-- Literal quotient onto the skew constituent in the original
orthogonal moment-three representation. -/
theorem signedTriple_surjects_onto_form_antiFixed_of_form_sign
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 3 ≤ Fintype.card ι) (hf : Function.Injective ρ)
    (B : MatUnit ι) {t : ℝ} (hts : t = 1 ∨ t = -1)
    (hSym : (B : Mat ι).transpose = (t : ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∃ T : IntertwiningMap ((signedTripleRepresentation n).comp s.conjugation)
        (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation,
      Function.Surjective T := by
  let σ := (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation
  have htc : (t : ℂ) = 1 ∨ (t : ℂ) = -1 := by
    rcases hts with rfl | rfl <;> simp
  let : IsIrreducible σ := formAntiFixed_irreducible_of_moment_three ρ hd B htc hSym hB hm
  let F : AlternatingThreeCycles n → formAntiFixed B := fun x =>
    ⟨alternatingCycleMinus s ρ x, (alternatingCycle_in_form_constituents s ρ B hB x).2⟩
  apply signed_cycles_intertwining_surjection σ s.conjugation F
  · intro x
    exact Subtype.ext (alternatingCycleMinus_reverse s ρ x)
  · intro g x
    exact Subtype.ext (alternatingCycleMinus_conjugate s ρ g x)
  · obtain ⟨x⟩ := threeCycles_nonempty (n := n) (by omega)
    exact ⟨x, fun he => alternatingCycleMinus_ne_zero s ρ hf x
      (congrArg (fun v : formAntiFixed B => v.val) he)⟩


theorem signedTriple_surjects_onto_form_antiFixed
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 3 ≤ Fintype.card ι) (hf : Function.Injective ρ)
    (B : MatUnit ι) (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∃ T : IntertwiningMap ((signedTripleRepresentation n).comp s.conjugation)
        (formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation,
      Function.Surjective T := by
  exact signedTriple_surjects_onto_form_antiFixed_of_form_sign s ρ hn hd hf B (t := 1) (Or.inl rfl)
    (by simpa only [Complex.ofReal_one,one_smul] using hSym) hB hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
