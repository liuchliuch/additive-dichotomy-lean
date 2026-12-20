import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingUnsignedAction
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTripleBound

/-! The actual traceless symmetric 3-cycle operators give a quotient
of the actual unsigned triple representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Equiv Representation
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem relabel_single {n : ℕ} (p : Equiv.Perm (Fin n)) (t : SubsetsOfSize n 3) :
    (subsetRelabelRepresentation n 3) p (Pi.single (M := fun _ => ℂ) t 1) =
      Pi.single (M := fun _ => ℂ) (relabelSubset p t) 1 := by
  classical
  funext u
  change Pi.single (M := fun _ => ℂ) t 1 (relabelSubset p⁻¹ u) =
    Pi.single (M := fun _ => ℂ) (relabelSubset p t) 1 u
  exact by
    have he : relabelSubset p⁻¹ u = t ↔ u = relabelSubset p t :=
      (subsetRelabelEquiv p).symm_apply_eq
    simp only [Pi.single_apply, he]

private theorem support_conjugate {n : ℕ} (c : Equiv.Perm (Fin n))
    (x : AlternatingThreeCycles n) :
    (x.conjugate c).support = relabelSubset c x.support := by
  apply Subtype.ext
  exact Equiv.Perm.support_conj

/-- The span of an actual nonzero orbit of orientation-invariant
3-cycle operators is a quotient of the permutation module on triples. -/
theorem unsigned_cycles_intertwining_surjection
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (σ : Representation ℂ G V) [IsIrreducible σ]
    (c : G →* Equiv.Perm (Fin n)) (f : AlternatingThreeCycles n → V)
    (hrev : ∀ x, f x.reverse = f x)
    (hcov : ∀ g x, σ g (f x) = f (x.conjugate (c g)))
    (hne : ∃ x, f x ≠ 0) :
    ∃ T : IntertwiningMap ((subsetRelabelRepresentation n 3).comp c) σ,
      Function.Surjective T := by
  classical
  choose a ha using (AlternatingThreeCycles.support_surjective (n := n))
  let F : SubsetsOfSize n 3 → V := fun t => f (a t)
  have hF (x : AlternatingThreeCycles n) : F x.support = f x := by
    rcases AlternatingThreeCycles.same_support (ha x.support).symm with h | h
    · exact congrArg f h
    · exact (congrArg f h).trans (hrev x)
  let b := Pi.basisFun ℂ (SubsetsOfSize n 3)
  let T := b.constr ℂ F
  have hT (t : SubsetsOfSize n 3) : T (Pi.single (M := fun _ => ℂ) t 1) = F t := by
    rw [← Pi.basisFun_apply, Basis.constr_basis]
  have hct (g : G) (t : SubsetsOfSize n 3) :
      σ g (F t) = F (relabelSubset (c g) t) := by
    change σ g (f (a t)) = _
    rw [hcov, ← hF, support_conjugate, ha t]
  let U : IntertwiningMap ((subsetRelabelRepresentation n 3).comp c) σ :=
    ⟨T, fun g => by
      apply b.ext
      intro t
      change T ((subsetRelabelRepresentation n 3) (c g) (b t)) = σ g (T (b t))
      rw [Pi.basisFun_apply, relabel_single, hT, hT, hct]⟩
  refine ⟨U, ?_⟩
  change Function.Surjective T
  rw [← LinearMap.range_eq_top]
  have hsub : Submodule.span ℂ (Set.range f) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨Pi.single x.support 1, (hT x.support).trans (hF x)⟩
  rw [span_cycles_eq_top σ c f hcov hne] at hsub
  exact top_unique hsub

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : AlmostSimpleData (G ⧸ Subgroup.center G)}
variable {n : ℕ} {e : A.simpleSubgroup ≃* AltGroup n}

/-- Literal quotient onto the symmetric traceless constituent in the
original moment-three representation. -/
theorem unsignedTriple_surjects_onto_form_fixed_of_form_sign
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 3 ≤ Fintype.card ι) (hPlus : ∀ x, alternatingCycleTracelessPlus s ρ x ≠ 0)
    (B : MatUnit ι)
    {t : ℝ} (hts : t = 1 ∨ t = -1)
    (hSym : (B : Mat ι).transpose = (t : ℂ) • (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∃ T : IntertwiningMap ((subsetRelabelRepresentation n 3).comp s.conjugation)
        (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation,
      Function.Surjective T := by
  let σ := (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation
  have htc : (t : ℂ) = 1 ∨ (t : ℂ) = -1 := by
    rcases hts with rfl | rfl <;> simp
  let : IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B htc hSym hB hm
  let F : AlternatingThreeCycles n → formFixedTraceless B := fun x =>
    ⟨(alternatingCycleTracelessPlus s ρ x).val, (alternatingCycle_in_form_constituents s ρ B hB x).1⟩
  apply unsigned_cycles_intertwining_surjection σ s.conjugation F
  · intro x
    exact Subtype.ext (congrArg (fun v : TraceZero ι => v.val) (alternating_tracelessPlus_reverse s ρ x))
  · intro g x
    exact Subtype.ext (alternating_tracelessPlus_conjugation s ρ g x)
  · obtain ⟨x⟩ := threeCycles_nonempty (n := n) (by omega)
    exact ⟨x, fun he => hPlus x
      (Subtype.ext (congrArg (fun v : formFixedTraceless B => v.val) he))⟩


theorem unsignedTriple_surjects_onto_form_fixed
    (s : AlternatingSocleLift A n e) (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hn : 8 ≤ n) (hd : 3 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι))
    (hf : Function.Injective ρ) (B : MatUnit ι)
    (hSym : (B : Mat ι).transpose = (B : Mat ι))
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    ∃ T : IntertwiningMap ((subsetRelabelRepresentation n 3).comp s.conjugation)
        (formFixedTracelessSubrep (matrixUnitHom ρ) B hB).toRepresentation,
      Function.Surjective T := by
  exact unsignedTriple_surjects_onto_form_fixed_of_form_sign s ρ hn hd (alternatingCycleTracelessPlus_ne_zero s ρ (by omega) ho hf) B (t := 1) (Or.inl rfl)
    (by simpa only [Complex.ofReal_one,one_smul] using hSym) hB hm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
