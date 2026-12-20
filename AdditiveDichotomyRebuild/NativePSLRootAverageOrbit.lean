import AdditiveDichotomyRebuild.NativePSLRootFlagTransport
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherOrbit

/-! The represented root averages lie in one incidence-indexed family.
This gives the original conjugation constituent its exact flag bound. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Matrix Module Representation CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativePSLRootFlagGeometry
open scoped MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

/-- The matrix of the average on the actual linear lift of a root group. -/
def rootAverageMat (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (b : SL(n,F) →* G) (X : RootPair F n) : Mat ι :=
  (Fintype.card F : ℂ)⁻¹ • ∑ t : F, (ρ (b (X.root t))).val

/-- Inverse sends the root parameter to its negative, so the average
lies in the fixed part of the actual form adjoint. -/
theorem rootAverageMat_formAdjoint_fixed (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (b : SL(n,F) →* G) (X : RootPair F n) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose = (B : Mat ι)) :
    formAdjoint B (rootAverageMat ρ b X) = rootAverageMat ρ b X := by
  let u := matrixUnitHom ρ
  have he (t : F) : formAdjoint B (ρ (b (X.root t))).val = (ρ (b (X.root (-t)))).val := by
    change formAdjoint B (u (b (X.root t)) : Mat ι) = (u (b (X.root (-t))) : Mat ι)
    rw [formAdjoint_representation u B hB,← map_inv b,RootPair.root_inv]
  unfold rootAverageMat
  simp only [map_smul,map_sum,he]
  exact congrArg ((Fintype.card F : ℂ)⁻¹ • ·)
    ((Equiv.neg F).bijective.sum_comp (fun t : F => (ρ (b (X.root t))).val))

/-- The irreducible constituent containing the traceless root average
has dimension at most the number of incident point-hyperplane flags.
The lower bound on the original degree is simultaneous. -/
theorem psl_actual_root_component_flag_bound_including_binary [Fintype G] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 1 ≤ m) (h2 : p^f=2 → 5 ≤ m+2)
    (h4 : ¬ (m+2=3 ∧ p^f=4)) (h3 : ¬ (m+2=4 ∧ p^f=3))
    (hK : LieModel A.simpleSubgroup .PSL (m+2) p f)
    (hmem : ∀ {L : Type} [Field L] [Fintype L] (b : SL(m+2,L) →* G)
      (X : RootPair L (m+2)), (traceFree (rootAverageMat ρ b X)).val ∈ W.toSubmodule) :
    (p^f)^(m+1)-1 ≤ Fintype.card ι ∧
      (finrank ℂ W.toSubmodule : ℚ) ≤
        ((((p^f:ℕ):ℚ)^(m+2)-1)/(((p^f:ℕ):ℚ)-1)) *
          ((((p^f:ℕ):ℚ)^(m+1)-1)/(((p^f:ℕ):ℚ)-1)) := by
  classical
  obtain ⟨L,_,_,hL,u,b,hb,hMove⟩ := psl_actual_root_transport_including_binary A (by omega) h2 h4 h3 hK
  let β := (socleLift A).subtype.comp b
  let σ := (MultiplicityBellForms.representation ρ).comp β
  let i : Fin (m+1) := ⟨0,by omega⟩
  let t : LineRow m L := Pi.single i 1
  have ht : t ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hσ : σ (slRowTranslation t) ≠ 1 := by
    intro h
    have hρb : ρ (b (slRowTranslation t)).val = ρ 1 := by
      apply Subtype.ext
      apply Matrix.toLin'.injective
      change σ (slRowTranslation t) = (MultiplicityBellForms.representation ρ) 1
      rw [h,map_one]
    have hb₁ : b (slRowTranslation t) = 1 := Subtype.ext (hρ hρb)
    have he := DFunLike.congr_fun hb (slRowTranslation t)
    change u (socleLiftProjection A (b (slRowTranslation t))) = _ at he
    rw [hb₁,map_one,map_one] at he
    exact projective_slRowTranslation_ne_one ht he.symm
  let X := standardLineRoot (K := L) i
  let M := rootAverageMat ρ β X
  let v : W.toSubmodule := ⟨(traceFree M).val,hmem β X⟩
  have hv : v ≠ 0 := by
    intro hv
    have he : (traceFree M).val = 0 := congrArg Subtype.val hv
    have hSc : M = (Matrix.trace M / (Fintype.card ι : ℂ)) • 1 := sub_eq_zero.mp he
    have hh := congrArg Matrix.toLin' hSc
    apply (slRootAverage_nonscalar_of_row_action hm σ ⟨t,hσ⟩ i
      (Matrix.trace M / (Fintype.card ι : ℂ)))
    have htoLin (g : G) : MultiplicityBellForms.representation ρ g =
        Matrix.toLin' (ρ g).val := rfl
    simpa only [M,rootAverageMat,slRootAverage,
      X,standardLineRoot_root,σ,MonoidHom.comp_apply,htoLin,
      map_smul,map_sum,Matrix.toLin'_one,Module.End.one_eq_id] using hh
  let l : IncidentFlag L (m+2) → W.toSubmodule := fun a =>
    ⟨(traceFree (rootAverageMat ρ β (flagRepresentative a))).val,
      hmem β (flagRepresentative a)⟩
  have horbit (g : G) : W.toRepresentation g v ∈ Set.range l := by
    obtain ⟨Y,e,hY⟩ := hMove g X
    obtain ⟨a,e',ha⟩ := exists_flag_reparametrizes_root Y
    let η := e.trans e'
    have hroot (z : L) : g*β (X.root z)*g⁻¹ = β ((flagRepresentative a).root (η z)) := by
      change g*(b (X.root z)).val*g⁻¹ = (b ((flagRepresentative a).root (e' (e z)))).val
      rw [hY,ha]
    have hconj (z : L) : conjugationRepresentation (matrixUnitHom ρ) g
        (ρ (β (X.root z))).val = (ρ (β ((flagRepresentative a).root (η z)))).val := by
      let u := matrixUnitHom ρ
      change (u g : Mat ι)*(u (β (X.root z)) : Mat ι)*(↑(u g)⁻¹ : Mat ι) = _
      rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,hroot]
      rfl
    have hA : conjugationRepresentation (matrixUnitHom ρ) g M =
        rootAverageMat ρ β (flagRepresentative a) := by
      change conjugationRepresentation (matrixUnitHom ρ) g (rootAverageMat ρ β X) = _
      simp only [rootAverageMat,map_smul,map_sum,hconj]
      exact congrArg ((Fintype.card L : ℂ)⁻¹ • ·)
        (η.bijective.sum_comp (fun z : L => (ρ (β ((flagRepresentative a).root z))).val))
    refine ⟨a,Subtype.ext ?_⟩
    change (traceFree (rootAverageMat ρ β (flagRepresentative a))).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree M).val
    rw [traceFree_conjugation,hA]
  have hspan : Submodule.span ℂ (Set.range l) = ⊤ :=
    span_eq_top_of_irreducible_orbit W.toRepresentation hv l horbit
  let : Fintype (IncidentFlag L (m+2)) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ l) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hspan]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_nat_card] at hdim
  have hlo := slRow_degree_lower hm σ ⟨t,hσ⟩
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_nat_card,hL] at hlo
  refine ⟨hlo,?_⟩
  have hdim' : (finrank ℂ W.toSubmodule : ℚ) ≤ (Nat.card (IncidentFlag L (m+2)) : ℚ) := by
    exact_mod_cast hdim
  rw [card_incidentFlag (by omega : 2 ≤ m+2),hL,show m+2-1=m+1 by omega] at hdim'
  exact hdim'


/-- The nonbinary form of the actual root flag bound. -/
theorem psl_actual_root_component_flag_bound [Fintype G] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 1 ≤ m) (hq : 3 ≤ p^f)
    (h4 : ¬ (m+2=3 ∧ p^f=4)) (h3 : ¬ (m+2=4 ∧ p^f=3))
    (hK : LieModel A.simpleSubgroup .PSL (m+2) p f)
    (hmem : ∀ {L : Type} [Field L] [Fintype L] (b : SL(m+2,L) →* G)
      (X : RootPair L (m+2)), (traceFree (rootAverageMat ρ b X)).val ∈ W.toSubmodule) :
    (p^f)^(m+1)-1 ≤ Fintype.card ι ∧
      (finrank ℂ W.toSubmodule : ℚ) ≤
        ((((p^f:ℕ):ℚ)^(m+2)-1)/(((p^f:ℕ):ℚ)-1)) *
          ((((p^f:ℕ):ℚ)^(m+1)-1)/(((p^f:ℕ):ℚ)-1)) :=
  psl_actual_root_component_flag_bound_including_binary ρ hρ W A hm (by omega) h4 h3 hK hmem

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
