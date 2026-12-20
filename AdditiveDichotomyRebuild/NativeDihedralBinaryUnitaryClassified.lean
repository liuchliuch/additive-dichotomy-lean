import AdditiveDichotomyRebuild.NativeDihedralAlmostSimpleReducedClassification
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOrbitSpectrum
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAssembly
import CFSG.Open.StatedSUFieldChange

/-! Turn the recognized binary unitary socle into the actual projective
sector required by dihedral fusion. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open NativeWeilFusionCapacity NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open NativeResidualMultiTensorCoordinatesLiftProduct NativeFiniteFourthMomentAlmostSimple
open NativeMultiplicityMoments Representation
open SmallMomentIrreducibility

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ M : Type} [Group Γ] [Fintype Γ] [AddCommGroup M] [Module ℂ M]

theorem projectivize_eq_one_iff_unit_scalar {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (g : G) :
    projectivize ρ g = 1 ↔ ∃ c : ℂˣ, ρ g = (c : ℂ) • 1 := by
  change (↑(ρ.toHomUnits g) : MultiplicityProjective V) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨c,hc⟩
    have h := congrArg Units.val hc
    change algebraMap ℂ (Module.End ℂ V) (c : ℂ) = ρ g at h
    rw [Algebra.algebraMap_eq_smul_one] at h
    exact ⟨c,h.symm⟩
  · rintro ⟨c,hc⟩
    refine ⟨c,Units.ext ?_⟩
    change algebraMap ℂ (Module.End ℂ V) (c : ℂ) = ρ g
    rw [Algebra.algebraMap_eq_smul_one,hc]

private theorem projectivize_ker_of_equiv
    {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    (projectivize ρ).ker = (projectivize σ).ker := by
  have transfer {U T : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
      {η : Representation ℂ G U} {θ : Representation ℂ G T} (E : η.Equiv θ) {g : G}
      {c : ℂ} (h : η g = c • 1) : θ g = c • 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := E.toLinearEquiv.surjective y
    have hi := LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) x
    change E.toLinearEquiv (η g x) = θ g (E.toLinearEquiv x) at hi
    simpa only [h,LinearMap.smul_apply,Module.End.one_apply,map_smul] using hi.symm
  ext g
  simp only [MonoidHom.mem_ker,projectivize_eq_one_iff_unit_scalar]
  exact ⟨fun ⟨c,h⟩ => ⟨c,transfer e h⟩,fun ⟨c,h⟩ => ⟨c,transfer e.symm h⟩⟩

theorem projectivize_ker_eq_center {G : Type} [Group G] {d : ℕ} (hd : 0 < d)
    (A : G →* Matrix.unitaryGroup (Fin d) ℂ) (hA : Function.Injective A)
    [IsIrreducible (MultiplicityBellForms.representation A)] :
    (projectivize (MultiplicityBellForms.representation A)).ker = Subgroup.center G := by
  let R := MultiplicityBellForms.representation A
  have hR : Function.Injective R := fun _ _ h => hA (Subtype.ext (Matrix.toLin'.injective h))
  let : Nonempty (Fin d) := Fintype.card_pos_iff.mp (by rwa [Fintype.card_fin])
  ext g
  rw [MonoidHom.mem_ker,projectivize_eq_one_iff_unit_scalar]
  constructor
  · rintro ⟨c,hc⟩
    refine Subgroup.mem_center_iff.mpr fun x => hR ?_
    rw [map_mul,map_mul,hc,← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes _ _).symm
  · intro hg
    obtain ⟨c,hc⟩ := irreducible_center_scalar R ⟨g,hg⟩
    have hc0 : c ≠ 0 := by
      intro h
      have hU : IsUnit (R g) := (R.toHomUnits g).isUnit
      exact hU.ne_zero (by rw [hc,h,zero_smul])
    exact ⟨Units.mk0 c hc0,hc⟩

def ordinary_dihedral_projective_equiv {d : ℕ}
    (ρ : Representation ℂ Γ M) (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv ρ (MultiplicityBellForms.representation A))
    (hd : 0 < d) (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2) :
    (A.range ⧸ Subgroup.center A.range) ≃* (projectivize ρ).range := by
  let L := A.range
  let : Fintype L := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  let : Nonempty (Fin d) := Fintype.card_pos_iff.mp (by rwa [Fintype.card_fin])
  let σ := L.subtype
  have hM : FiniteMoment.fourthMoment (fun g => (σ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : L => g.val.val)).symm.trans hm
  let : IsIrreducible (MultiplicityBellForms.representation σ) :=
    isIrreducible_of_fourthMoment_lt_four (matrixUnits σ) (fun g => (σ g).property.1)
      (by change FiniteMoment.fourthMoment (fun g => (σ g).val) < 4; rw [hM]; norm_num)
  let f := projectivize (MultiplicityBellForms.representation σ)
  let p := projectivize ρ
  have hker : f.ker = Subgroup.center L := projectivize_ker_eq_center hd σ Subtype.val_injective
  have hfA : f.comp A.rangeRestrict = projectivize (MultiplicityBellForms.representation A) := by
    apply MonoidHom.ext
    intro g
    apply congrArg (QuotientGroup.mk' (multiplicityScalars (Fin d → ℂ)))
    apply Units.ext
    rfl
  have hp : (f.comp A.rangeRestrict).ker = p.ker := hfA ▸ (projectivize_ker_of_equiv E).symm
  have hRange : (f.comp A.rangeRestrict).range = f.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr A.rangeRestrict_surjective,
      Subgroup.map_top]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans
      ((MulEquiv.subgroupCongr hRange.symm).trans
        ((QuotientGroup.quotientKerEquivRange _).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq hp).trans
            (QuotientGroup.quotientKerEquivRange p)))))

theorem binary_unitary_classified_of_projective_equiv {F L Q P : Type}
    [Field F] [Finite F] [Group L] [Group Q] [Group P] {f : P →* Q}
    (hF : Nat.card F = 4) {n : ℕ} (hn : 8 ≤ n)
    (e : (L ⧸ Subgroup.center L) ≃* f.range)
    (B : AlmostSimpleData (L ⧸ Subgroup.center L))
    (hModel : LieModel B.simpleSubgroup .PSU n 2 1) :
    Nonempty (ClassifiedSector F f n) := by
  let T := B.simpleSubgroup
  let : T.Normal := B.minimalNormal.1
  have hclass := hModel.statedClassicalModel_of_ne_zero (by omega)
  let : Group.IsSolvable (Outer T) :=
    CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable hclass
  have hSolT : Group.IsSolvable ((L ⧸ Subgroup.center L) ⧸ T) :=
    Group.isSolvable_of_isSolvable_injective (quotientOuterHom_injective B)
  obtain ⟨-,K,hKfield,hKfinite,hK,⟨eK⟩⟩ := hclass
  let : Field K := hKfield
  let : Finite K := hKfinite
  let : Fintype K := Fintype.ofFinite K
  let : Fintype F := Fintype.ofFinite F
  let φ : K ≃+* F := FiniteField.ringEquivOfCardEq
    (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,hF]; decide)
  let S := T.map e.toMonoidHom
  let hS : S.Normal := Subgroup.Normal.map (inferInstance : T.Normal) e.toMonoidHom e.surjective
  let : S.Normal := hS
  let q := QuotientGroup.congr T S e rfl
  have hSolS : Group.IsSolvable (f.range ⧸ S) :=
    @Group.isSolvable_of_surjective _ _ _ _ q.toMonoidHom q.surjective hSolT
  refine ⟨⟨S,hS,hSolS,?_⟩⟩
  exact (e.subgroupMap T).symm.trans (eK.trans
    (CFSG.Open.StatedSUFieldChange.statedProjSUEquiv φ n 2))

theorem ordinary_dihedral_unitary_classified {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4)
    {ρ : Representation ℂ Γ M} {d n : ℕ} (hd : 0 < d) (hn : 8 ≤ n)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv ρ (MultiplicityBellForms.representation A))
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    (hModel : LieModel B.simpleSubgroup .PSU n 2 1) :
    Nonempty (ClassifiedSector F (projectivize ρ) n) :=
  binary_unitary_classified_of_projective_equiv hF hn
    (ordinary_dihedral_projective_equiv ρ A E hd hm) B hModel

/-- The exact ordinary degree and recognized actual core supply the
binary unitary alternative used by the original dihedral fusion proof. -/
theorem ordinary_dihedral_unitary_alternative {F : Type} [Field F] [Finite F]
    (hF : Nat.card F = 4) (bound : ℝ)
    {ρ : Representation ℂ Γ M} {d n : ℕ} (hd : 0 < d) (hn : 8 ≤ n)
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ)
    (E : Representation.Equiv ρ (MultiplicityBellForms.representation A))
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    (B : AlmostSimpleData (A.range ⧸ Subgroup.center A.range))
    (hModel : LieModel B.simpleSubgroup .PSU n 2 1)
    (hD : 3*(d:ℤ) = (2:ℤ)^n-(-1:ℤ)^n) :
    DihedralSectorAlternatives F (projectivize ρ) ∅ bound (Module.finrank ℂ M : ℝ) := by
  have hDim : Module.finrank ℂ M = d := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using E.toLinearEquiv.finrank_eq
  let t : ℤ := -((-1:ℤ)^n)
  have hReal : 3*(d:ℝ) = (2:ℝ)^n + (t:ℝ) := by
    have h := hD
    rw [sub_eq_add_neg] at h
    exact_mod_cast h
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨n,t,.unitary,rfl,?_,?_⟩)))
  · rw [hDim]
    linarith
  · intro _
    exact ordinary_dihedral_unitary_classified hF hd hn A E hm B hModel


end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
