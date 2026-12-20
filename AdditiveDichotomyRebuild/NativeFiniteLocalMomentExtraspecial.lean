import AdditiveDichotomyRebuild.NativeFiniteLocalMomentDegreesWithPairing
import AdditiveDichotomyRebuild.NativeSectorPairingProjectiveTransport
import AdditiveDichotomyRebuild.NativeParityCrossCorePaulis
import CFSG.FeitThompson.Representations.IrreducibleDegreeDividesOrder

/-! The prime-power degree alternative carries the commutator pairing
of the actual normal subgroup of the original finite matrix image. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Representation PerfectProjectiveCentralizer NativeWeilFusionCapacity
open NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemPairing
open NativeClassTwoOperatorSystemRepresentatives NativeClassTwoOperatorSystemDimension NativeFiniteFittingSymplectic
open NativeFiniteFittingPCore NativeTensorAlgebraNormalizerRestriction NativeCharacteristicPCore
open NativeFiniteLocalMomentDegreesWithPairing
open NativeMultiplicityMoments SourceFormNormalization
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Pull back an actual pairing along the onto map from the native
source to its finite action image. -/
def SectorPairingData.pullback {Γ Δ V P : Type} [Group Γ] [Group Δ]
    [AddCommGroup V] [Module ℂ V] [CommGroup P] {p : ℕ}
    {η : Representation ℂ Δ V} (D : SectorPairingData η P p)
    (f : Γ →* Δ) (hf : Function.Surjective f) : SectorPairingData (η.comp f) P p where
  nontrivial := D.nontrivial
  subgroup := D.subgroup.comap f
  labels := D.labels.comp (f.subgroupComap D.subgroup)
  surjective := by
    intro x
    obtain ⟨y,rfl⟩ := D.surjective x
    obtain ⟨g, hg⟩ := hf y.val
    refine ⟨⟨g,?_⟩,congrArg D.labels (Subtype.ext hg)⟩
    change f g ∈ D.subgroup
    rw [hg]
    exact y.property
  pairing := D.pairing
  nondegenerate := D.nondegenerate
  exponent := D.exponent
  scalarKernel a ha := by
    have hu : (η.comp f).toHomUnits a.val = η.toHomUnits (f a.val) := by
      apply Units.ext
      rfl
    change QuotientGroup.mk' (multiplicityScalars V) ((η.comp f).toHomUnits a.val) = 1
    rw [hu]
    exact D.scalarKernel ((f.subgroupComap D.subgroup) a) ha
  commutator a b := by
    have hu (g : Γ) : (η.comp f).toHomUnits g = η.toHomUnits (f g) := by
      apply Units.ext
      rfl
    simp only [hu]
    exact D.commutator ((f.subgroupComap D.subgroup) a) ((f.subgroupComap D.subgroup) b)

section ClassTwo

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ) (P : Subgroup G)

private theorem center_image_toHomUnits
    [Nonempty ι]
    [IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (z : Subgroup.center P) :
    (MultiplicityBellForms.representation ρ).toHomUnits z.val.val =
      Units.map (algebraMap ℂ (Module.End ℂ (ι → ℂ))).toMonoidHom
        (centerScalar (ρ.comp P.subtype) z) := by
  apply Units.ext
  change Matrix.toLin' ((ρ z.val.val).val) = algebraMap ℂ (Module.End ℂ (ι → ℂ))
    (centerScalar (ρ.comp P.subtype) z : ℂ)
  rw [show (ρ z.val.val).val = (centerScalar (ρ.comp P.subtype) z : ℂ) • 1
    from centerScalar_spec (ρ.comp P.subtype) z, map_smul,Matrix.toLin'_one,
    Algebra.algebraMap_eq_smul_one]
  rfl

private theorem nontrivial_central_quotient (hn : ¬ IsMulCommutative P) :
    Nontrivial (CentralQuotient P) := by
  by_contra h
  letI : Subsingleton (CentralQuotient P) := not_nontrivial_iff_subsingleton.mp h
  apply hn
  refine ⟨⟨fun a b => ?_⟩⟩
  have ha : a ∈ Subgroup.center P := (QuotientGroup.eq_one_iff _).mp (Subsingleton.elim _ _)
  exact (Subgroup.mem_center_iff.mp ha b).symm

private def forwardPairing (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (χ : Subgroup.center P →* ℂˣ) :
    letI := quotientCommGroup hc
    CentralQuotient P →* (CentralQuotient P →* ℂˣ) := by
  letI := quotientCommGroup hc
  refine { toFun := fun a => { toFun := fun b => pairing hc χ b a
                               map_one' := by simp
                               map_mul' := fun b c => by simp },
           map_one' := MonoidHom.ext (fun b => map_one (pairing hc χ b)),
           map_mul' := fun a b => MonoidHom.ext (fun x => map_mul (pairing hc χ x) a b) }

/-- Actual class-two commutators give the represented pairing on the
original central quotient, with the orientation of the source predicate. -/
theorem exists_class_two_source_pairing {p : ℕ}
    (hρ : Function.Injective ρ) (hn : ¬ IsMulCommutative P)
    [IsIrreducible (MultiplicityBellForms.representation (ρ.comp P.subtype))]
    (hc : ∀ a b : P, ⁅a,b⁆ ∈ Subgroup.center P)
    (hp : ∀ q : CentralQuotient P, q^p = 1) :
    ∃ (Q : Type) (_ : CommGroup Q),
      Nonempty (SectorPairingData (MultiplicityBellForms.representation ρ) Q p) := by
  classical
  letI : CommGroup (CentralQuotient P) := quotientCommGroup hc
  let σ := ρ.comp P.subtype
  let σ' := MultiplicityBellForms.representation σ
  have : Nontrivial σ'.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ'.asModule
  have : Nontrivial (ι → ℂ) := σ'.asModuleEquiv.symm.toEquiv.nontrivial
  letI : Nonempty ι := by
    obtain ⟨v,hv⟩ := exists_ne (0 : ι → ℂ)
    obtain ⟨i,_⟩ := Function.ne_iff.mp hv
    exact ⟨i⟩
  let χ := centerScalar σ
  let q := QuotientGroup.mk' (Subgroup.center P)
  let η := MultiplicityBellForms.representation ρ
  refine ⟨CentralQuotient P,inferInstance,⟨{
    nontrivial := nontrivial_central_quotient P hn
    subgroup := P
    labels := q
    surjective := QuotientGroup.mk'_surjective _
    pairing := forwardPairing P hc χ
    nondegenerate := ?_
    exponent := hp
    scalarKernel := ?_
    commutator := ?_ }⟩⟩
  · intro x hx
    induction x using QuotientGroup.induction_on with | H a =>
    apply (QuotientGroup.eq_one_iff a).mpr
    apply Subgroup.mem_center_iff.mpr
    intro b
    have he : χ (centralCommutator hc a b) = 1 := hx (QuotientGroup.mk b)
    have hz := centerScalar_injective σ (hρ.comp Subtype.val_injective) (he.trans χ.map_one.symm)
    exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hz)).symm
  · intro a ha
    let z : Subgroup.center P := ⟨a,(QuotientGroup.eq_one_iff a).mp ha⟩
    change QuotientGroup.mk (η.toHomUnits a.val) = 1
    exact (QuotientGroup.eq_one_iff _).mpr ⟨χ z,(center_image_toHomUnits ρ P z).symm⟩
  · intro a b
    let μ := η.toHomUnits.comp P.subtype
    change groupCommutator (μ a) (μ b) =
      Units.map (algebraMap ℂ (Module.End ℂ (ι → ℂ))).toMonoidHom
        (χ (centralCommutator hc a b))
    change ⁅μ a,μ b⁆ = _
    rw [← map_commutatorElement μ]
    exact center_image_toHomUnits ρ P (centralCommutator hc a b)

end ClassTwo

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ}

theorem degree_is_prime_power {P : Type} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p P) (hd : 2 ≤ d)
    (σ : Representation ℂ P (Fin d → ℂ)) [IsIrreducible σ] :
    ∃ a : ℕ, 1 ≤ a ∧ d = p^a := by
  have hdvd := CFSG.FeitThompson.Representation.finrank_dvd_card σ
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdvd
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (hdvd.trans hk)
  refine ⟨a,?_,ha⟩
  by_contra! h
  obtain rfl : a = 0 := by omega
  simp at ha
  omega

/-- A noncentral prime core of the ordinary finite matrix image gives
the full prime-power degree and native pairing output. -/
theorem local_moment_two_prime_power_of_noncentral_core
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 2 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 2)
    {p : ℕ} (hp : p.Prime) (hP : ¬ pCore p A.range ≤ Subgroup.center A.range) :
    LocalDegreeWithPairing .unitary A := by
  let L := A.range
  let P := pCore p L
  let ρ := L.subtype
  letI : Fintype L := Fintype.ofSurjective A.rangeRestrict A.rangeRestrict_surjective
  letI : Fact p.Prime := ⟨hp⟩
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have hM : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 :=
    (FiniteMoment.fourthMoment_surjective_hom A.rangeRestrict A.rangeRestrict_surjective
      (fun g : L => g.val.val)).symm.trans hm
  have hn : ¬ IsMulCommutative P := by
    intro he
    letI := he
    exact hP (NativeNormalAbelianScalars.moment_two_normal_abelian_central ρ Subtype.val_injective
      hd' hM P (fun x y => mul_comm' x y))
  let σ := MultiplicityBellForms.representation (ρ.comp P.subtype)
  letI : IsIrreducible σ := moment_two_nonabelian_normal_p_restriction_irreducible
    ρ Subtype.val_injective hd' hM P (pCore_isPGroup p L) hn
  obtain ⟨a,ha₀,ha⟩ := degree_is_prime_power hp (pCore_isPGroup p L) hd σ
  obtain ⟨Q,hQ,⟨D⟩⟩ := exists_class_two_source_pairing ρ P Subtype.val_injective hn
    (moment_two_pCore_class_two ρ Subtype.val_injective hd' hM)
    (moment_two_normal_p_quotient_pow_eq_one ρ Subtype.val_injective hd' hM P (pCore_isPGroup p L))
  letI : CommGroup Q := hQ
  refine Or.inl ⟨p,hp,fun h => (h rfl).elim,a,ha₀,ha,Q,hQ,⟨?_⟩⟩
  exact D.pullback A.rangeRestrict A.rangeRestrict_surjective

private theorem unitary_projectivize_eq_of_scalar {Γ Δ ι : Type} [Group Γ] [Group Δ]
    [Fintype ι] [DecidableEq ι] (A : Γ →* Matrix.unitaryGroup ι ℂ)
    (B : Δ →* Matrix.unitaryGroup ι ℂ) (a : Γ) (b : Δ) (z : ℂˣ)
    (h : (A a).val = (z : ℂ) • (B b).val) :
    projectivize (MultiplicityBellForms.representation A) a =
      projectivize (MultiplicityBellForms.representation B) b := by
  let U := (MultiplicityBellForms.representation A).toHomUnits a
  let V := (MultiplicityBellForms.representation B).toHomUnits b
  have hU : U = scalarEndUnits (ι → ℂ) z * V := by
    apply Units.ext
    change Matrix.toLin' (A a).val = (algebraMap ℂ (Module.End ℂ (ι → ℂ)) (z : ℂ)) *
      Matrix.toLin' (B b).val
    rw [h,map_smul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  change (QuotientGroup.mk U : MultiplicityProjective (ι → ℂ)) = QuotientGroup.mk V
  apply (QuotientGroup.eq_iff_div_mem).mpr
  refine ⟨z,?_⟩
  change scalarEndUnits (ι → ℂ) z = U/V
  rw [hU,mul_div_cancel_right]

theorem normalized_form_projectivize_range_eq
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (s : SourceData Γ (Fin d))
    (hs : s.representation = matrixUnits A) :
    (projectivize (MultiplicityBellForms.representation A)).range =
      (projectivize (MultiplicityBellForms.representation (normalizedFormUnitary s))).range := by
  let f (g : Γ) := FiniteFormExtension.projectiveClass (matrixUnits A g)
  let g (a : Image s) := FiniteFormExtension.projectiveClass (imageRepresentation s a)
  have h := image_projective_image s
  rw [hs] at h
  have h' : Set.range g = Set.range f := h
  have mulScalar {U V : (Matrix (Fin d) (Fin d) ℂ)ˣ}
      (h : FiniteFormExtension.projectiveClass U = FiniteFormExtension.projectiveClass V) :
      ∃ z : ℂˣ, U.val = (z : ℂ) • V.val := by
    obtain ⟨z,hz⟩ := Quotient.exact h
    refine ⟨z,?_⟩
    simpa only [Units.val_mul, FormConventionBridge.scalarMatrixUnit_val, smul_mul_assoc, one_mul]
      using congrArg Units.val hz
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    have ha : f a ∈ Set.range g := h'.symm ▸ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := ha
    obtain ⟨z,hz⟩ := mulScalar hb
    exact ⟨b,unitary_projectivize_eq_of_scalar (normalizedFormUnitary s) A b a z hz⟩
  · rintro ⟨b,rfl⟩
    have hb : g b ∈ Set.range f := h' ▸ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := hb
    obtain ⟨z,hz⟩ := mulScalar ha
    exact ⟨a,unitary_projectivize_eq_of_scalar A (normalizedFormUnitary s) a b z hz⟩

/-- The form-normalized prime-core pairing is carried back to the
original source, using only equality of the literal projective images. -/
theorem local_moment_three_prime_power_of_noncentral_core
    (A : Γ →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 3 ≤ d)
    (hm : FiniteMoment.fourthMoment (fun g => (A g).val) = 3)
    (s : SourceData Γ (Fin d)) (hs : s.representation = matrixUnits A)
    (hnd : FiniteMoment.IsNondegenerateForm s.form)
    {p : ℕ} (hp : p.Prime) (hP : ¬ pCore p (Image s) ≤ Subgroup.center (Image s)) :
    LocalDegreeWithPairing .orthogonal A ∧ LocalDegreeWithPairing .symplectic A := by
  let L := Image s
  let P := pCore p L
  let ρ := normalizedFormUnitary s
  letI : Fact p.Prime := ⟨hp⟩
  have hρ := normalizedFormUnitary_injective s
  have hd' : 3 ≤ Fintype.card (Fin d) := by simpa using hd
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hM := image_fourthMoment s
  rw [hs] at hM
  have hM' : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3 := hM.trans hm
  let U : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnd)).unit
  let T : Matrix (Fin d) (Fin d) ℂ := (U⁻¹).val
  have hT : T ≠ 0 := (U⁻¹).ne_zero
  have hPres : ∀ g, (ρ g).val*T*(ρ g).val.transpose = T :=
    image_preserves_inverse_tensor s U (IsUnit.unit_spec _)
  have hn : ¬ IsMulCommutative P := by
    intro he
    letI := he
    exact hP (NativeNormalAbelianScalars.moment_three_normal_abelian_central ρ hρ
      hd' T hT hPres hM' P (fun x y => mul_comm' x y))
  have hp₂ : p = 2 := moment_three_normal_p_prime_eq_two ρ hρ hd' T hT hPres hM' P
    (pCore_isPGroup p L) (fun h => hP (by change P ≤ _; rw [h]; exact bot_le))
  let σ := MultiplicityBellForms.representation (ρ.comp P.subtype)
  letI : IsIrreducible σ := moment_three_nonabelian_normal_p_restriction_irreducible
    ρ hρ hd' T hT hPres hM' P (pCore_isPGroup p L) hn
  obtain ⟨a,ha₀,ha⟩ := degree_is_prime_power hp (pCore_isPGroup p L) (by omega) σ
  obtain ⟨Q,hQ,⟨D⟩⟩ := exists_class_two_source_pairing ρ P hρ hn
    (moment_three_pCore_class_two ρ hρ hd' T hT hPres hM')
    (moment_three_normal_p_quotient_pow_eq_one ρ hρ hd' T hT hPres hM' P (pCore_isPGroup p L))
  letI : CommGroup Q := hQ
  let E := D.of_same_projective_image (normalized_form_projectivize_range_eq A s hs)
  exact ⟨Or.inl ⟨p,hp,fun _ => hp₂,a,ha₀,ha,Q,hQ,⟨E⟩⟩,
    Or.inl ⟨p,hp,fun _ => hp₂,a,ha₀,ha,Q,hQ,⟨E⟩⟩⟩

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
