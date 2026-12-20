import AdditiveDichotomyRebuild.NativePauliRankThreeCoreActualUnitary
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUDual
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUActual

/-! Identify the natural unitary representation of the actual surviving
projective unitary socle in its original binary label coordinates. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation QuadraticMap
open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.ClassicalGroups.Unitary
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUBinaryDegree
open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- At the minimal binary degree, the literal normal subgroup of projective
unitary type over the four-element field acts as the natural unitary core. -/
theorem naturalUnitaryCore_of_minimal_binary_psu
    {F V : Type} [Field F] [Finite F] [CharP F 2]
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {d : ℕ} (hF : Nat.card F = 4) (hd : 7 ≤ d) (h3 : ¬ 3 ∣ d)
    (hV : finrank (ZMod 2) V = 2*d)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V)) (N : Subgroup Q) [N.Normal] [Nontrivial N]
    (E : N ≃* StatedProj (StatedSU d 2 F)) : NaturalUnitaryCore F d Q := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let hF' : Nat.card F = (2^1)^2 := hF
  let σ := sigmaFour F
  let W := (exists_wittMatrix (p := 2) (f := 1) hF' d).choose
  let hW := (exists_wittMatrix (p := 2) (f := 1) hF' d).choose_spec
  let θ : StandardSU F d ≃* naturalSU F d := conjEquiv W hW
  let j : naturalSU F d ≃* StatedSU d 2 F := MulEquiv.subgroupCongr (SUid_eq_statedSU hF' d)
  let S := (StatedScalars (Fin d) F).subgroupOf (StatedSU d 2 F)
  let p := QuotientGroup.mk' S
  let a : naturalSU F d →* N := E.symm.toMonoidHom.comp (p.comp j.toMonoidHom)
  have hSurj : Function.Surjective a :=
    E.symm.surjective.comp ((QuotientGroup.mk'_surjective S).comp j.surjective)
  let : IsSimpleGroup (naturalSU F d) := naturalSU_isSimpleGroup
    (Nat.card_eq_fintype_card.symm.trans hF) (by omega) h3
  have hNoTop : a.ker ≠ ⊤ := by
    intro hn
    obtain ⟨y,hy⟩ := exists_ne (1 : N)
    obtain ⟨x,hx⟩ := hSurj y
    have hmem : x ∈ a.ker := hn.symm ▸ Subgroup.mem_top x
    exact hy (hx.symm.trans hmem)
  have hInj : Function.Injective a := (MonoidHom.ker_eq_bot_iff a).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal a.ker).resolve_right hNoTop)
  let r := N.subtype.comp a
  have hr : Function.Injective r := N.subtype_injective.comp hInj
  have hRange : r.range = N := by
    ext g
    constructor
    · rintro ⟨x,rfl⟩
      exact (a x).property
    · intro hg
      obtain ⟨x,hx⟩ := hSurj (⟨g,hg⟩ : N)
      exact ⟨x,congrArg Subtype.val hx⟩
  have hN : r.range.Normal := by rw [hRange]; infer_instance
  let linear : (V ≃ₗ[ZMod 2] V) →* Module.End (ZMod 2) V :=
    { toFun := fun g => g.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ρ : Representation Binary (StandardSU F d) V :=
    linear.comp (Q.subtype.comp (r.comp θ.toMonoidHom))
  have hρ : Function.Injective ρ := LinearEquiv.toLinearMap_injective.comp
    (Q.subtype_injective.comp (hr.comp θ.injective))
  let : IsSimpleGroup (StandardSU F d) := θ.isSimpleGroup_congr.mpr inferInstance
  obtain ⟨g,hg⟩ := exists_ne (1 : StandardSU F d)
  have hnt : ∃ g v, ρ g v ≠ v := by
    refine ⟨g,?_⟩
    by_contra! h
    exact hg (hρ ((LinearMap.ext h).trans (map_one ρ).symm))
  obtain ⟨e,he⟩ := binary_minimal_SU_natural hF hd ρ hnt hV
  let C := (Matrix.GeneralLinearGroup.toLin W).toLinearEquiv.toAddEquiv
  refine ⟨e.trans C,r,hr,hN,?_⟩
  intro b v
  let g₀ := θ.symm b
  have hρb : ρ g₀ v = (r b).val v := by
    change (r (θ (θ.symm b))).val v = (r b).val v
    rw [θ.apply_symm_apply]
  have hw : (b : GL (Fin d) F) * W = W * (g₀ : GL (Fin d) F) := by
    conv_lhs => rw [← θ.apply_symm_apply b]
    change (W * (g₀ : GL (Fin d) F) * W⁻¹) * W = _
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  have hw' := congrArg Units.val hw
  simp only [Units.val_mul] at hw'
  change (W : Matrix (Fin d) (Fin d) F) *ᵥ e ((r b).val v) =
    ((b : GL (Fin d) F) : Matrix (Fin d) (Fin d) F) *ᵥ
      ((W : Matrix (Fin d) (Fin d) F) *ᵥ e v)
  rw [← hρb,he, Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun M : Matrix (Fin d) (Fin d) F => M *ᵥ e v) hw'.symm

/-- At the surviving parameters, the actual sector's natural unitary
core is obtained even when ambient conjugation on the core has a kernel. -/
theorem canonical_rank_three_natural_unitary_of_fixed_parameters
    {k : ℕ} (hk : 6 ≤ k) (hp : (k+1).Prime)
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ]
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [Nontrivial N]
    (hmodel : LieModel N .PSU (k+1) 2 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
      Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) (canonicalLabelQuotient s u hn) := by
  obtain ⟨-,F,hField,hFinite,hF,⟨E⟩⟩ := hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFinite
  let : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two (by decide : 1 ≤ 2) hF
  have h3 : ¬ 3 ∣ k+1 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hmV : finrank (ZMod 2) (HyperbolicSpace (k+1)) = 2*(k+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  refine ⟨F,hField,hFinite,inferInstance,hF,?_⟩
  exact naturalUnitaryCore_of_minimal_binary_psu hF (by omega) h3 hmV
    (canonicalLabelQuotient s u hn) N E

/-- The actual prime-width rank-three projective unitary socle becomes
the natural special unitary subgroup on the original labels. -/
theorem canonical_rank_three_natural_unitary_of_actual_model
    {k : ℕ} (hk : 6 ≤ k) (hp : (k+1).Prime) {ε : Bool}
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace ε A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [Nontrivial N]
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {n f : ℕ} (hmodel : LieModel N .PSU n 2 f) :
    ε = false ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
      Nat.card F = 4 ∧ NaturalUnitaryCore F (k+1) (canonicalLabelQuotient s u hn) := by
  obtain ⟨he,rfl,rfl⟩ := canonical_rank_three_even_unitary_socle_parameters (by omega)
    hp A hA s u hn hO hU hm N hfaith hmodel
  exact ⟨he,canonical_rank_three_natural_unitary_of_fixed_parameters hk hp s u hn N hmodel⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
