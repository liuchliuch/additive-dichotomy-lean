import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUPairTrace

/-! Equality of line-root Gram matrices gives a trace-preserving linear
comparison of their original complex matrix spaces. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Representation NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The linear map with the given roots as its columns. -/
def rootSynthesis {J : Type*} [Fintype J] (R : X→Matrix J J ℂ) :
    (X → ℂ) →ₗ[ℂ] Matrix J J ℂ :=
  ∑ i : X, (LinearMap.proj i : (X → ℂ) →ₗ[ℂ] ℂ).smulRight (R i)

@[simp] theorem rootSynthesis_apply {J : Type*} [Fintype J] (R : X→Matrix J J ℂ) (v : X→ℂ) :
    rootSynthesis R v=∑ i, v i • R i := by simp [rootSynthesis,LinearMap.sum_apply]

private theorem rootSynthesis_surjective {J : Type*} [Fintype J] (R : X→Matrix J J ℂ)
    (hR : Submodule.span ℂ (Set.range R)=⊤) : Function.Surjective (rootSynthesis R) := by
  classical
  apply LinearMap.range_eq_top.mp
  refine top_unique (hR ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  refine ⟨Pi.single j 1,?_⟩
  simp [Pi.single_apply]

omit [Fintype X] in
private theorem trace_mul_zero_of_spanning {J : Type*} [Fintype J] [DecidableEq J]
    (R : X→Matrix J J ℂ) (hR : Submodule.span ℂ (Set.range R)=⊤) (M : Matrix J J ℂ)
    (hM : ∀ i, (M*R i).trace=0) : M=0 := by
  let L : Matrix J J ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A => (M*A).trace
      map_add' := fun A B => by rw [Matrix.mul_add,Matrix.trace_add]
      map_smul' := fun c A => by simp [Matrix.trace_smul] }
  have hker : Submodule.span ℂ (Set.range R) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hM i)
  rw [hR] at hker
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  have h := hker (show A ∈ (⊤ : Submodule ℂ (Matrix J J ℂ)) from Submodule.mem_top)
  change (M*A).trace=0 at h
  rw [h,Matrix.zero_mul,Matrix.trace_zero]

/-- Matching root traces and pair traces determine a unique linear
comparison preserving the trace bilinear form and the identity. -/
theorem root_gram_trace_isometry (R : X→Matrix ι ι ℂ) (S : X→Matrix κ κ ℂ)
    (hR : Submodule.span ℂ (Set.range R)=⊤) (hS : Submodule.span ℂ (Set.range S)=⊤)
    (htr : ∀ i, (R i).trace=(S i).trace)
    (hgram : ∀ i j, (R i*R j).trace=(S i*S j).trace) :
    ∃ Φ : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix κ κ ℂ,
      (∀ i, Φ (R i)=S i) ∧ Φ 1=1 ∧
      ∀ M N, (Φ M*Φ N).trace=(M*N).trace := by
  classical
  let f := rootSynthesis R
  let g := rootSynthesis S
  have hf := rootSynthesis_surjective R hR
  have hg := rootSynthesis_surjective S hS
  have hp (v : X→ℂ) (i : X) : (f v*R i).trace=(g v*S i).trace := by
    dsimp only [f,g]
    simp only [rootSynthesis_apply,Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,hgram]
  have hker : f.ker=g.ker := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro he
      apply trace_mul_zero_of_spanning S hS (g v)
      intro i
      rw [←hp,he,Matrix.zero_mul,Matrix.trace_zero]
    · intro he
      apply trace_mul_zero_of_spanning R hR (f v)
      intro i
      rw [hp,he,Matrix.zero_mul,Matrix.trace_zero]
  let Φ := (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg))
  have hΦ (v : X→ℂ) : Φ (f v)=g v := by
    simp only [Φ,LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hΦtr (M : Matrix ι ι ℂ) : (Φ M).trace=M.trace := by
    obtain ⟨v,rfl⟩ := hf M
    rw [hΦ]
    simp only [g,rootSynthesis_apply,Matrix.trace_sum,Matrix.trace_smul,htr]
  have hΦpair (M N : Matrix ι ι ℂ) : (Φ M*Φ N).trace=(M*N).trace := by
    obtain ⟨v,rfl⟩ := hf M
    obtain ⟨w,rfl⟩ := hf N
    rw [hΦ,hΦ]
    rw [show f w=∑ i, w i • R i from rootSynthesis_apply R w,
      show g w=∑ i, w i • S i from rootSynthesis_apply S w]
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℂ => w i • x) (hp v i).symm)
  refine ⟨Φ,?_,?_,hΦpair⟩
  · intro i
    have h₁ : f (Pi.single i 1)=R i := by simp [f,Pi.single_apply]
    have h₂ : g (Pi.single i 1)=S i := by simp [g,Pi.single_apply]
    rw [←h₁,hΦ,h₂]
  · apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    obtain ⟨M,rfl⟩ := Φ.surjective A
    rw [hΦpair,Matrix.one_mul,Matrix.one_mul,hΦtr]

/-- A constant nonzero trace and a spanning trace-free family recover the
full raw matrix space. -/
theorem spanning_raw_roots_of_tracefree [Nonempty ι] [Nonempty X] (R : X → Mat ι)
    (τ : ℂ) (hτ : τ ≠ 0) (htr : ∀ i, (R i).trace=τ)
    (hzero : ∑ i, traceFree (R i)=0)
    (hspan : Submodule.span ℂ (Set.range (fun i => traceFree (R i)))=⊤) :
    Submodule.span ℂ (Set.range R)=⊤ := by
  classical
  let S := Submodule.span ℂ (Set.range R)
  let d := (Fintype.card ι:ℂ)
  let v := (Fintype.card X:ℂ)
  let c := v*(τ/d)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv : v ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : c ≠ 0 := mul_ne_zero hv (div_ne_zero hτ hd)
  have hs : (∑ i, R i)=c • (1:Mat ι) := by
    have he := congrArg Subtype.val hzero
    rw [Submodule.coe_sum] at he
    change (∑ i, (R i-((R i).trace/d) • (1:Mat ι)))=0 at he
    rw [Finset.sum_sub_distrib,sub_eq_zero] at he
    simp only [htr,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ,smul_smul] at he
    exact he
  have hR (i : X) : R i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hI : (1:Mat ι) ∈ S := by
    have he : c⁻¹ • (∑ i, R i) ∈ S := S.smul_mem _ (S.sum_mem fun i _ => hR i)
    rwa [hs,smul_smul,inv_mul_cancel₀ hc,one_smul] at he
  have hZ : (⊤ : Submodule ℂ (TraceZero ι)).map (TraceZero ι).subtype ≤ S := by
    rw [←hspan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    change R i-((R i).trace/d) • (1:Mat ι) ∈ S
    exact S.sub_mem (hR i) (S.smul_mem _ hI)
  apply top_unique
  intro M _
  have hM : (traceFree M).val ∈ S := hZ ⟨traceFree M,Submodule.mem_top,rfl⟩
  have he := S.add_mem hM (S.smul_mem (M.trace/d) hI)
  change (M-(M.trace/d) • (1:Mat ι))+(M.trace/d) • 1 ∈ S at he
  rwa [sub_add_cancel] at he

/-- The actual line-transvection matrices span the full source algebra. -/
theorem psu_two_moment_two_raw_line_span {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2)
    {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r)
    (T : UnitaryLines h r ε → G) (η : G →* Equiv.Perm (UnitaryLines h r ε))
    (τ : ℂ) (hτ : τ ≠ 0) (htr : ∀ L, Matrix.trace (ρ (T L)).val=τ)
    (hT : ∀ L, T L ∉ Subgroup.center G)
    (hG : ∀ g L, g*T L*g⁻¹=T (η g L)) :
    Submodule.span ℂ (Set.range (fun L => (ρ (T L)).val))=⊤ := by
  classical
  let X := UnitaryLines h r ε
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  obtain ⟨L₀⟩ := unitaryLines_nonempty (ε:=ε) h hr
  let _ : Nonempty X := ⟨L₀⟩
  let σ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  let _ : Representation.IsIrreducible σ := traceZero_irreducible ρ hd hm
  let L (i : X) := traceFree (ρ (T i)).val
  have hL (g : G) (i : X) : L (η g i)=σ g (L i) := by
    apply Subtype.ext
    change (traceFree (ρ (T (η g i))).val).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (ρ (T i)).val).val
    rw [traceFree_conjugation,psu_matrix_conj ρ g (T i) _ (hG g i)]
  have hspan := span_eq_top_of_irreducible_orbit σ (psu_traceFree_ne_zero ρ hρ (hT L₀)) L
    (fun g => ⟨η g L₀,hL g L₀⟩)
  have hW : 1 < finrank ℂ (TraceZero ι) := by
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    omega
  have hsum : ∑ i, L i=0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    simp_rw [map_sum,←hL]
    exact Equiv.sum_comp (η g) L)
  exact spanning_raw_roots_of_tracefree _ τ hτ htr hsum hspan

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
