import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryAxisChart

/-! The regular axis chart on projective opponents and its actual line
adjacency valency and disjoint center-pair neighborhoods. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module CFSG.LinearGroups CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LocalAnalysis.GorensteinLyons CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.GorensteinLyons.FourUnitary.AxisFlag
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)

local notation "V" => HypIndex r ε → F
local notation "B" => hypForm h r ε
local notation "X" => UnitaryLines h r ε

/-- Opposite isotropic lines have a unique vector whose pairing with the
fixed nonzero isotropic vector is one. -/
def hypNormalizedOppositeLines (L : X) {e : V}
    (hL : (L : Submodule F V) = F ∙ e) :
    {v : V // B v v=0 ∧ B e v=1} ≃ {M : X // ¬ LineOrth h L M} := by
  let φ (v : {v : V // B v v=0 ∧ B e v=1}) : {M : X // ¬ LineOrth h L M} :=
    ⟨⟨F ∙ v.val,span_mem_hypIsotropicLines h (fun he => by simpa [he] using v.property.2) v.property.1⟩,
      fun he => by
        change SubOrtho B (L : Submodule F V) (F ∙ v.val) at he
        rw [hL] at he
        have heq := (orth_span_iff e v.val).mp he
        exact zero_ne_one (heq.symm.trans v.property.2)⟩
  refine Equiv.ofBijective φ ⟨?_,?_⟩
  · intro u v hu
    have huv : F ∙ u.val = F ∙ v.val := congrArg (fun t => (t.val : Submodule F V)) hu
    have hm : u.val ∈ F ∙ v.val := huv ▸ Submodule.mem_span_singleton_self u.val
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    have ha₁ : a=1 := by
      have ht := congrArg (B e) ha
      simpa only [map_smul,u.property.2,v.property.2,smul_eq_mul,mul_one] using ht
    exact Subtype.ext (by simpa [ha₁] using ha.symm)
  · rintro ⟨M,hM⟩
    obtain ⟨v,hv,hvv,hspan⟩ := exists_eq_span_of_mem_hypIsotropicLines h M.property
    have hev : B e v ≠ 0 := by
      intro hz
      apply hM
      change SubOrtho B (L : Submodule F V) (M : Submodule F V)
      rw [hL,hspan]
      exact (orth_span_iff e v).mpr hz
    let w := (B e v)⁻¹ • v
    have hww : B w w=0 := by simp [w,hvv]
    have hew : B e w=1 := by simp [w,hev]
    refine ⟨⟨w,hww,hew⟩,Subtype.ext (Subtype.ext ?_)⟩
    change F ∙ w = (M : Submodule F V)
    rw [hspan,Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hev))]

/-- Orthogonality in opposite-line coordinates is the vanishing of the
actual natural Hermitian pairing. -/
theorem hypNormalizedOppositeLines_orth_iff (L : X) {e : V}
    (hL : (L : Submodule F V) = F ∙ e) (u v : {v : V // B v v=0 ∧ B e v=1}) :
    LineOrth h (hypNormalizedOppositeLines h L hL u).val (hypNormalizedOppositeLines h L hL v).val ↔
      B u.val v.val=0 := by
  change SubOrtho B (F ∙ u.val) (F ∙ v.val) ↔ _
  exact orth_span_iff _ _

/-- An opposite line is never orthogonal to both vectors in a center
pair. The proof uses the actual axial translation on normalized vectors. -/
theorem axisOppositePair_no_common {e f : V} (he : B e e=0) (hf : B f f=0)
    (hef : B e f=1) (g k : axisKernel B e) :
    let z : axisKernel B e :=
      ⟨hermTransvectionGL B he 1,transvectionGL_mem_axisKernel (hypForm_isSymm h) he⟩
    ¬ (B (axisApply g f) (axisApply k f)=0 ∧ B (axisApply (z*g) f) (axisApply k f)=0) := by
  intro z hzero
  have heq : axisApply (z*g) f = axisApply g f+e := by
    change (hermTransvectionGL B he 1 : V →ₗ[F] V) (axisApply g f) = _
    rw [coe_hermTransvectionGL,transvection_one_apply,(apply_normalized g.property hf hef).2,one_smul]
  rw [heq,LinearMap.map_add₂,hzero.1,(apply_normalized k.property hf hef).2,zero_add] at hzero
  exact one_ne_zero hzero.2

private theorem sum_opposite_partition {I : Type*} [Fintype I] (p : I → Prop)
    [Fintype {i // p i}] [Fintype {i // ¬p i}] (f : I → ℂ) :
    (∑ i : {i // p i}, f i.val) + (∑ i : {i // ¬p i}, f i.val) = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f,
    ← Finset.sum_subtype (Finset.univ.filter (fun i => ¬p i)) (by simp) f]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The number of orthogonal neighbors of an opposite, within the fixed
opposition orbit, obtained by subtracting the common line count. -/
theorem unitaryOpposition_sum_row [Fintype X] (hr : 2 ≤ r) (L : X)
    [Fintype {N : X // ¬ LineOrth h L N}] (M : {M : X // ¬ LineOrth h L M}) :
    let x := unitaryLineParameter r ε
    ∑ N : {N : X // ¬ LineOrth h L N}, unitaryLineIncidence h r ε M.val N.val = (x^2+x)/2 := by
  classical
  let A := unitaryLineIncidence h r ε
  let x := unitaryLineParameter r ε
  let c := (x^2+x-2)/6
  let _ : Finite F := h.finite
  let _ : Fintype {N : X // LineOrth h L N} := Fintype.ofFinite _
  have hM : A L M.val=0 := by simp [A,unitaryLineIncidence,M.property]
  have hm : L ≠ M.val := fun he => M.property (he ▸ lineOrth_self h L)
  have hCM : (A*A) L M.val=c := by
    have he := congrArg (fun Q : Matrix X X ℂ => Q L M.val) (unitaryLineIncidence_sq h hr)
    simpa [A,x,c,Matrix.one_apply,hm,hM,rankThreeAllOnes,M.property,unitaryLineIncidence] using he
  have horth : ∑ N : {N : X // LineOrth h L N}, A M.val N.val = c := by
    calc
      _ = (A*A) L M.val := by
        rw [Matrix.mul_apply,←sum_opposite_partition (fun N : X => LineOrth h L N) (fun N => A L N*A N M.val)]
        have hyes (N : {N : X // LineOrth h L N}) : A L N.val=1 := by
          simp [A,unitaryLineIncidence,N.property]
        have hno (N : {N : X // ¬ LineOrth h L N}) : A L N.val=0 := by
          simp [A,unitaryLineIncidence,N.property]
        have hsym (N : X) : A N M.val=A M.val N := unitaryLineIncidence_comm h N M.val
        simp only [hyes,hno,one_mul,zero_mul,Finset.sum_const_zero,add_zero,hsym]
      _ = c := hCM
  have hsum := sum_opposite_partition (fun N : X => LineOrth h L N) (fun N => A M.val N)
  rw [horth,unitaryLineIncidence_sum_row h hr M.val] at hsum
  change (∑ N : {N : X // ¬ LineOrth h L N}, A M.val N.val) = (x^2+x)/2
  dsimp only [c,x] at hsum ⊢
  linear_combination hsum

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
