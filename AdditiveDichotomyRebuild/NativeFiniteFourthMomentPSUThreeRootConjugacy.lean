import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeActualRoots

/-! The norm torus conjugates every pair of nonidentity roots at the
base unitary point, including their canonical lifts. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple NativeCoprimeCentralRootLift

noncomputable section
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p f : ℕ} (h : UnitaryFieldData p f K)

private theorem root_param_ne_zero {a : K} (ha : a ∈ h.traceZero)
    (hne : rkOneU h 0 a (norm_zero_add_trace ha) ≠ 1) : a ≠ 0 := by
  rintro rfl
  exact hne (rkOneU_zero_zero h)

/-- The norm map is surjective on the fixed field, and nonzero central
root coordinates differ by a fixed-field scalar. -/
theorem exists_unitaryThree_root_conj
    {x y : Equiv.Perm (UnitaryThreePoint h)} (hx : x ∈ rkOneC h) (hy : y ∈ rkOneC h)
    (hx₁ : x ≠ 1) (hy₁ : y ≠ 1) :
    ∃ t : rkOneG h, t.val*x*t.val⁻¹ = y := by
  obtain ⟨a,ha,rfl⟩ := (mem_rkOneC h).mp hx
  obtain ⟨b,hb,rfl⟩ := (mem_rkOneC h).mp hy
  have ha₀ := root_param_ne_zero h ha hx₁
  have hb₀ := root_param_ne_zero h hb hy₁
  have hbar {z : K} (hz : z ∈ h.traceZero) : h.bar z = -z := by
    have ht := (UnitaryFieldData.mem_traceZero h).mp hz
    change z + h.bar z = 0 at ht
    linear_combination ht
  have hfix : h.bar (b/a) = b/a := by rw [map_div₀,hbar hb,hbar ha,neg_div_neg_eq]
  obtain ⟨s,hs⟩ := h.normHom_surjective ⟨b/a,hfix⟩
  have hNorm : h.norm s = b/a := congrArg Subtype.val hs
  have hs₀ : s ≠ 0 := by
    intro hzero
    rw [hzero,UnitaryFieldData.norm,zero_mul] at hNorm
    exact (div_ne_zero hb₀ ha₀) hNorm.symm
  let u := Units.mk0 s hs₀
  refine ⟨⟨rkOneTElt h u,rkOneT_le_rkOneG h ⟨u,rfl⟩⟩,?_⟩
  rw [rkOneTElt_conj]
  apply rkOneU_congr h
  · simp
  · change h.norm s * a = b
    rw [hNorm,div_mul_cancel₀ _ ha₀]

variable {G : Type} [Group G] [CharP K p]
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G))
variable (e : A.simpleSubgroup ≃* hypPSU h 1 1)
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))

/-- Nonidentity elements of the canonically lifted central root are
conjugate by an actual element of the original group. -/
theorem exists_unitaryThree_root_lift_conj
    (c d : Multiplicative h.traceZero) (hc₁ : c ≠ 1) (hd₁ : d ≠ 1) :
    ∃ g : G, g * (unitaryThreeRootLift A h e hc (infL h) c).val * g⁻¹ =
      (unitaryThreeRootLift A h e hc (infL h) d).val := by
  let P := unitaryThreeSocleProjection A h e
  let T := unitaryThree_root_equiv h (infL h)
  let a := unitaryThreeRootLift A h e hc (infL h) c
  let b := unitaryThreeRootLift A h e hc (infL h) d
  have ha := unitaryThreeRootLift_spec A h e hc (infL h) c
  have hb := unitaryThreeRootLift_spec A h e hc (infL h) d
  have hE (x : Multiplicative h.traceZero) : (T x).val ∈ rkOneC h := by
    rw [← unitaryThreePointRoot_inf h]
    exact (T x).property
  have hN (x : Multiplicative h.traceZero) (hn : x ≠ 1) : (T x).val ≠ 1 := by
    intro he
    apply hn
    exact T.injective ((Subtype.ext he).trans T.map_one.symm)
  obtain ⟨t,ht⟩ := exists_unitaryThree_root_conj h (hE c) (hE d) (hN c hc₁) (hN d hd₁)
  obtain ⟨z,hz⟩ := unitaryThreeSocleProjection_surjective A h e t
  refine ⟨z.val,?_⟩
  have hproj : P (MulAut.conj z a) = P b := by
    apply Subtype.ext
    have ha' : (P a).val = (T c).val := congrArg (fun x : rkOneG h => x.val) ha.1
    have hb' : (P b).val = (T d).val := congrArg (fun x : rkOneG h => x.val) hb.1
    rw [show MulAut.conj z a = z*a*z⁻¹ from rfl,map_mul,map_mul,map_inv,hz]
    change t.val * (P a).val * t.val⁻¹ = (P b).val
    rw [ha',hb']
    exact ht
  have hp : (MulAut.conj z a)^p = 1 := by rw [← map_pow,ha.2,map_one]
  have he := unique_pow_lift
    (unitaryThreeSocleProjection_ker A h e ▸ socleLiftProjection_ker_central A)
    (unitaryThreeSocleProjection_ker A h e ▸ hc) hproj hp hb.2
  exact congrArg (fun x : socleLift A => x.val) he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
