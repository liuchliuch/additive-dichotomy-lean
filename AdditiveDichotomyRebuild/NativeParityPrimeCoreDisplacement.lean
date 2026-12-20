import AdditiveDichotomyRebuild.NativeParityPrimeCoreRecognition
import AdditiveDichotomyRebuild.NativePauliMomentOrbits

/-! Turn a trace witness in the original unitary parity sector into a
rank-one transvection of its Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativeParityPrimeCore

open GateSemantics NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open CFSG.ClassicalGroups.Alternating CFSG.LocalAnalysis.ComponentInitial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Linear

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
variable {B : LinearMap.BilinForm (ZMod 2) V}

/-- Over the binary field, an isometry of a nondegenerate alternating form
with displacement rank one is the transvection with that image line. -/
theorem exists_transvection_eq_of_rank_one
    (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (g : LinearMap.GeneralLinearGroup (ZMod 2) V) (hg : g ∈ bilinIsometryGroup B)
    (hr : Module.finrank (ZMod 2) ((g : V →ₗ[ZMod 2] V) - LinearMap.id).range = 1) :
    ∃ u : V, u ≠ 0 ∧ g = symplecticTransvection B hB u 1 := by
  let D := (g : V →ₗ[ZMod 2] V) - LinearMap.id
  have hrank : Module.finrank (ZMod 2) D.range = 1 := hr
  have hne : D.range ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hrank
    omega
  obtain ⟨u,hu,hu0⟩ := D.range.ne_bot_iff.mp hne
  have hline : (ZMod 2) ∙ u = D.range := by
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    rw [finrank_span_singleton hu0,hrank]
  obtain ⟨y,hy⟩ := hu
  have hy' : (g : V →ₗ[ZMod 2] V) y = y + u := by
    change (g : V →ₗ[ZMod 2] V) y-y = u at hy
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)
  have hscalar (x : V) : ∃ c : ZMod 2, (g : V →ₗ[ZMod 2] V) x = x + c • u := by
    have hx : D x ∈ (ZMod 2) ∙ u := hline.symm ▸ LinearMap.mem_range_self D x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    change c • u = (g : V →ₗ[ZMod 2] V) x-x at hc
    exact ⟨c,(sub_eq_iff_eq_add.mp hc.symm).trans (add_comm _ _)⟩
  have hpair (x : V) (c : ZMod 2) (hx : (g : V →ₗ[ZMod 2] V) x = x + c • u) :
      B x u + c * B u y = 0 := by
    have h := (mem_bilinIsometryGroup.mp hg) x y
    rw [hx,hy'] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.self_eq_zero, mul_zero, add_zero] at h
    linear_combination h
  have hUy : B u y = 1 := by
    have h01 := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (B u y)
    refine h01.resolve_left fun h0 => hu0 (hnd.2 u fun x => ?_)
    obtain ⟨c,hc⟩ := hscalar x
    simpa only [h0,mul_zero,add_zero] using hpair x c hc
  refine ⟨u,hu0,Units.ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨c,hc⟩ := hscalar x
  have hcu : c = B x u :=
    (show ∀ a b : ZMod 2, a+b = 0 → b = a by decide) _ _
      (by simpa only [hUy,mul_one] using hpair x c hc)
  change (g : V →ₗ[ZMod 2] V) x = (symplecticTransvection B hB u 1 : V →ₗ[ZMod 2] V) x
  rw [hc,hcu,symplecticTransvection_apply,one_mul]

end Linear

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p * p = 1)] [FiniteDimensional (ZMod 2) (Additive P)]
variable {d : ℕ} {e : Bit}
variable (s : System P (parityLabels (d+1) e))
    (L : Subgroup (SectorUnitary d e))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))

/-- A physical unitary with this squared trace witnesses full symplectic
recognition whenever the actual Pauli quotient is transitive. -/
theorem linearPauliAction_range_eq_symplectic_of_trace
    (htrans : ∀ u v : Additive P, u ≠ 0 → v ≠ 0 → ∃ g : L,
      binaryAction (pauliAction s L hN g) u = v)
    (g : L) (hdim : 1 ≤ Module.finrank (ZMod 2) (Additive P))
    (htrace : ‖Matrix.trace g.val.val‖^2 =
      (2:ℝ) ^ (Module.finrank (ZMod 2) (Additive P)-1)) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  let U := Unitary.toUnits g.val
  have hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat (parityLabels (d+1) e)) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp g.val.property, Matrix.mem_unitaryGroup_iff.mp g.val.property⟩
  have hσ : RealizesAction s U (pauliAction s L hN g) := by
    rw [pauliAction_apply]
    exact labelActionOfNormalizer_realizes s U (hN g)
  have hr := rank_binaryAction_sub_id_of_trace s U _ hσ hU 1 hdim htrace
  have hg : linearPauliAction s L hN g ∈ bilinIsometryGroup (form s) :=
    linearPauliAction_range_le s L hN ⟨g,rfl⟩
  obtain ⟨u,hu,he⟩ := exists_transvection_eq_of_rank_one
    (form_alternating s) (form_nondegenerate s) _ hg hr
  exact linearPauliAction_range_eq_symplectic s L hN u (fun v hv => htrans u v hu hv) ⟨g,he⟩

/-- Fourth moment two supplies the required transitivity of the original
Pauli labels. The remaining trace witness supplies its transvection. -/
theorem linearPauliAction_range_eq_symplectic_of_moment_two_and_trace [Fintype L]
    (hm : FiniteMoment.fourthMoment (fun a : L => a.val.val) = 2)
    (g : L) (hdim : 1 ≤ Module.finrank (ZMod 2) (Additive P))
    (htrace : ‖Matrix.trace g.val.val‖^2 =
      (2:ℝ) ^ (Module.finrank (ZMod 2) (Additive P)-1)) :
    (linearPauliAction s L hN).range = bilinIsometryGroup (form s) := by
  apply linearPauliAction_range_eq_symplectic_of_trace s L hN _ g hdim htrace
  intro u v hu hv
  let ρ : L →* MatUnit (parityLabels (d+1) e) := Unitary.toUnits.comp L.subtype
  have hU (a : L) : FiniteFormExtension.IsUnitaryMatrix (ρ a : Mat (parityLabels (d+1) e)) :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp a.val.property, Matrix.mem_unitaryGroup_iff.mp a.val.property⟩
  have hs (a : L) : RealizesAction s (ρ a) (pauliAction s L hN a) := by
    rw [pauliAction_apply]
    exact labelActionOfNormalizer_realizes s _ (hN a)
  obtain ⟨a, ha⟩ := NativePauliMomentOrbits.nonidentity_labels_transitive_of_moment_two
    s ρ (pauliAction s L hN) hs hU hm u.toMul v.toMul
    (fun h => hu (congrArg Additive.ofMul h)) (fun h => hv (congrArg Additive.ofMul h))
  exact ⟨a,congrArg Additive.ofMul ha⟩

end
end AdditiveDichotomyRebuild.NativeParityPrimeCore
