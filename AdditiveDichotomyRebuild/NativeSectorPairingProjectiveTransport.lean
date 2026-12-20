import AdditiveDichotomyRebuild.NativeDihedralFixedFieldPrimes
import CFSG.LieType.Steinberg.CentralExt.SpThree

/-! Native scalar commutators survive unchanged when a finite form
image is normalized projectively. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open Representation NativeWeilFusionCapacity PerfectProjectiveCentralizer
open CFSG.LieType.Steinberg.CentralExt
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem scalarEndUnits_mem_center (z : ℂˣ) :
    scalarEndUnits V z ∈ Subgroup.center (Module.End ℂ V)ˣ := by
  apply Subgroup.mem_center_iff.mpr
  exact fun A => (scalarEndUnits_central z A).symm

private theorem units_eq_mul_scalar_of_projective_eq (u v : (Module.End ℂ V)ˣ)
    (h : (QuotientGroup.mk u : MultiplicityProjective V) = QuotientGroup.mk v) :
    ∃ z : ℂˣ, u = v * scalarEndUnits V z := by
  obtain ⟨z,hz⟩ := (QuotientGroup.eq_iff_div_mem).mp h
  have hz' : scalarEndUnits V z = u/v := hz
  refine ⟨z,?_⟩
  calc
    u = (u/v)*v := (div_mul_cancel u v).symm
    _ = scalarEndUnits V z*v := by rw [← hz']
    _ = v*scalarEndUnits V z := scalarEndUnits_central z v

variable {Γ Δ P : Type} [Group Γ] [Group Δ] [CommGroup P] [Nontrivial V] {p : ℕ}
variable {η : Representation ℂ Δ V} {θ : Representation ℂ Γ V}

/-- Move the actual pairing subgroup to a representation with the
same projective image, preserving its labels and commutator scalars. -/
def SectorPairingData.of_same_projective_image (D : SectorPairingData η P p)
    (hImage : (projectivize θ).range = (projectivize η).range) : SectorPairingData θ P p := by
  let q := (projectivize η).comp D.subgroup.subtype
  have hK : q.ker ≤ D.labels.ker := by
    intro a hqa
    apply MonoidHom.mem_ker.mpr
    apply D.nondegenerate
    intro u
    obtain ⟨b,rfl⟩ := D.surjective u
    obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hqa)
    have hz' : scalarEndUnits V z = η.toHomUnits a.val := hz
    have hab : groupCommutator (η.toHomUnits a.val) (η.toHomUnits b.val) = 1 := by
      rw [← hz']
      exact (groupCommutator_eq_one_iff _ _).mpr (scalarEndUnits_central z _)
    have he := (D.commutator a b).symm.trans hab
    exact (scalarEndUnits_injective (M := V)) (he.trans (map_one (scalarEndUnits V)).symm)
  let eq := QuotientGroup.quotientKerEquivRange q
  let lab := (QuotientGroup.lift q.ker D.labels hK).comp eq.symm.toMonoidHom
  have hLab (a : D.subgroup) : lab (q.rangeRestrict a) = D.labels a := by
    have hEq : eq (QuotientGroup.mk a) = q.rangeRestrict a := rfl
    change QuotientGroup.lift q.ker D.labels hK (eq.symm (q.rangeRestrict a)) = _
    rw [← hEq,eq.symm_apply_apply]
    rfl
  let S := q.range.comap (projectivize θ)
  let L := lab.comp ((projectivize θ).subgroupComap q.range)
  have hLift (a : S) : ∃ b : D.subgroup, q b = projectivize θ a.val := a.property
  have hLabels (a : S) (b : D.subgroup) (h : q b = projectivize θ a.val) : L a = D.labels b := by
    change lab ((projectivize θ).subgroupComap q.range a) = _
    have he : (projectivize θ).subgroupComap q.range a = q.rangeRestrict b := Subtype.ext h.symm
    rw [he,hLab]
  refine {
    nontrivial := D.nontrivial
    subgroup := S
    labels := L
    surjective := ?_
    pairing := D.pairing
    nondegenerate := D.nondegenerate
    exponent := D.exponent
    scalarKernel := ?_
    commutator := ?_ }
  · intro x
    obtain ⟨b,rfl⟩ := D.surjective x
    have hb : q b ∈ (projectivize η).range := ⟨b.val,rfl⟩
    rw [← hImage] at hb
    obtain ⟨a,ha⟩ := hb
    let y : S := ⟨a,⟨b,ha.symm⟩⟩
    exact ⟨y,hLabels y b ha.symm⟩
  · intro a ha
    obtain ⟨b,hb⟩ := hLift a
    have h := D.scalarKernel b ((hLabels a b hb).symm.trans ha)
    exact hb.symm.trans h
  · intro a b
    obtain ⟨u,hu⟩ := hLift a
    obtain ⟨v,hv⟩ := hLift b
    obtain ⟨z,hz⟩ := units_eq_mul_scalar_of_projective_eq _ _ hu.symm
    obtain ⟨w,hw⟩ := units_eq_mul_scalar_of_projective_eq _ _ hv.symm
    change groupCommutator (θ.toHomUnits a.val) (θ.toHomUnits b.val) =
      scalarEndUnits V (D.pairing (L a) (L b))
    rw [hLabels a u hu,hLabels b v hv,hz,hw]
    change ⁅η.toHomUnits u.val * scalarEndUnits V z,
      η.toHomUnits v.val * scalarEndUnits V w⁆ = _
    rw [TorusLift.commutatorElement_mul_central_left (scalarEndUnits_mem_center z),
      TorusLift.commutatorElement_mul_central_right (scalarEndUnits_mem_center w)]
    exact D.commutator u v

end
end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
