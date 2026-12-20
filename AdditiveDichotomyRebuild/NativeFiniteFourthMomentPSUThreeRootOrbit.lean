import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeGeometry

/-! The root-center subgroups form the genuine isotropic-point orbit
under the full permutation normalizer of the unitary rank-one socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag

noncomputable section
set_option maxHeartbeats 1500000

variable {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

abbrev UnitaryThreePoint := hypIsotropicLines h 1 1

private theorem root_center_map_fix {s : Equiv.Perm (UnitaryThreePoint h)}
    (hs : s ∈ lineNormalizer h 1 1) (hfix : s (infL h) = infL h) :
    (rkOneC h).map (MulAut.conj s).toMonoidHom = rkOneC h := by
  let a := conjUStar h hs hfix
  have hcomp : (MulAut.conj s).toMonoidHom.comp (rkOneUStar h).subtype =
      (rkOneUStar h).subtype.comp a.toMonoidHom := by
    ext u
    rfl
  have hcenter : (Subgroup.center (rkOneUStar h)).map a.toMonoidHom =
      Subgroup.center (rkOneUStar h) := Subgroup.map_center_eq a
  rw [rkOneC_eq_center, Subgroup.map_map, hcomp, ← Subgroup.map_map, hcenter]

private theorem exists_unitaryThreePoint_transport (x : UnitaryThreePoint h) :
    ∃ g : rkOneG h, g.val (infL h) = x := by
  by_cases hx : x = infL h
  · exact ⟨1,hx.symm⟩
  · obtain ⟨g,hg,ha,_⟩ := rkOneG_two_transitive h (infL h) (zeroL h) x (infL h)
      zeroL_ne_infL.symm hx
    exact ⟨⟨g,hg⟩,ha⟩

private noncomputable def pointTransport (x : UnitaryThreePoint h) : rkOneG h :=
  (exists_unitaryThreePoint_transport h x).choose

private theorem pointTransport_inf (x : UnitaryThreePoint h) :
    (pointTransport h x).val (infL h) = x := (exists_unitaryThreePoint_transport h x).choose_spec

/-- The projective central root subgroup attached to an actual point. -/
def unitaryThreePointRoot (x : UnitaryThreePoint h) : Subgroup (Equiv.Perm (UnitaryThreePoint h)) :=
  (rkOneC h).map (MulAut.conj (pointTransport h x).val).toMonoidHom

theorem unitaryThreePointRoot_inf :
    unitaryThreePointRoot h (infL h) = rkOneC h := by
  apply root_center_map_fix
  · exact Subgroup.le_normalizer (pointTransport h (infL h)).property
  · exact pointTransport_inf h (infL h)

theorem unitaryThreePointRoot_le (x : UnitaryThreePoint h) :
    unitaryThreePointRoot h x ≤ rkOneG h := by
  rintro _ ⟨g,hg,rfl⟩
  exact mul_mem (mul_mem (pointTransport h x).property (rkOneUStar_le_rkOneG h (rkOneC_le h hg)))
    (inv_mem (pointTransport h x).property)

theorem card_unitaryThreePointRoot (x : UnitaryThreePoint h) :
    Nat.card (unitaryThreePointRoot h x) = p^f := by
  rw [unitaryThreePointRoot,Subgroup.card_map_of_injective (MulAut.conj _).injective,
    card_unitary_three_root_center]

/-- The whole actual automorphism normalizer transports the literal
subgroups equivariantly, including automorphisms outside the socle. -/
theorem unitaryThreePointRoot_conjugate {s : Equiv.Perm (UnitaryThreePoint h)}
    (hs : s ∈ lineNormalizer h 1 1) (x : UnitaryThreePoint h) :
    unitaryThreePointRoot h (s x) =
      (unitaryThreePointRoot h x).map (MulAut.conj s).toMonoidHom := by
  let u := (pointTransport h x).val
  let v := (pointTransport h (s x)).val
  let w := v⁻¹*s*u
  have hu : u ∈ lineNormalizer h 1 1 := Subgroup.le_normalizer (pointTransport h x).property
  have hv : v ∈ lineNormalizer h 1 1 := Subgroup.le_normalizer (pointTransport h (s x)).property
  have hw := mul_mem (mul_mem (inv_mem hv) hs) hu
  have hwf : w (infL h) = infL h := by
    change (v⁻¹*s*u) (infL h) = infL h
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    change v.symm (s ((pointTransport h x).val (infL h))) = infL h
    rw [pointTransport_inf, ← pointTransport_inf h (s x)]
    exact v.symm_apply_apply _
  have hfix := root_center_map_fix h hw hwf
  have hcomp : (MulAut.conj v).toMonoidHom.comp (MulAut.conj w).toMonoidHom =
      (MulAut.conj s).toMonoidHom.comp (MulAut.conj u).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change v * (w * g * w⁻¹) * v⁻¹ = s * (u * g * u⁻¹) * s⁻¹
    dsimp only [w]
    group
  change (rkOneC h).map (MulAut.conj v).toMonoidHom =
      ((rkOneC h).map (MulAut.conj u).toMonoidHom).map (MulAut.conj s).toMonoidHom
  have hwC : (rkOneC h).map (MulAut.conj w).toMonoidHom = rkOneC h := hfix
  calc
    _ = ((rkOneC h).map (MulAut.conj w).toMonoidHom).map (MulAut.conj v).toMonoidHom :=
      congrArg (Subgroup.map (MulAut.conj v).toMonoidHom) hwC.symm
    _ = _ := by rw [Subgroup.map_map,Subgroup.map_map,hcomp]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
