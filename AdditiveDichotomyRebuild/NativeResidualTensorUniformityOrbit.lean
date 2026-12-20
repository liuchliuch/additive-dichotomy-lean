import AdditiveDichotomyRebuild.NativeResidualTensorFactorsPermutation

/-! The original ambient group, rather than the full abstract automorphism
group, acts transitively on the simple factors of its minimal normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorUniformity
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsBasic
open NativeSocleSimpleFactorsProduct NativeResidualTensorFactorsPermutation
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type*} [Group Q] (N : Subgroup Q) [N.Normal]

/-- Join of the images under actual ambient conjugations. -/
def ambientOrbitSup (P : Subgroup N) : Subgroup N :=
  ⨆ q : Q, P.map (MulAut.conjNormal (H := N) q).toMonoidHom

theorem le_ambientOrbitSup (P : Subgroup N) : P ≤ ambientOrbitSup N P := by
  have h := le_iSup (fun q : Q => P.map (MulAut.conjNormal (H := N) q).toMonoidHom) 1
  rw [map_one] at h
  change P.map (MonoidHom.id N) ≤ ambientOrbitSup N P at h
  simpa only [Subgroup.map_id] using h

theorem map_ambientOrbitSup_le (P : Subgroup N) (g : Q) :
    (ambientOrbitSup N P).map (MulAut.conjNormal (H := N) g).toMonoidHom ≤
      ambientOrbitSup N P := by
  rw [ambientOrbitSup, Subgroup.map_iSup]
  apply iSup_le
  intro q
  rw [Subgroup.map_map]
  have he : (MulAut.conjNormal (H := N) g).toMonoidHom.comp
      (MulAut.conjNormal (H := N) q).toMonoidHom =
      (MulAut.conjNormal (H := N) (g * q)).toMonoidHom := by
    ext x
    rw [map_mul]
    rfl
  rw [he]
  exact le_iSup (fun a : Q => P.map (MulAut.conjNormal (H := N) a).toMonoidHom) (g * q)

instance ambientOrbitSup_map_normal (P : Subgroup N) :
    ((ambientOrbitSup N P).map N.subtype).Normal where
  conj_mem x hx g := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨MulAut.conjNormal (H := N) g y, ?_, rfl⟩
    exact map_ambientOrbitSup_le N P g ⟨y,hy,rfl⟩

/-- Ambient minimal normality forces each nontrivial conjugation orbit
to generate all of the subgroup. Characteristic simplicity alone is not used. -/
theorem ambientOrbitSup_eq_top (hN : MinimalNormal N)
    (P : Subgroup N) (hP : P ≠ ⊥) : ambientOrbitSup N P = ⊤ := by
  rcases hN.2.2 ((ambientOrbitSup N P).map N.subtype) inferInstance
    (Subgroup.map_subtype_le _) with hb | ht
  · have ho : ambientOrbitSup N P = ⊥ :=
      Subgroup.map_subtype_inj.mp (by simpa using hb)
    exact False.elim (hP (le_bot_iff.mp (ho ▸ le_ambientOrbitSup N P)))
  · apply Subgroup.map_subtype_inj.mp
    simpa only [Subgroup.map_top, Subgroup.range_subtype] using ht

/-- Every pair of actual simple factors is related by conjugation from
the original ambient group. The centerless hypothesis is intrinsic to N. -/
theorem factors_ambient_conjugate (hN : MinimalNormal N)
    (hz : Subgroup.center N = ⊥) (i j : Factor N) :
    ∃ q : Q, i.val.map (MulAut.conjNormal (H := N) q).toMonoidHom = j.val := by
  by_contra hn
  have hc : ambientOrbitSup N i.val ≤ Subgroup.centralizer (j.val : Set N) := by
    apply iSup_le
    intro q
    exact minimalNormal_centralizes _ j.val
      (minimalNormal_map i.val i.property (MulAut.conjNormal (H := N) q)) j.property
      (fun he => hn ⟨q,he⟩)
  rw [ambientOrbitSup_eq_top N hN i.val i.property.2.1] at hc
  have hj : j.val ≤ Subgroup.center N :=
    Subgroup.centralizer_eq_top_iff_subset.mp (top_le_iff.mp hc)
  rw [hz] at hj
  exact j.property.2.1 (le_bot_iff.mp hj)

theorem factorPermutation_ambient_transitive (hN : MinimalNormal N)
    (hz : Subgroup.center N = ⊥) (i j : Factor N) :
    ∃ q : Q, factorPermutation (MulAut.conjNormal (H := N) q) i = j := by
  obtain ⟨q,hq⟩ := factors_ambient_conjugate N hN hz i j
  exact ⟨q,Subtype.ext hq⟩

section Projective
variable {G : Type*} [Group G]
  (T : Subgroup (G ⧸ Subgroup.center G)) [T.Normal]

/-- The quotient conjugator is lifted to an actual element of G. -/
theorem ambientFactorPermutation_transitive (hT : MinimalNormal T)
    (hz : Subgroup.center T = ⊥) (i j : Factor T) :
    ∃ g : G, ambientFactorPermutation T g i = j := by
  obtain ⟨q,hq⟩ := factorPermutation_ambient_transitive T hT hz i j
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g,hq⟩

end Projective
end
end AdditiveDichotomyRebuild.NativeResidualTensorUniformity
