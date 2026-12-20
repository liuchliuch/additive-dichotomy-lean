import AdditiveDichotomyRebuild.NativeCentralFittingResidualSocle
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Subgroup.Simple

/-! Actual minimal normal factors in a finite characteristically simple
group. Their simplicity and commuting relations are proved internally. -/
namespace AdditiveDichotomyRebuild.NativeSocleSimpleFactorsBasic
open NativeCentralFittingResidualSocle
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type*} [Group H]

/-- An automorphism carries an actual minimal normal subgroup to another. -/
theorem minimalNormal_map (N : Subgroup H) (hN : MinimalNormal N) (e : H ≃* H) :
    MinimalNormal (N.map e.toMonoidHom) := by
  refine ⟨hN.1.map e.toMonoidHom e.surjective,?_,?_⟩
  · exact fun h => hN.2.1 ((Subgroup.map_eq_bot_iff_of_injective N e.injective).mp h)
  · intro K hK hle
    have hpre : K.comap e.toMonoidHom ≤ N := by
      simpa only [Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective] using
        Subgroup.comap_mono (f := e.toMonoidHom) hle
    have hr : (K.comap e.toMonoidHom).map e.toMonoidHom = K :=
      Subgroup.map_comap_eq_self_of_surjective e.surjective K
    rcases hN.2.2 _ (hK.comap _) hpre with hb | he
    · rw [hb,Subgroup.map_bot] at hr
      exact Or.inl hr.symm
    · rw [he] at hr
      exact Or.inr hr.symm

/-- The socle of an arbitrary group is characteristic, using its actual
family of minimal normal subgroups. -/
instance socle_characteristic : (socle H).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  simp only [socle,sSup_eq_iSup,Subgroup.map_iSup]
  apply iSup_le
  intro N
  apply iSup_le
  intro hN
  exact le_iSup_of_le (N.map e.toMonoidHom)
    (le_iSup_of_le (minimalNormal_map N hN e) le_rfl)

/-- Finite nontrivial characteristic simplicity forces the actual socle
to be the whole group. -/
theorem socle_eq_top [Finite H] [Nontrivial H]
    (hchar : ∀ K : Subgroup H, K.Characteristic → K = ⊥ ∨ K = ⊤) : socle H = ⊤ := by
  rcases hchar (socle H) inferInstance with hb | ht
  · obtain ⟨N,hN,_⟩ := exists_minimal_normal_le (⊤ : Subgroup H) top_ne_bot
    have hle : N ≤ socle H := le_sSup hN
    rw [hb] at hle
    exact False.elim (hN.2.1 (le_bot_iff.mp hle))
  · exact ht

/-- Different actual minimal normal subgroups intersect trivially. -/
theorem minimalNormal_disjoint (N M : Subgroup H)
    (hN : MinimalNormal N) (hM : MinimalNormal M) (hne : N ≠ M) : Disjoint N M := by
  have := hN.1
  have := hM.1
  rcases hN.2.2 (N ⊓ M) inferInstance inf_le_left with hb | he
  · exact disjoint_iff.mpr hb
  · have hNM : N ≤ M := he ▸ inf_le_right
    rcases hM.2.2 N hN.1 hNM with hn | hm
    · exact False.elim (hN.2.1 hn)
    · exact False.elim (hne hm)

/-- Their actual elements commute, by the commutator-in-intersection
lemma for normal subgroups. -/
theorem minimalNormal_centralizes (N M : Subgroup H)
    (hN : MinimalNormal N) (hM : MinimalNormal M) (hne : N ≠ M) :
    N ≤ Subgroup.centralizer (M : Set H) := by
  have := hN.1
  have := hM.1
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (Subgroup.commutator_eq_bot_of_disjoint (minimalNormal_disjoint N M hN hM hne))

/-- When the minimal normal subgroups generate the group, an element of
one factor centralizing that factor is central in the whole group. -/
theorem factor_inf_centralizer_le_center (hs : socle H = ⊤)
    (N : Subgroup H) (hN : MinimalNormal N) :
    N ⊓ Subgroup.centralizer (N : Set H) ≤ Subgroup.center H := by
  intro x hx
  have hgen : socle H ≤ Subgroup.centralizer ({x} : Set H) := by
    apply sSup_le
    intro M hM y hy
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    by_cases he : M = N
    · subst M
      exact hx.2 y hy
    · exact (minimalNormal_centralizes N M hN hM (Ne.symm he) hx.1 y hy)
  rw [hs] at hgen
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact Subgroup.mem_centralizer_singleton_iff.mp (hgen (Subgroup.mem_top y))

/-- Every actual minimal normal factor is a simple group when these
factors generate the whole group. Normality inside a factor is promoted
to ambient normality using all the other commuting factors. -/
theorem minimalNormal_isSimpleGroup (hs : socle H = ⊤)
    (N : Subgroup H) (hN : MinimalNormal N) : IsSimpleGroup N := by
  apply Subgroup.isSimpleGroup_iff.mpr
  refine ⟨hN.2.1,?_⟩
  intro K hKN hK
  have hnorm : K.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← hs]
    apply sSup_le
    intro M hM
    by_cases he : M = N
    · subst M
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mp hK
    · exact ((minimalNormal_centralizes M N hM hN he).trans
        (Subgroup.centralizer_le hKN)).trans (Subgroup.centralizer_le_normalizer _)
  exact hN.2.2 K hnorm hKN

/-- Centerlessness of the original group makes each actual factor
nonabelian, rather than permitting cyclic simple factors. -/
theorem minimalNormal_nonabelian (hs : socle H = ⊤) (hz : Subgroup.center H = ⊥)
    (N : Subgroup H) (hN : MinimalNormal N) : ¬ IsMulCommutative N := by
  intro ha
  have hc : N ≤ Subgroup.centralizer (N : Set H) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr ha
  have hn : N ≤ Subgroup.center H :=
    (le_inf le_rfl hc).trans (factor_inf_centralizer_le_center hs N hN)
  rw [hz] at hn
  exact hN.2.1 (le_bot_iff.mp hn)

end
end AdditiveDichotomyRebuild.NativeSocleSimpleFactorsBasic
