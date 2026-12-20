import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatives
import CFSG.RankThree.Literature.FSmithOrthogonal

/-! The quotient and centralizer in the orthogonal-core branch of the
rank-three Pauli action. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.RankThree.Literature.FSmith CFSG.RankThree.OrthogonalInvolutions
open NativeBinaryQuadraticLevels NativeCharacteristicPCore
open QuadraticMap Module
open scoped commutatorElement

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {A : QuadraticForm (ZMod 2) V} {Q : Subgroup (V ≃ₗ[ZMod 2] V)}

private theorem contained_orthogonal_core_normal
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (hE : elementaryGroup A ≤ Q) :
    ((elementaryGroup A).subgroupOf Q).Normal :=
  (Subgroup.normal_subgroupOf_iff hE).mpr fun _ _ hx hg =>
    conj_mem_elementaryGroup (hQ hg) hx

section Index

variable [FiniteDimensional (ZMod 2) V]

/-- The elementary orthogonal group here is the kernel of the actual
Dickson invariant, so its index in any containing orthogonal subgroup
divides two. -/
theorem orthogonal_core_index_dvd_two (hA : A.polarBilin.Nondegenerate)
    (hd : 6 ≤ finrank (ZMod 2) V)
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (hE : elementaryGroup A ≤ Q) :
    (elementaryGroup A).relIndex Q ∣ 2 := by
  have hEq : elementaryGroup A = omegaGroup A hA :=
    (commutator_orthogonalGroup_eq_elementaryGroup_f2 hA (by omega) (Or.inl (by omega))).symm.trans
      (commutator_orthogonalGroup_eq_omegaGroup hA hd)
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank (ZMod 2) V)
  have hidx : (elementaryGroup A).relIndex (TauCeti.QuadraticMap.orthogonalGroup A) = 2 := by
    rw [hEq]
    exact relIndex_omegaGroup A hA
  exact ⟨Q.relIndex (TauCeti.QuadraticMap.orthogonalGroup A),
    hidx.symm.trans (Subgroup.relIndex_mul_relIndex _ _ _ hE hQ).symm⟩

/-- The intermediate quotient is abelian, using the actual derived group
of the ambient orthogonal group. -/
theorem orthogonal_core_quotient_commutative (hA : A.polarBilin.Nondegenerate)
    (hd : 6 ≤ finrank (ZMod 2) V)
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (hE : elementaryGroup A ≤ Q) :
    let S := (elementaryGroup A).subgroupOf Q
    let _ : S.Normal := contained_orthogonal_core_normal hQ hE
    IsMulCommutative (Q ⧸ S) := by
  let _ := contained_orthogonal_core_normal hQ hE
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  change ⁅x.val,y.val⁆ ∈ elementaryGroup A
  rw [← commutator_orthogonalGroup_eq_elementaryGroup_f2 hA (by omega) (Or.inl (by omega))]
  exact Subgroup.commutator_mem_commutator (hQ x.property) (hQ y.property)

theorem orthogonal_core_quotient_solvable (hA : A.polarBilin.Nondegenerate)
    (hd : 6 ≤ finrank (ZMod 2) V)
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (hE : elementaryGroup A ≤ Q) :
    let S := (elementaryGroup A).subgroupOf Q
    let _ : S.Normal := contained_orthogonal_core_normal hQ hE
    Group.IsSolvable (Q ⧸ S) := by
  let _ := contained_orthogonal_core_normal hQ hE
  exact Group.isSolvable_of_comm (isMulCommutative_iff.mp
    (orthogonal_core_quotient_commutative hA hd hQ hE))

end Index

/-- The centralizer injects into the index-two quotient because the core
is centerless. The level-transitive binary representation is faithful
and irreducible, which kills this normal two-subgroup. -/
theorem orthogonal_core_centralizer_eq_bot
    {k : ℕ} (hk : 2 ≤ k) {ε : Bool} (hstd : IsStdSpace ε A (k+1))
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hE : elementaryGroup A ≤ Q)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) :
    Subgroup.centralizer (((elementaryGroup A).subgroupOf Q) : Set Q) = ⊥ := by
  obtain ⟨hfd,hd,hnd⟩ : FiniteDimensional (ZMod 2) V ∧
      finrank (ZMod 2) V = 2*(k+1) ∧ A.polarBilin.Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hstd
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hstd
      exact isometry_plus_facts e he
  let _ := hfd
  let _ : Finite V := Module.finite_of_finite (ZMod 2)
  obtain ⟨hS,_,hSimple,hNonComm⟩ := orthogonal_core_of_containment hk A hstd Q
    (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hQ g.property) x) hE
  let E := elementaryGroup A
  let S : Subgroup Q := E.subgroupOf Q
  let _ : S.Normal := hS
  let C : Subgroup Q := Subgroup.centralizer (S : Set Q)
  have hZ : Subgroup.center E = ⊥ := by
    let _ : IsSimpleGroup E := hSimple
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center E)).resolve_right ?_
    intro ht
    obtain ⟨a,b,hab⟩ := hNonComm
    have ha : a ∈ Subgroup.center E := ht ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp ha b).symm
  let f : C →* (Q ⧸ S) := (QuotientGroup.mk' S).comp C.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr fun c hc => by
    have hcs : c.val ∈ S := (QuotientGroup.eq_one_iff c.val).mp hc
    let cE : E := ⟨c.val.val,hcs⟩
    have hcE : cE ∈ Subgroup.center E := Subgroup.mem_center_iff.mpr fun x => by
      let xQ : Q := ⟨x.val,hE x.property⟩
      have he := Subgroup.mem_centralizer_iff.mp c.property xQ
        (show xQ ∈ S from x.property)
      exact Subtype.ext (congrArg (fun z : Q => z.val) he)
    have he : cE = 1 := Subgroup.mem_bot.mp (hZ ▸ hcE)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : E => z.val) he))
  have hdvd : Nat.card C ∣ 2 := (Subgroup.card_dvd_of_injective f hf).trans
    (orthogonal_core_index_dvd_two hnd (by omega) hQ hE)
  have hC2 : IsPGroup 2 C := IsPGroup.of_card_dvd_pow (n := 1) (by simpa using hdvd)
  let ρ : Representation (ZMod 2) Q V :=
    { toFun := fun g => g.val.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfaith : Function.Injective ρ := fun _ _ hg =>
    Subtype.ext (LinearEquiv.toLinearMap_injective hg)
  let _ : Representation.IsIrreducible ρ := irreducible_of_level_transitive hnd (by omega) ρ htrans
  exact normal_p_subgroup_eq_bot ρ hfaith C hC2

end AdditiveDichotomyRebuild.NativePauliRankThreeCore
