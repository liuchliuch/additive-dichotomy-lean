import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatives
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUNormalizer

/-! Transport the natural unitary endpoints back to the original binary
label action in the rank-three alternative. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

noncomputable section

variable {V K : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

private def transport (e : V ≃+ (Fin n → K)) :
    (V ≃ₗ[ZMod 2] V) →* BinaryAutomorphism K n where
  toFun f := Multiplicative.ofAdd ((e.symm.trans f.toAddEquiv).trans e)
  map_one' := AddEquiv.ext fun x => e.apply_symm_apply x
  map_mul' f g := AddEquiv.ext fun x => by
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [AddEquiv.symm_apply_apply]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem transport_injective (e : V ≃+ (Fin n → K)) :
    Function.Injective (transport e) := by
  intro f g h
  apply LinearEquiv.ext
  intro x
  apply e.injective
  have hx := congrArg (fun u : BinaryAutomorphism K n => u.toAdd (e x)) h
  change e (f (e.symm (e x))) = e (g (e.symm (e x))) at hx
  simpa only [e.symm_apply_apply] using hx

/-- In the actual label group, natural SU gives a nonabelian simple
normal subgroup whose centralizer order divides three and whose solvable
quotient has order dividing six. -/
theorem actual_naturalSU_core_endpoints (hK : Fintype.card K = 4) (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V)) (hSU : NaturalUnitaryCore K n Q) :
    ∃ (S : Subgroup Q) (_ : S.Normal), Nonempty (S ≃* naturalSU K n) ∧ IsSimpleGroup S ∧
      (∃ a b : S, a*b ≠ b*a) ∧ S.index ∣ 6 ∧
        Nat.card (Subgroup.centralizer (S : Set Q)) ∣ 3 ∧ Group.IsSolvable (Q ⧸ S) := by
  obtain ⟨e,ρ,hρ,hN,he⟩ := hSU
  let F := transport e
  have hF := transport_injective e
  let Q' := Q.map F
  let FQ : Q ≃* Q' := Subgroup.equivMapOfInjective Q F hF
  have hact (g : naturalSU K n) : F (ρ g).val = naturalSUAction K n g := by
    change (F (ρ g).val).toAdd = (naturalSUAction K n g).toAdd
    apply AddEquiv.ext
    intro x
    change e ((ρ g).val (e.symm x)) = g • x
    rw [he,e.apply_symm_apply]
  have hU : suImage K n ≤ Q' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨(ρ g).val,(ρ g).property,hact g⟩
  have hSQ' : ρ.range.map FQ.toMonoidHom = (suImage K n).subgroupOf Q' := by
    ext f
    change (∃ g ∈ ρ.range, FQ.toMonoidHom g = f) ↔ f.val ∈ suImage K n
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,(hact g).symm⟩
    · rintro ⟨g,hg⟩
      exact ⟨ρ g,⟨g,rfl⟩,Subtype.ext ((hact g).trans hg)⟩
  have : ((suImage K n).subgroupOf Q').Normal := hSQ' ▸ hN.map FQ.toMonoidHom FQ.surjective
  have hQ' : Q' ≤ suNormalizer K n := Subgroup.le_normalizer_of_normal_subgroupOf hU
  let i : Q →* suNormalizer K n := (Subgroup.inclusion hQ').comp FQ.toMonoidHom
  let U := suCoreInNormalizer K n
  let S := ρ.range
  have hcomap : U.comap i = S := by
    ext f
    change F f.val ∈ suImage K n ↔ f ∈ ρ.range
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g,Subtype.ext (hF ((hact g).trans hg))⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g,(hact g).symm⟩
  let φ : (Q ⧸ S) →* (suNormalizer K n ⧸ U) := QuotientGroup.map S U i hcomap.ge
  have hφ : Function.Injective φ := by
    apply (injective_iff_map_eq_one φ).mpr
    intro y hy
    obtain ⟨f,rfl⟩ := QuotientGroup.mk'_surjective S y
    have hu : i f ∈ U := (QuotientGroup.eq_one_iff (i f)).mp hy
    exact (QuotientGroup.eq_one_iff f).mpr (hcomap ▸ hu)
  have hindex : S.index ∣ 6 :=
    (Subgroup.card_dvd_of_injective φ hφ).trans (suCore_index_dvd_six hK hn)
  let _ : Group.IsSolvable (suNormalizer K n ⧸ U) := suNormalizer_quotient_solvable hK hn
  have hsolv : Group.IsSolvable (Q ⧸ S) := Group.isSolvable_of_isSolvable_injective hφ
  let cF : Subgroup.centralizer (S : Set Q) →* suCentralizer K n :=
    { toFun := fun f => ⟨F f.val.val,by
        apply Subgroup.mem_centralizer_iff.mpr
        rintro _ ⟨g,rfl⟩
        have hc := (Subgroup.mem_centralizer_iff.mp f.property) (ρ g) ⟨g,rfl⟩
        rw [← hact]
        simpa only [Subgroup.coe_mul,map_mul] using congrArg (fun y : Q => F y.val) hc⟩
      map_one' := Subtype.ext (map_one F)
      map_mul' f g := Subtype.ext (map_mul F f.val.val g.val.val) }
  have hcF : Function.Injective cF := by
    intro f g hg
    apply Subtype.ext
    apply Subtype.ext
    exact hF (congrArg (fun u : suCentralizer K n => u.val) hg)
  have hCent := (Subgroup.card_dvd_of_injective cF hcF).trans (suCentralizer_card_dvd_three hK hn)
  let E : naturalSU K n ≃* S :=
    { Equiv.ofInjective ρ hρ with map_mul' := fun a b => Subtype.ext (map_mul ρ a b) }
  have hSimp := E.isSimpleGroup_congr.mp (naturalSU_isSimpleGroup hK hn h3)
  obtain ⟨a,b,hab⟩ := naturalSU_noncommutative hK hn h3
  have hNoncomm : E a * E b ≠ E b * E a := fun h => hab (E.injective (by simpa only [map_mul] using h))
  exact ⟨S,hN,⟨E.symm⟩,hSimp,⟨E a,E b,hNoncomm⟩,hindex,hCent,hsolv⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
