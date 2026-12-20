import AdditiveDichotomyRebuild.NativeCyclicWeilFusionLifts
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityTriple
import AdditiveDichotomyRebuild.NativeDihedralPhysicalBlocks

/-! In the actual doubled width, one ambient multiplicity already detects
three of the four placed factors of an independent local pair. This
contradicts the natural rank of its classified projective unitary core. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open Representation NativeFusionVisibility NativeWeilFusionCapacity NativeCFSGUnitaryModularDegrees
open NativeDihedralSocleExtraction NativeWeilSectorSubdirectGraph
open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [Finite K] [CharP K 2]
variable {L P T : Type} [Group L] [Finite L] [Group P] [Group T]
variable {H U : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup U] [Module ℂ U]
variable {r : ℕ}

/-- Fusion detects the left placement of each independent local factor
and the right placement of the first. The projective ambient action is
lifted before applying modular capacity, so its center may have order three. -/
theorem no_two_commuting_SU_factors_of_actual_doubled_sector
    (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    (ρ : Representation ℂ L H) (η : Representation ℂ P H)
    (hcomm : ∀ a l, Commute (η a) (ρ l))
    {Z : Subgroup L} {χ : Z →* ℂˣ} (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η₂ : Representation ℂ T (H ⊗[ℂ] H))
    (hcomm₂ : ∀ a l, Commute (η₂ a) ((ρ.tprod ρ) l))
    (hblocks : ∀ a b : P, ∃ x : T, η₂ x = TensorProduct.map (η a) (η b))
    (τ : Representation ℂ L U) [τ.IsIrreducible]
    (g : τ.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (C₂ : ClassifiedSector K (sectorProjection η₂ hcomm₂ τ) (r+r))
    (u v : StandardSU K r →* P) (huv : ∀ a b, Commute (u a) (v b))
    (hu : ∃ a, η (u a) ≠ 1) (hv : ∃ b, η (v b) ≠ 1) : False := by
  let A := StandardSU K r
  letI : Group.IsPerfect A := standardSU_perfect hK (by omega)
  letI : Group.IsPerfect (A×A) := perfect_prod
  letI : Group.IsPerfect ((A×A)×A) := perfect_prod
  let F : A×A →* P := u.noncommCoprod v huv
  let c := commutingAction (η.comp F) (fun x l => hcomm (F x) l)
  let c₁ := commutingAction (η.comp u) (fun x l => hcomm (u x) l)
  let c₂ := commutingAction (η.comp v) (fun x l => hcomm (v x) l)
  have hc₁ (a : A) : c (a,1) = c₁ a := by
    apply IntertwiningMap.ext
    change η (u a * v 1) = η (u a)
    rw [map_one,mul_one]
  have hc₂ (a : A) : c (1,a) = c₂ a := by
    apply IntertwiningMap.ext
    change η (u 1 * v a) = η (v a)
    rw [map_one,one_mul]
  let ψ := sectorProjection η₂ hcomm₂ τ
  let b := projectivize (multiplicityAction (twoBlockAction c) τ)
  have hContained (x : (A×A)×(A×A)) : b x ∈ ψ.range := by
    obtain ⟨z,hz⟩ := hblocks (F x.1) (F x.2)
    refine ⟨z,?_⟩
    unfold ψ sectorProjection b projectivize
    apply congrArg (QuotientGroup.mk' _)
    apply Units.ext
    apply LinearMap.ext
    intro p
    apply IntertwiningMap.ext
    change (η₂ z).comp p.toLinearMap =
      (TensorProduct.map (η (F x.1)) (η (F x.2))).comp p.toLinearMap
    rw [hz]
  let β := b.codRestrict ψ.range hContained
  let j : (A×A)×A →* (A×A)×(A×A) :=
    (MonoidHom.fst (A×A) A).prod ((MonoidHom.inl A A).comp (MonoidHom.snd (A×A) A))
  letI : C₂.core.Normal := C₂.normal
  letI : Group.IsSolvable (ψ.range ⧸ C₂.core) := C₂.solvable
  let γ := (β.comp j).codRestrict C₂.core (mem_normal_of_isPerfect C₂.core (β.comp j))
  let θ := C₂.unitaryEquiv.toMonoidHom.comp γ
  let q : StatedSU (r+r) 2 K →* BinaryProjectiveSU K (r+r) := QuotientGroup.mk' _
  have hq : q.ker ≤ Subgroup.center (StatedSU (r+r) 2 K) := by
    change (QuotientGroup.mk' _).ker ≤ _
    rw [QuotientGroup.ker_mk']
    exact CFSG.Open.StatedAPI.statedScalars_subgroupOf_le_center _
  obtain ⟨lift,hlift⟩ := standardSU_triple_lift_even hK he hr q (QuotientGroup.mk'_surjective _) hq θ
  let σ := (statedSUNatural K (r+r)).comp lift
  have detects (x : (A×A)×A) (hx : b (j x) ≠ 1) : σ x ≠ 1 := by
    intro heq
    have hLift : lift x = 1 := statedSUNatural_injective (by
      change statedSUNatural K (r+r) (lift x) = 1 at heq
      simpa only [map_one] using heq)
    have hθ : θ x = 1 := by
      calc
        θ x = q (lift x) := (DFunLike.congr_fun hlift x).symm
        _ = q 1 := congrArg q hLift
        _ = 1 := q.map_one
    have hγ : γ x = 1 := C₂.unitaryEquiv.injective (by
      change C₂.unitaryEquiv (γ x) = 1 at hθ
      simpa only [map_one] using hθ)
    exact hx (congrArg (fun z : C₂.core => z.val.val) hγ)
  obtain ⟨a,ha⟩ := two_block_visibility hρ hcomplete (η.comp u) (fun x l => hcomm (u x) l) hu g hg
  obtain ⟨d,hd⟩ := two_block_visibility hρ hcomplete (η.comp v) (fun x l => hcomm (v x) l) hv g hg
  have h₁ : twoBlockAction c (j ((a,1),1)) = twoBlockAction c₁ (a,1) := by
    change (c (a,1)).tensor (c (1,1)) = (c₁ a).tensor (c₁ 1)
    rw [hc₁ a, hc₁ 1]
  have h₂ : twoBlockAction c (j ((1,d),1)) = twoBlockAction c₂ (d,1) := by
    change (c (1,d)).tensor (c (1,1)) = (c₂ d).tensor (c₂ 1)
    rw [hc₂ d,hc₂ 1]
  have h₃ : twoBlockAction c (j ((1,1),a)) = twoBlockAction c₁ (1,a) := by
    change (c (1,1)).tensor (c (a,1)) = (c₁ 1).tensor (c₁ a)
    rw [hc₁ 1,hc₁ a]
  have hv₁ : σ ((a,1),1) ≠ 1 := detects _ (projectivize_ne_one _ _ (fun z hz => by
    apply (ha z).1
    change IntertwiningMap.llcomp τ _ _ (twoBlockAction c (j ((a,1),1))) = z • 1 at hz
    rwa [h₁] at hz))
  have hv₂ : σ ((1,d),1) ≠ 1 := detects _ (projectivize_ne_one _ _ (fun z hz => by
    apply (hd z).1
    change IntertwiningMap.llcomp τ _ _ (twoBlockAction c (j ((1,d),1))) = z • 1 at hz
    rwa [h₂] at hz))
  have hv₃ : σ ((1,1),a) ≠ 1 := detects _ (projectivize_ne_one _ _ (fun z hz => by
    apply (ha z).2
    change IntertwiningMap.llcomp τ _ _ (twoBlockAction c (j ((1,1),a))) = z • 1 at hz
    rwa [h₃] at hz))
  have hRank := unitary_triple_finrank_gt hK (by omega : 5 ≤ r) σ ⟨a,hv₁⟩ ⟨d,hv₂⟩ ⟨a,hv₃⟩
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hRank
  omega

variable [Finite P]
variable {V : Fin 3 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The three terminal projections have one common kernel. Every pair
of distinct kernels would supply the two commuting local factors which
cannot occur in the original doubled width. -/
theorem common_cubic_sector_graph_of_actual_blocks
    (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    (ρ : Representation ℂ L H) (η : Representation ℂ P H) (hη : Function.Injective η)
    (hcomm : ∀ a l, Commute (η a) (ρ l))
    (τ : ∀ i, Representation ℂ L (V i)) (hτ : ListsConstituents ρ τ)
    (C : ∀ i, ClassifiedSector K (sectorProjection η hcomm (τ i)) r)
    {Z : Subgroup L} {χ : Z →* ℂˣ} (hρ : HasCharacter Z χ ρ) (hcomplete : ContainsAll Z χ ρ)
    (η₂ : Representation ℂ T (H ⊗[ℂ] H))
    (hcomm₂ : ∀ a l, Commute (η₂ a) ((ρ.tprod ρ) l))
    (hblocks : ∀ a b : P, ∃ x : T, η₂ x = TensorProduct.map (η a) (η b))
    (τ₂ : Representation ℂ L U) [τ₂.IsIrreducible]
    (g : τ₂.IntertwiningMap (ρ.tprod ρ)) (hg : g ≠ 0)
    (C₂ : ClassifiedSector K (sectorProjection η₂ hcomm₂ τ₂) (r+r)) :
    ∃ e : Fin 3 → MulAut (BinaryProjectiveSU K r),
      ∀ i x, e i ((C 0).residualMap x) = (C i).residualMap x := by
  let D := WidthResidual P
  let Q := BinaryProjectiveSU K r
  letI : IsSimpleGroup Q := projectiveSU_simple hK (by omega)
  let f (i : Fin 3) : D →* Q := (C i).residualMap
  have hf (i : Fin 3) : Function.Surjective (f i) := (C i).residualMap_surjective hK (by omega)
  have hNoPair (i j l : Fin 3) (hcovers : ∀ t : Fin 3, t=i ∨ t=j ∨ t=l) :
      ¬ Function.Surjective ((f i).prod (f j)) := by
    intro hij
    have hCentral : (((f i).prod (f j)).prod (f l)).ker ≤ Subgroup.center D := by
      intro x hx
      have h := MonoidHom.mem_ker.mp hx
      have hP : x.val ∈ Subgroup.center P := by
        apply mem_center_of_sectorProjections_eq_one ρ η hη hcomm τ hτ
        intro t
        apply ((C t).residualMap_eq_one_iff x).mp
        rcases hcovers t with rfl | rfl | rfl
        · exact congrArg (fun y => y.1.1) h
        · exact congrArg (fun y => y.1.2) h
        · exact congrArg Prod.snd h
      exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hP y.val))
    obtain ⟨u,v,hu,hv,huv⟩ := exists_commuting_SU_lifts_of_independent_sectors hK he hr
      (f i) (f j) (f l) hij (hf l) hCentral
    have detects (t : Fin 3) (z : StandardSU K r →* D) (hz : (f t).comp z = binaryUnitaryCover hK r) :
        ∃ a, η (z a).val ≠ 1 := by
      obtain ⟨q,hq⟩ := exists_ne (1 : Q)
      obtain ⟨a,ha⟩ := binaryUnitaryCover_surjective hK r q
      refine ⟨a,fun ha₀ => hq ?_⟩
      have hval : z a = 1 := Subtype.ext (hη (ha₀.trans η.map_one.symm))
      have heq := DFunLike.congr_fun hz a
      change f t (z a) = binaryUnitaryCover hK r a at heq
      rwa [hval,map_one,ha,eq_comm] at heq
    exact no_two_commuting_SU_factors_of_actual_doubled_sector hK he hr ρ η hcomm hρ hcomplete
      η₂ hcomm₂ hblocks τ₂ g hg C₂ (D.subtype.comp u) (D.subtype.comp v)
      (fun a b => (huv a b).map D.subtype) (detects i u hu) (detects j v hv)
  apply exists_common_graph_equivalences f hf 0
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hNoPair 0 1 2 (by decide)
    | exact hNoPair 0 2 1 (by decide)
    | exact hNoPair 1 0 2 (by decide)
    | exact hNoPair 1 2 0 (by decide)
    | exact hNoPair 2 0 1 (by decide)
    | exact hNoPair 2 1 0 (by decide)

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
