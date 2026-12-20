import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeClassification
import AdditiveDichotomyRebuild.NativeTetrahedralOddPhysicalBlocks
import AdditiveDichotomyRebuild.NativeCyclicWeilFusionLifts
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityFour

/-! Literal placement of independent projective sector factors in the
first two of the three physical blocks. The ambient classified core
cannot realize the four factors once they act visibly on its charge. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation
open NativeWeilFusionCapacity NativeWeilSectorSubdirectGraph
open NativeCyclicWeilFusion NativeDihedralSocleExtraction
open NativeCFSGUnitaryModularDegrees CFSG.LieType.Universal.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev chargeMap (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :=
  NativeWeilFusionCapacity.projectivize
    (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ))

variable {F : Type} [Field F] [Finite F] [CharP F 2]

/-- A nontrivial perfect local action stays visible when placed into
the specified ambient cubic charge. Only the first two placements are
needed for the dimension obstruction. -/
def OddChargePlacedVisibility (F : Type) [Field F] [Finite F] [CharP F 2]
    (G : GateLibrary) {k : ℕ} (h₃ : Odd (3*k))
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) : Prop :=
  ∀ (u : StandardSU F (k-1) →* widthGroup G k) [Group.IsPerfect (StandardSU F (k-1))],
    (∃ a, u a ≠ 1) → ∀ j : Fin 3, j ≠ 2 →
      ∃ a, chargeMap G h₃ hG ζ
        (oddBlock_residualPlacement G (tetrahedralBlockPlacement k j) u a).val ≠ 1

private theorem no_two_oddCharge_factors_of_placed_visibility
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 9 ≤ k) (h₃ : Odd (3*k))
    (hCoprime : Nat.gcd (3*k-1) 3 = 1)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ)
    [Finite (widthGroup G (3*k))]
    (C : ClassifiedSector F (chargeMap G h₃ hG ζ) (3*k-1))
    (hVis : OddChargePlacedVisibility F G h₃ hG ζ)
    (u v : StandardSU F (k-1) →* widthGroup G k)
    (huv : ∀ a b, Commute (u a) (v b))
    (hu : ∃ a, u a ≠ 1) (hv : ∃ a, v a ≠ 1) : False := by
  let A := StandardSU F (k-1)
  letI : Group.IsPerfect A := standardSU_perfect hF (by omega)
  letI : Group.IsPerfect (A × A) := perfect_prod
  let b := u.noncommCoprod v huv
  let p (j : Fin 3) := oddBlock_residualPlacement G (tetrahedralBlockPlacement k j) b
  let q := (p 0).noncommCoprod (p 1)
    (oddBlock_disjoint_residualPlacements_commute G _ _
      (tetrahedralBlockPlacement_disjoint k (by decide : (0:Fin 3)≠1)) b b)
  let e := centerlessProjectiveToSU hF (by omega : 1 ≤ 3*k-1) hCoprime
  let ρ := (statedSUNatural F (3*k-1)).comp (e.toMonoidHom.comp (C.residualMap.comp q))
  have detects (x : (A×A)×(A×A))
      (hx : chargeMap G h₃ hG ζ (q x).val ≠ 1) : ρ x ≠ 1 := by
    intro h
    have hinj : Function.Injective ((statedSUNatural F (3*k-1)).comp e.toMonoidHom) :=
      statedSUNatural_injective.comp e.injective
    have hP : C.residualMap (q x)=1 := hinj (h.trans (map_one _).symm)
    exact hx ((C.residualMap_eq_one_iff _).mp hP)
  have hb₁ (a : A) : b (a,1)=u a := by change u a*v 1=u a; rw [map_one,mul_one]
  have hb₂ (a : A) : b (1,a)=v a := by change u 1*v a=v a; rw [map_one,one_mul]
  have hq₀₁ (a : A) : q ((a,1),(1,1)) =
      oddBlock_residualPlacement G (tetrahedralBlockPlacement k 0) u a := by
    change p 0 (a,1) * p 1 1 = _
    rw [map_one,mul_one]
    exact Subtype.ext (congrArg (oddBlock_widthPlacement G (tetrahedralBlockPlacement k 0)) (hb₁ a))
  have hq₀₂ (a : A) : q ((1,a),(1,1)) =
      oddBlock_residualPlacement G (tetrahedralBlockPlacement k 0) v a := by
    change p 0 (1,a) * p 1 1 = _
    rw [map_one,mul_one]
    exact Subtype.ext (congrArg (oddBlock_widthPlacement G (tetrahedralBlockPlacement k 0)) (hb₂ a))
  have hq₁₁ (a : A) : q ((1,1),(a,1)) =
      oddBlock_residualPlacement G (tetrahedralBlockPlacement k 1) u a := by
    change p 0 1 * p 1 (a,1) = _
    rw [map_one,one_mul]
    exact Subtype.ext (congrArg (oddBlock_widthPlacement G (tetrahedralBlockPlacement k 1)) (hb₁ a))
  have hq₁₂ (a : A) : q ((1,1),(1,a)) =
      oddBlock_residualPlacement G (tetrahedralBlockPlacement k 1) v a := by
    change p 0 1 * p 1 (1,a) = _
    rw [map_one,one_mul]
    exact Subtype.ext (congrArg (oddBlock_widthPlacement G (tetrahedralBlockPlacement k 1)) (hb₂ a))
  unfold OddChargePlacedVisibility at hVis
  obtain ⟨a,h₁⟩ := hVis u hu 0 (by decide)
  obtain ⟨b',h₂⟩ := hVis v hv 0 (by decide)
  obtain ⟨c,h₃'⟩ := hVis u hu 1 (by decide)
  obtain ⟨d,h₄⟩ := hVis v hv 1 (by decide)
  have hdim := unitary_four_finrank_ge hF (by omega : 5 ≤ k-1) ρ
    ⟨a,detects _ (by rwa [hq₀₁])⟩ ⟨b',detects _ (by rwa [hq₀₂])⟩
    ⟨c,detects _ (by rwa [hq₁₁])⟩ ⟨d,detects _ (by rwa [hq₁₂])⟩
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  omega

/-- The actual terminal projections on the three local compressed
charges have a common graph once ambient visibility is established. -/
theorem common_oddCharge_residual_graph_of_placed_visibility
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 9 ≤ k)
    (hn : Odd k) (he : Even (k-1)) (h₃ : Odd (3*k))
    (hCoprime : Nat.gcd (3*k-1) 3 = 1) (hG : ∀ g, Fixed (G.matrix g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Finite (widthGroup G k)] [Finite (widthGroup G (3*k))]
    (C : ∀ i : Fin 3, ClassifiedSector F (chargeMap G hn hG (w^i.val)) (k-1))
    (C₃ : ClassifiedSector F (chargeMap G h₃ hG 1) (3*k-1))
    (hVis : OddChargePlacedVisibility F G h₃ hG 1) :
    ∃ e : Fin 3 → MulAut (BinaryProjectiveSU F (k-1)),
      ∀ i x, e i ((C 0).residualMap x) = (C i).residualMap x := by
  let D := WidthResidual (widthGroup G k)
  let Q := BinaryProjectiveSU F (k-1)
  letI : IsSimpleGroup Q := projectiveSU_simple hF (by omega)
  let f (i : Fin 3) : D →* Q := (C i).residualMap
  have hf (i : Fin 3) : Function.Surjective (f i) := (C i).residualMap_surjective hF (by omega)
  have hPair (i j l : Fin 3) (hAll : ∀ t : Fin 3, t=i ∨ t=j ∨ t=l) :
      ¬ Function.Surjective ((f i).prod (f j)) := by
    intro hij
    have hCentral : (((f i).prod (f j)).prod (f l)).ker ≤ Subgroup.center D := by
      intro x hx
      have h := MonoidHom.mem_ker.mp hx
      have hc : x.val ∈ Subgroup.center (widthGroup G k) := by
        apply oddCharge_projective_kernel_central G hn hG w hw x.val
        intro t
        apply ((C t).residualMap_eq_one_iff x).mp
        rcases hAll t with rfl | rfl | rfl
        · exact congrArg (fun y => y.1.1) h
        · exact congrArg (fun y => y.1.2) h
        · exact congrArg Prod.snd h
      exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hc y.val))
    obtain ⟨u,v,hu,hv,huv⟩ := exists_commuting_SU_lifts_of_independent_sectors hF he
      (by omega) (f i) (f j) (f l) hij (hf l) hCentral
    have nontrivial (t : Fin 3) (z : StandardSU F (k-1) →* D)
        (hz : (f t).comp z = binaryUnitaryCover hF (k-1)) :
        ∃ a, (D.subtype.comp z) a ≠ 1 := by
      obtain ⟨q,hq⟩ := exists_ne (1 : Q)
      obtain ⟨a,ha⟩ := binaryUnitaryCover_surjective hF (k-1) q
      refine ⟨a,fun heq => hq ?_⟩
      have hval : z a=1 := Subtype.ext heq
      have hEq := DFunLike.congr_fun hz a
      change f t (z a) = binaryUnitaryCover hF (k-1) a at hEq
      rwa [hval,map_one,ha,eq_comm] at hEq
    exact no_two_oddCharge_factors_of_placed_visibility hF G hk h₃ hCoprime hG 1 C₃ hVis
      (D.subtype.comp u) (D.subtype.comp v) (fun a b => (huv a b).map D.subtype)
      (nontrivial i u hu) (nontrivial j v hv)
  apply exists_common_graph_equivalences f hf 0
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hPair 0 1 2 (by decide)
    | exact hPair 0 2 1 (by decide)
    | exact hPair 1 0 2 (by decide)
    | exact hPair 1 2 0 (by decide)
    | exact hPair 2 0 1 (by decide)
    | exact hPair 2 1 0 (by decide)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
