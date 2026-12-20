import AdditiveDichotomyRebuild.NativeTetrahedralOddGaugeTensorCoordinates
import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeGraph

/-! A local charge acts visibly in the ambient identity charge. The
other two local vectors have reciprocal and identity charges. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Matrix Module
open NativeParityTranspositionTrace NativePhysicalV4Sector NativeBellCharacterBridge
open NativeDihedralSocleExtraction NativeCyclicWeilFusion NativeWeilFusionCapacity
open NativePauliTwoBlockPhysicalPlacement NativeFlowPlacementFamily
open NativeCFSGUnitaryModularDegrees CFSG.LieType.Universal.Unitary
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private def pureThree {k : ℕ}
    (x y z : parityLabels k 0 → ℂ) : TripleOddLabels k → ℂ :=
  fun t => x t.1.1 * y t.1.2 * z t.2

private theorem mulVec_pureThree {k : ℕ} (A B C : OddLogicalMatrix k)
    (x y z : parityLabels k 0 → ℂ) :
    (A ⊗ₖ B ⊗ₖ C).mulVec (pureThree x y z) =
      pureThree (A.mulVec x) (B.mulVec y) (C.mulVec z) := by
  funext t
  let f (a : parityLabels k 0) := A t.1.1 a * x a
  let g (b : parityLabels k 0) := B t.1.2 b * y b
  let h (c : parityLabels k 0) := C t.2 c * z c
  calc
    _ = ∑ a, ∑ b, ∑ c, (f a * g b) * h c := by
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,pureThree]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        Finset.sum_congr rfl (fun c _ => ?_)))
      dsimp only [f,g,h]
      ring
    _ = (∑ a, f a) * (∑ b, g b) * ∑ c, h c := by
      rw [Fintype.sum_mul_sum f g,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := rfl

private theorem pureThree_injective {k : ℕ} {y z : parityLabels k 0 → ℂ}
    (hy : y≠0) (hz : z≠0) : Function.Injective (fun x => pureThree x y z) := by
  obtain ⟨b,hb⟩ : ∃ b, y b≠0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨c,hc⟩ : ∃ c, z c≠0 := by
    by_contra! h
    exact hz (funext h)
  intro x x' he
  funext a
  exact mul_right_cancel₀ hb (mul_right_cancel₀ hc (congrFun he ((a,b),c)))

private theorem nonzero_logicalChargeVector {k : ℕ} (hk : 9 ≤ k) (hn : Odd k)
    {ζ : ℂ} (hζ : ζ^3=1) :
    ∃ v : parityLabels k 0→ℂ, v≠0 ∧ (oddLogicalCubic hn).mulVec v=ζ • v := by
  have hpow : 256 ≤ (2:ℕ)^(k-1) := by
    change 2^8 ≤ 2^(k-1)
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  have hp : 0 < finrank ℂ ((oddLogicalCubicOperator hn).eigenspace ζ) := by
    by_cases h : ζ=1
    · subst ζ
      rw [oddLogicalCubic_eigenspace_one hn]
      omega
    · rw [oddLogicalCubic_eigenspace_nontrivial hn ζ hζ h]
      omega
  letI : Nontrivial ((oddLogicalCubicOperator hn).eigenspace ζ) :=
    Module.finrank_pos_iff.mp hp
  obtain ⟨v,hv⟩ := exists_ne (0 : (oddLogicalCubicOperator hn).eigenspace ζ)
  exact ⟨v.val,fun h => hv (Subtype.ext h),Module.End.mem_eigenspace_iff.mp v.property⟩

private theorem scalar_first_of_scalar_ambient (G : GateLibrary) {k : ℕ}
    (hk : 9 ≤ k) (hn : Odd k) (ht : Odd ((k+k)+k))
    (hG : ∀ g, Fixed (G.matrix g)) (u : widthGroup G k) (c : ℂ)
    (hScalar : MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G ht hG 1)
      (oddBlock_widthPlacement G (firstTriplePlacement k) u) = c • 1)
    (ζ : ℂ) (hζ : ζ^3=1) :
    MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ) u = c • 1 := by
  let J := tetrahedralLogicalFusion hn ht
  let L := oddLogicalCubic hn
  let T := oddLogicalCubic ht
  let A := (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) k u).val
  let w := oddBlock_widthPlacement G (firstTriplePlacement k) u
  let B := (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) ((k+k)+k) w).val
  have hζ' : (ζ⁻¹)^3=1 := by rw [inv_pow,hζ,inv_one]
  obtain ⟨y,hy,hyL⟩ := nonzero_logicalChargeVector hk hn hζ'
  obtain ⟨z,hz,hzL⟩ := nonzero_logicalChargeVector hk hn (ζ := 1) (by norm_num)
  have hζ0 : ζ≠0 := by intro h; simp [h] at hζ
  apply (oddLogicalCharge_scalar_iff G hn hG ζ u c).mpr
  intro x hx
  have hPure : pureThree (ζ • x) (ζ⁻¹ • y) ((1:ℂ) • z) = pureThree x y z := by
    funext a
    simp only [pureThree,Pi.smul_apply,smul_eq_mul,one_mul]
    calc
      _ = (ζ*ζ⁻¹) * (x a.1.1 * y a.1.2 * z a.2) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hζ0,one_mul]
  have hEigen : T.mulVec (J.mulVec (pureThree x y z)) = (1:ℂ) • J.mulVec (pureThree x y z) := by
    rw [Matrix.mulVec_mulVec,tetrahedralLogicalFusion_cubic hn ht,←Matrix.mulVec_mulVec,
      mulVec_pureThree,hx,hyL,hzL,hPure,one_smul]
  have hAct := (oddLogicalCharge_scalar_iff G ht hG 1 w c).mp hScalar
    (J.mulVec (pureThree x y z)) hEigen
  change B.mulVec (J.mulVec (pureThree x y z)) = c • J.mulVec (pureThree x y z) at hAct
  rw [Matrix.mulVec_mulVec,tetrahedralLogicalFusion_placeFirst_intertwines G hn ht hG u,
    ←Matrix.mulVec_mulVec,mulVec_pureThree,Matrix.one_mulVec,Matrix.one_mulVec,
    ←Matrix.mulVec_smul] at hAct
  apply pureThree_injective hy hz
  have he := tetrahedralLogicalFusion_injective hn ht hAct
  convert he using 1
  funext a
  simp [pureThree,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem exists_nonscalar_charge_of_nontrivial_perfect (G : GateLibrary)
    {k : ℕ} (hn : Odd k) (hG : ∀ g, Fixed (G.matrix g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    {A : Type} [Group A] [Group.IsPerfect A] (u : A →* widthGroup G k)
    (hu : ∃ a, u a≠1) :
    ∃ (a : A) (i : Fin 3), NativeWeilFusionCapacity.projectivize
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG (w^i.val))) (u a) ≠ 1 := by
  by_contra! h
  have hc (a : A) : u a ∈ Subgroup.center (widthGroup G k) :=
    oddCharge_projective_kernel_central G hn hG w hw (u a) (h a)
  obtain ⟨a,ha⟩ := hu
  exact ha (perfect_eq_one_of_commute u (fun x y => Subgroup.mem_center_iff.mp (hc y) (u x)) a)

/-- The exact first-block test extends to any original ordered
placement by the physical permutation subgroup. -/
theorem oddCharge_actual_placed_visibility (G : GateLibrary) {k n : ℕ} (hk : 9 ≤ k)
    (hn : Odd k) (ht : Odd n) (hWidth : n=(k+k)+k)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    {A : Type} [Group A] [Group.IsPerfect A] (u : A →* widthGroup G k)
    (hu : ∃ a, u a≠1) (p : Placement k n) :
    ∃ a, NativeWeilFusionCapacity.projectivize
      (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G ht hG 1))
      (oddBlock_widthPlacement G p (u a)) ≠ 1 := by
  subst n
  obtain ⟨a,i,ha⟩ := exists_nonscalar_charge_of_nontrivial_perfect G hn hG w hw u hu
  have hi : (w^i.val)^3=1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  let q := NativeWeilFusionCapacity.projectivize
    (MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G ht hG 1))
  have hfirst : q (oddBlock_widthPlacement G (firstTriplePlacement k) (u a)) ≠ 1 := by
    intro h
    obtain ⟨c,hc⟩ := (projectivize_eq_one_iff_unit_scalar _ _).mp h
    have he := scalar_first_of_scalar_ambient G hk hn ht hG (u a) c hc (w^i.val) hi
    exact ha ((projectivize_eq_one_iff_unit_scalar _ _).mpr ⟨c,he⟩)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (firstTriplePlacement k) p
    (firstTriplePlacement k).injective p.injective
  let v : widthGroup G ((k+k)+k) := ⟨physicalPermutationHom _ σ,physicalPermutation_mem_widthGroup G σ⟩
  have hp : relabelPlacement σ (firstTriplePlacement k) = p := Function.Embedding.ext hσ
  have he : oddBlock_widthPlacement G p (u a) =
      v * oddBlock_widthPlacement G (firstTriplePlacement k) (u a) * v⁻¹ := by
    apply Subtype.ext
    exact hp ▸ placementUnitHom_relabel σ (firstTriplePlacement k) (u a).val
  refine ⟨a,?_⟩
  change q (oddBlock_widthPlacement G p (u a)) ≠ 1
  rw [he,map_mul,map_mul,map_inv]
  exact fun h => hfirst (conj_eq_one_iff.mp h)

/-- The input of the actual odd-charge graph theorem is supplied by
the physical spinor tensor embedding. -/
theorem oddChargePlacedVisibility_actual {F : Type} [Field F] [Finite F] [CharP F 2] (G : GateLibrary)
    {k : ℕ} (hk : 9 ≤ k) (hn : Odd k) (ht : Odd (3*k))
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3) :
    OddChargePlacedVisibility F G ht hG 1 := by
  intro u _ hu j _
  exact oddCharge_actual_placed_visibility G hk hn ht (by omega) hG w hw u hu
    (tetrahedralBlockPlacement k j)

/-- The three genuine terminal projections form the same simple graph
at the original block width, with fusion checked in the tripled width. -/
theorem common_oddCharge_residual_graph {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 9 ≤ k)
    (hn : Odd k) (he : Even (k-1)) (ht : Odd (3*k))
    (hCoprime : Nat.gcd (3*k-1) 3 = 1) (hG : ∀ g, Fixed (G.matrix g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Finite (widthGroup G k)] [Finite (widthGroup G (3*k))]
    (C : ∀ i : Fin 3, ClassifiedSector F (chargeMap G hn hG (w^i.val)) (k-1))
    (C₃ : ClassifiedSector F (chargeMap G ht hG 1) (3*k-1)) :
    ∃ e : Fin 3 → MulAut (BinaryProjectiveSU F (k-1)),
      ∀ i x, e i ((C 0).residualMap x) = (C i).residualMap x :=
  common_oddCharge_residual_graph_of_placed_visibility hF G hk hn he ht hCoprime hG w hw C C₃
    (oddChargePlacedVisibility_actual G hk hn ht hG w hw)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
