import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductPlacement

/-! The physical parity rays of complementary blocks coincide on the
total even sector. The value of the common ray is the original block
tensor of `Z` operators. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct

open GateSemantics ProjectiveTower NumberConservingTower OneSitePauliAlgebra
open NativePauliEvenToUnary NativePauliTwoBlockPhysicalPlacement
open NativeFlowPlacementFamily NativeParityTranspositionTrace NativeExtraspecialOperatorBasis
open TensorFrameReflection TensorMonomialReflection
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k n : ℕ}

private theorem place_tensorZ_apply (p : Placement k n) (y x : Bits n) :
    place p (tensorPower pauliZ k) y x =
      if y = x then (-1 : ℂ)^weight (GateSemantics.restrict p x) else 0 := by
  classical
  by_cases he : y = x
  · subst y
    simp [place,tensorZ_apply]
  · by_cases h : AgreeOff p y x
    · have hr : GateSemantics.restrict p y ≠ GateSemantics.restrict p x := by
        intro heq
        apply he
        funext w
        by_cases hw : w ∈ Set.range p
        · obtain ⟨i,rfl⟩ := hw
          exact congrFun heq i
        · exact h w hw
      simp [place,h,tensorZ_apply,hr,he]
    · simp [place,h,he]

/-- Literal tensor placement of the parity observable has the same
matrix entries as `blockZ` on its occupied set. -/
theorem place_tensorZ_eq_blockZ (p : Placement k n) :
    place p (tensorPower pauliZ k) = blockZ (Finset.univ.map p) := by
  classical
  ext y x
  rw [place_tensorZ_apply]
  by_cases h : y = x
  · subst y
    simp only [if_pos rfl,blockZ,Matrix.diagonal_apply_eq]
    change (-1 : ℂ)^weight (GateSemantics.restrict p x) =
      ∏ i ∈ Finset.univ.map p, if x i = 0 then 1 else -1
    rw [Finset.prod_map,weight,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    change (-1 : ℂ) ^ (x (p i)).val = if x (p i) = 0 then 1 else -1
    generalize x (p i) = b
    fin_cases b <;> norm_num
  · simp [blockZ,Matrix.diagonal_apply,h]

private theorem weight_halves (x : Bits (k+k)) :
    weight x = weight (GateSemantics.restrict (leftPlacement k) x) +
      weight (GateSemantics.restrict (rightPlacement k) x) := by
  unfold weight
  calc
    _ = ∑ i : Fin k ⊕ Fin k, (x (blockIndexEquiv k k i)).val :=
      ((blockIndexEquiv k k).sum_comp (fun i => (x i).val)).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

/-- The two original tensor block parities coincide as matrix units on
the total plus sector. -/
theorem sectorBlockZUnit_left_eq_right (k : ℕ) :
    sectorBlockZUnit 0 (Finset.univ.map (leftPlacement k)) =
      sectorBlockZUnit 0 (Finset.univ.map (rightPlacement k)) := by
  classical
  apply Units.ext
  rw [sectorBlockZUnit_val,sectorBlockZUnit_val,← place_tensorZ_eq_blockZ,← place_tensorZ_eq_blockZ]
  ext y x
  change place (leftPlacement k) (tensorPower pauliZ k) y.val x.val =
    place (rightPlacement k) (tensorPower pauliZ k) y.val x.val
  rw [place_tensorZ_apply,place_tensorZ_apply]
  by_cases hy : y.val = x.val
  · simp only [hy,if_pos rfl]
    let xl := GateSemantics.restrict (leftPlacement k) x.val
    let xr := GateSemantics.restrict (rightPlacement k) x.val
    have hx := x.property
    change weight x.val % 2 = 0 at hx
    rw [weight_halves] at hx
    have hmod : weight xl % 2 = weight xr % 2 := by
      change (weight xl + weight xr) % 2 = 0 at hx
      omega
    let b : Bit := ⟨weight xl % 2,Nat.mod_lt _ (by decide)⟩
    have hl := (tensorZ_diag_eq_iff_parity xl b).mpr rfl
    have hr := (tensorZ_diag_eq_iff_parity xr b).mpr hmod.symm
    rw [tensorZ_apply,if_pos rfl] at hl hr
    exact hl.trans hr.symm
  · simp [hy]

variable (G : GateLibrary) (p : Placement k n)
    (hp : ∀ u : widthGroup G k, placementUnitHom p u.val ∈ widthGroup G n)
    (e : Bit)
    (hParity : ∀ u : widthGroup G n, PreservesPhysicalParity (u.val : QubitMatrix n))

/-- Any representative of the original block parity ray gives the
literal block parity ray on the ambient sector. -/
theorem placedSectorRay_of_tensorZ [Nonempty (parityLabels n e)] (u : widthGroup G k) (c : ℂˣ)
    (hu : (u.val : QubitMatrix k) = (c : ℂ) • tensorPower pauliZ k) :
    (placedSectorRay G p hp e hParity (widthRay G k u)).val =
      project (sectorBlockZUnit e (Finset.univ.map p)) := by
  rw [placedSectorRay_widthRay]
  change project (parityWidthRepresentation G n e hParity (placedWidth G p hp u)) = _
  apply (project_eq_iff _ _).mpr
  refine ⟨c,Units.ext ?_⟩
  change tensorZParityRestriction e (place p (u.val : QubitMatrix k)) =
    ((c : ℂ) • 1) * (sectorBlockZUnit e (Finset.univ.map p) : Mat (parityLabels n e))
  rw [hu,NativeDeterminantNormalization.place_smul,place_tensorZ_eq_blockZ,smul_mul_assoc,
    one_mul,sectorBlockZUnit_val] <;> rfl

end
end AdditiveDichotomyRebuild.NativeParityIndependentBlockProduct
