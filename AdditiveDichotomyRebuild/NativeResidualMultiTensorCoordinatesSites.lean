import AdditiveDichotomyRebuild.NativeResidualTensorUniformityCoordinates

/-! Literal single-site matrices for dependent finite tensor coordinates,
and extraction of an actual binary tensor basis at any chosen site. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesSites
open Representation NativeNormalPRestrictionCoordinates FiniteMomentCommutant
open NativeResidualTensorUniformity
open scoped BigOperators Kronecker
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V]
variable (d : ι → ℕ)

abbrev Config := (i : ι) → Fin (d i)
abbrev Complement (i : ι) := (j : {j : ι // j ≠ i}) → Fin (d j.val)

/-- A full matrix acting only at one site of a dependent tensor product. -/
def siteMatrix (i : ι) (A : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (Config d) (Config d) ℂ :=
  fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

variable {P : ι → Type*} [∀ i, Group (P i)]

/-- Evaluation of an actual product representation at a single coordinate. -/
theorem product_single_entry
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (i : ι) (p : P i) (x y : Config d) :
    (∏ j, (τ j (Pi.mulSingle i p j)).val (x j) (y j)) =
      siteMatrix d i (τ i p).val x y := by
  classical
  by_cases hall : ∀ j, j ≠ i → x j = y j
  · rw [siteMatrix,if_pos hall]
    calc
      (∏ j, (τ j (Pi.mulSingle i p j)).val (x j) (y j)) =
          (τ i (Pi.mulSingle i p i)).val (x i) (y i) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          simp [Pi.mulSingle_eq_of_ne hji, hall j hji]
        · simp
      _ = _ := by simp
  · rw [siteMatrix,if_neg hall]
    push_neg at hall
    obtain ⟨j,hji,hxy⟩ := hall
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [Pi.mulSingle_eq_of_ne hji, Matrix.one_apply, hxy]

/-- A common product-entry equation gives a literal single-site action. -/
theorem coordinates_single
    (ρ : Representation ℂ (∀ i, P i) V)
    (b : Module.Basis (Config d) ℂ V)
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (h : ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) (i : ι) (p : P i) :
    (coordinateMatrices ρ b (Pi.mulSingle i p)).val = siteMatrix d i (τ i p).val := by
  ext x y
  rw [coordinateMatrices_val,h]
  exact product_single_entry d τ i p x y

/-- Splitting off one actual site makes its full matrix literally A⊗I. -/
theorem siteMatrix_split (i : ι) (A : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (siteMatrix d i A).submatrix (Equiv.piSplitAt i (fun j => Fin (d j))).symm
      (Equiv.piSplitAt i (fun j => Fin (d j))).symm =
      A ⊗ₖ (1 : Matrix (Complement d i) (Complement d i) ℂ) := by
  classical
  ext x y
  have hiff :
      (∀ j, j ≠ i → (Equiv.piSplitAt i (fun j => Fin (d j))).symm x j =
        (Equiv.piSplitAt i (fun j => Fin (d j))).symm y j) ↔ x.2 = y.2 := by
    constructor
    · intro h
      funext j
      simpa [Equiv.piSplitAt,j.property] using h j.val j.property
    · intro h j hji
      have hh := congrFun h ⟨j,hji⟩
      simpa [Equiv.piSplitAt,hji] using hh
  simp only [Matrix.submatrix_apply,siteMatrix,Matrix.kronecker_apply]
  rw [show (Equiv.piSplitAt i (fun j => Fin (d j))).symm x i = x.1 by simp [Equiv.piSplitAt],
    show (Equiv.piSplitAt i (fun j => Fin (d j))).symm y i = y.1 by simp [Equiv.piSplitAt]]
  by_cases he : x.2 = y.2
  · rw [if_pos (hiff.mpr he)]
    change A x.1 y.1 = A x.1 y.1 * (if x.2 = y.2 then 1 else 0)
    rw [if_pos he,mul_one]
  · rw [if_neg (fun hh => he (hiff.mp hh))]
    change 0 = A x.1 y.1 * (if x.2 = y.2 then 1 else 0)
    rw [if_neg he,mul_zero]

/-- Reindexing the ordinary ambient basis preserves every matrix entry. -/
theorem toMatrix_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (b : Module.Basis I ℂ V) (e : I ≃ J) (F : Module.End ℂ V) (x y : J) :
    LinearMap.toMatrix (b.reindex e) (b.reindex e) F x y =
      LinearMap.toMatrix b b F (e.symm x) (e.symm y) := by
  simp [LinearMap.toMatrix_apply,Module.Basis.reindex_apply,Module.Basis.repr_reindex_apply]

/-- The common product basis contains a genuine binary tensor basis at
every selected site, with no independent choice of ambient coordinates. -/
theorem coordinates_split
    (ρ : Representation ℂ (∀ i, P i) V)
    (b : Module.Basis (Config d) ℂ V)
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (h : ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) (i : ι) (p : P i) :
    (coordinateMatrices ρ (b.reindex (Equiv.piSplitAt i (fun j => Fin (d j))))
      (Pi.mulSingle i p)).val =
      (τ i p).val ⊗ₖ (1 : Matrix (Complement d i) (Complement d i) ℂ) := by
  rw [← siteMatrix_split d i]
  ext x y
  rw [coordinateMatrices_val,toMatrix_reindex]
  exact congrFun (congrFun (coordinates_single d ρ b τ h i p)
    ((Equiv.piSplitAt i (fun j => Fin (d j))).symm x))
    ((Equiv.piSplitAt i (fun j => Fin (d j))).symm y)

/-- Faithfulness of the original single-factor action is inherited by the
internally selected local simple representation. -/
theorem local_matrices_injective
    (ρ : Representation ℂ (∀ i, P i) V)
    (b : Module.Basis (Config d) ℂ V)
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (h : ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) (i : ι)
    (hf : Function.Injective (fun p : P i => ρ (Pi.mulSingle i p))) :
    Function.Injective (τ i) := by
  intro p q he
  apply hf
  apply (LinearMap.toMatrix b b).injective
  change (coordinateMatrices ρ b (Pi.mulSingle i p)).val =
    (coordinateMatrices ρ b (Pi.mulSingle i q)).val
  rw [coordinates_single d ρ b τ h,coordinates_single d ρ b τ h,he]

/-- The actual complement coordinates, reindexed by their finite cardinality. -/
def splitFinEquiv (i : ι) : Config d ≃
    Fin (d i) × Fin (Fintype.card (Complement d i)) :=
  (Equiv.piSplitAt i (fun j => Fin (d j))).trans
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Complement d i)))

/-- The binary basis extracted from a common tensor basis has finite
ordinary indices on both sides. -/
theorem coordinates_split_fin
    (ρ : Representation ℂ (∀ i, P i) V)
    (b : Module.Basis (Config d) ℂ V)
    (τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (h : ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
      ∏ i, (τ i (g i)).val (x i) (y i)) (i : ι) (p : P i) :
    (coordinateMatrices ρ (b.reindex (splitFinEquiv d i)) (Pi.mulSingle i p)).val =
      (τ i p).val ⊗ₖ
        (1 : Matrix (Fin (Fintype.card (Complement d i)))
          (Fin (Fintype.card (Complement d i))) ℂ) := by
  classical
  ext x y
  rw [coordinateMatrices_val,toMatrix_reindex]
  have he := congrFun (congrFun (coordinates_split d ρ b τ h i p)
    (x.1,(Fintype.equivFin (Complement d i)).symm x.2))
    (y.1,(Fintype.equivFin (Complement d i)).symm y.2)
  rw [coordinateMatrices_val,toMatrix_reindex] at he
  change LinearMap.toMatrix b b (ρ (Pi.mulSingle i p))
    ((Equiv.piSplitAt i (fun j => Fin (d j))).symm
      (x.1,(Fintype.equivFin (Complement d i)).symm x.2))
    ((Equiv.piSplitAt i (fun j => Fin (d j))).symm
      (y.1,(Fintype.equivFin (Complement d i)).symm y.2)) = _
  rw [he]
  change (τ i p).val x.1 y.1 *
      (if (Fintype.equivFin (Complement d i)).symm x.2 =
        (Fintype.equivFin (Complement d i)).symm y.2 then 1 else 0) =
    (τ i p).val x.1 y.1 * (if x.2 = y.2 then 1 else 0)
  simp only [Equiv.symm_apply_eq,Equiv.apply_symm_apply]

section ActualSubgroups
variable {M : Type*} [Group M] (Q : ι → Subgroup M)
  (a : (∀ i, Q i) →* M)
  (ha : ∀ i (p : Q i), a (Pi.mulSingle i p) = p.val)
  (ρ : Representation ℂ M V)
  (b : Module.Basis (Config d) ℂ V)
  (τ : ∀ i, Q i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
  (h : ∀ g x y, LinearMap.toMatrix b b ((ρ.comp a) g) x y =
    ∏ i, (τ i (g i)).val (x i) (y i))

include ha h
/-- Every original subgroup action has literal single-site matrices in
the very same ambient basis. -/
theorem actual_coordinates_single (i : ι) (p : Q i) :
    (coordinateMatrices ρ b p.val).val = siteMatrix d i (τ i p).val := by
  rw [← ha i p]
  exact coordinates_single d (ρ.comp a) b τ h i p

/-- The binary coordinates needed for ambient degree comparison are
extracted from the common basis, rather than supplied independently. -/
def commonFactorCoordinateData (hd : ∀ i, 0 < d i) (hd2 : ∀ i, 2 ≤ d i)
    (hτ : ∀ i, IsIrreducible (matrixRepresentation (τ i))) (i : ι) :
    FactorCoordinateData ρ (Q i) := by
  classical
  let (j : ι) : Nonempty (Fin (d j)) := Fin.pos_iff_nonempty.mp (hd j)
  exact
    { dimension := d i
      multiplicity := Fintype.card (Complement d i)
      dimension_ge_two := hd2 i
      multiplicity_pos := Fintype.card_pos
      basis := b.reindex (splitFinEquiv d i)
      matrices := τ i
      irreducible := hτ i
      restriction := by
        intro p
        rw [← ha i p]
        exact coordinates_split_fin d (ρ.comp a) b τ h i p }
end ActualSubgroups

end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesSites
