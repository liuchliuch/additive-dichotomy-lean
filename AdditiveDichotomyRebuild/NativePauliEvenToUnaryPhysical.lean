import AdditiveDichotomyRebuild.NativePauliEvenToUnary
import AdditiveDichotomyRebuild.NativeParitySectorWireAction
import AdditiveDichotomyRebuild.GlobalCommonDiagonal

/-! The spectator hypothesis is derived from uniformly bounded support
of the original physical generators on either tensor-Z parity sector. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def sectorZSign {n : ℕ} {e : Bit} (i : Fin n) (x : parityLabels n e) : ℂ :=
  if x.val i = 0 then 1 else -1

private theorem sectorZDiagonal_sq {n : ℕ} {e : Bit} (i : Fin n) :
    Matrix.diagonal (sectorZSign (e := e) i) * Matrix.diagonal (sectorZSign i) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  by_cases h : x.val i = 0 <;> simp [sectorZSign,h]

/-- The literal unary `Z_i` restricted to the original parity sector. -/
def sectorZUnit {n : ℕ} (e : Bit) (i : Fin n) : MatUnit (parityLabels n e) where
  val := Matrix.diagonal (sectorZSign i)
  inv := Matrix.diagonal (sectorZSign i)
  val_inv := sectorZDiagonal_sq i
  inv_val := sectorZDiagonal_sq i

@[simp] theorem sectorZUnit_val {n : ℕ} (e : Bit) (i : Fin n) :
    (sectorZUnit e i : Mat (parityLabels n e)) = tensorZParityRestriction e (zPauli i) := by
  classical
  ext x y
  change Matrix.diagonal (sectorZSign i) x y = zPauli i x.val y.val
  by_cases h : x = y
  · subst y
    simp [sectorZSign,zPauli]
  · have hv : x.val ≠ y.val := fun h' => h (Subtype.ext h')
    simp [h,hv,zPauli]

@[simp] theorem sectorZUnit_sq {n : ℕ} (e : Bit) (i : Fin n) : sectorZUnit e i ^ 2 = 1 := by
  rw [pow_two]
  exact Units.ext (sectorZDiagonal_sq i)

/-- Multiplication of the restricted unary units agrees with the literal
restriction of the physical even operator. -/
theorem sectorZUnit_mul_val {n : ℕ} (e : Bit) (i j : Fin n) :
    ((sectorZUnit e i * sectorZUnit e j : MatUnit (parityLabels n e)) : Mat (parityLabels n e)) =
      tensorZParityRestriction e (zPauli i * zPauli j) := by
  classical
  ext x y
  change (Matrix.diagonal (sectorZSign i) * Matrix.diagonal (sectorZSign j) :
    Mat (parityLabels n e)) x y = (zPauli i * zPauli j : QubitMatrix n) x.val y.val
  rw [Matrix.mul_diagonal, GlobalCommonDiagonal.mul_zPauli_apply]
  have h := congrArg (fun A : Mat (parityLabels n e) => A x y) (sectorZUnit_val e i)
  exact congrArg (fun t : ℂ => t * sectorZSign j y) h

/-- A unitary sector generator whose nonzero entries agree away from its
finite physical support. -/
structure SupportedSectorGenerator (n : ℕ) (e : Bit) where
  unit : MatUnit (parityLabels n e)
  support : Finset (Fin n)
  spectator : ∀ j ∉ support, ∀ x y : parityLabels n e,
    x.val j ≠ y.val j → (unit : Mat (parityLabels n e)) x y = 0

/-- A native placement has its original ordered ports as physical support.
The supplied unit is its sector restriction with an already-proved inverse. -/
def SupportedSectorGenerator.ofPlacement {G : GateLibrary} {n : ℕ} {e : Bit}
    (a : GateApplication G n) (u : MatUnit (parityLabels n e))
    (hu : (u : Mat (parityLabels n e)) = tensorZParityRestriction e a.matrix) :
    SupportedSectorGenerator n e where
  unit := u
  support := Finset.univ.map a.placement
  spectator j hj x y hxy := by
    have hj' : j ∉ Set.range a.placement := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [hu]
    change place a.placement (G.matrix a.gate) x.val y.val = 0
    exact place_apply_of_disagree _ _ (fun ha => hxy (ha j hj'))

@[simp] theorem SupportedSectorGenerator.ofPlacement_card {G : GateLibrary} {n : ℕ} {e : Bit}
    (a : GateApplication G n) (u : MatUnit (parityLabels n e))
    (hu : (u : Mat (parityLabels n e)) = tensorZParityRestriction e a.matrix) :
    (SupportedSectorGenerator.ofPlacement a u hu).support.card = G.arity a.gate := by
  simp [SupportedSectorGenerator.ofPlacement]

private theorem SupportedSectorGenerator.commutes_sectorZ {n : ℕ} {e : Bit}
    (a : SupportedSectorGenerator n e) {j : Fin n} (hj : j ∉ a.support) :
    Commute (sectorZUnit e j) a.unit := by
  apply Units.ext
  ext x y
  change (Matrix.diagonal (sectorZSign j) * (a.unit : Mat _) : Mat _) x y =
    ((a.unit : Mat _) * Matrix.diagonal (sectorZSign j) : Mat _) x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : x.val j = y.val j
  · simp only [sectorZSign,h,mul_comm]
  · rw [a.spectator j hj x y h,mul_zero,zero_mul]

open NativeExtraspecialPauliFrameBilinear

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p * p = 1)] {d : ℕ} {e : Bit}

/-- Either actual parity sector inherits every physical unary Z ray from
its even products. The same theorem covers both values of `e`. -/
theorem physical_unary_mem_of_even_products {Γ : Type*}
    (s : System P (parityLabels (d+1) e))
    (L : Subgroup (ProjectiveMatrixGroup (parityLabels (d+1) e)))
    (hA : representedPauli s ≤ L) (hC : ((representedPauli s).subgroupOf L).Characteristic)
    (hirr : LabelIrreducible s L hA hC)
    (generators : Γ → SupportedSectorGenerator (d+1) e)
    (hL : Subgroup.closure (Set.range (fun a => project (generators a).unit)) = L)
    (hwidth : ∀ a, (generators a).support.card + 1 < d+1)
    (heven : ∀ i j : Fin (d+1), i ≠ j →
      project (sectorZUnit e i * sectorZUnit e j) ∈ representedPauli s)
    (i : Fin (d+1)) : project (sectorZUnit e i) ∈ representedPauli s := by
  apply unary_mem_of_even_products s L hA hC hL hirr (fun i => project (sectorZUnit e i))
  · intro j
    rw [← map_pow,sectorZUnit_sq,map_one]
  · intro j k hjk
    rw [← map_mul]
    exact heven j k hjk
  · intro j u hu
    obtain ⟨a,rfl⟩ := hu
    have hc : (insert j (generators a).support).card < (Finset.univ : Finset (Fin (d+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact (Finset.card_insert_le _ _).trans_lt (hwidth a)
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hkj : k ≠ j ∧ k ∉ (generators a).support := by simpa only [Finset.mem_insert,not_or] using hk
    exact ⟨k,hkj.1.symm,(SupportedSectorGenerator.commutes_sectorZ (generators a) hkj.2).map project⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
