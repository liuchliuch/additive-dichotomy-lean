import AdditiveDichotomyRebuild.NativePauliEvenToUnaryWidth

/-! Physical block parities which differ at one wire give every even
pair, so the original width generation argument supplies all unary rays. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis
open scoped BigOperators

noncomputable section

private def blockZSign {n : ℕ} (S : Finset (Fin n)) (x : Bits n) : ℂ :=
  ∏ i ∈ S, if x i = 0 then 1 else -1

/-- Tensor (Z) on the chosen block, tensored with the identity on its
spectator wires, in the original computational basis. -/
def blockZ {n : ℕ} (S : Finset (Fin n)) : QubitMatrix n :=
  Matrix.diagonal (blockZSign S)

private theorem blockZSign_sq {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    blockZSign S x * blockZSign S x = 1 := by
  unfold blockZSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases h : x i = 0 <;> simp [h]

private theorem blockZDiagonal_sq {n : ℕ} (e : Bit) (S : Finset (Fin n)) :
    Matrix.diagonal (fun x : parityLabels n e => blockZSign S x.val) *
      Matrix.diagonal (fun x : parityLabels n e => blockZSign S x.val) = 1 := by
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext (fun x => blockZSign_sq S x.val))

/-- The restriction of the literal block parity to an original sector. -/
def sectorBlockZUnit {n : ℕ} (e : Bit) (S : Finset (Fin n)) :
    MatUnit (parityLabels n e) where
  val := Matrix.diagonal (fun x => blockZSign S x.val)
  inv := Matrix.diagonal (fun x => blockZSign S x.val)
  val_inv := blockZDiagonal_sq e S
  inv_val := blockZDiagonal_sq e S

@[simp] theorem sectorBlockZUnit_val {n : ℕ} (e : Bit) (S : Finset (Fin n)) :
    (sectorBlockZUnit e S : Mat (parityLabels n e)) = tensorZParityRestriction e (blockZ S) := by
  classical
  ext x y
  simp [sectorBlockZUnit,tensorZParityRestriction,blockZ,Matrix.diagonal_apply,Subtype.val_inj]

theorem sectorBlockZUnit_insert {n : ℕ} (e : Bit) (S : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ S) :
    sectorBlockZUnit e (insert i S) = sectorZUnit e i * sectorBlockZUnit e S := by
  apply Units.ext
  change Matrix.diagonal (fun x : parityLabels n e => blockZSign (insert i S) x.val) =
    Matrix.diagonal (fun x : parityLabels n e => if x.val i = 0 then 1 else -1) *
      Matrix.diagonal (fun x : parityLabels n e => blockZSign S x.val)
  rw [Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext (fun x => Finset.prod_insert hi))

/-- From all size-`k` block parities one obtains every pair of physical
(Z)'s in the same subgroup of the literal projective sector. -/
theorem pair_mem_of_block_parities {n k : ℕ} {e : Bit}
    {P : Subgroup (ProjectiveMatrixGroup (parityLabels n e))}
    (hk : 0 < k) (hproper : k < n)
    (hblock : ∀ S : Finset (Fin n), S.card = k → project (sectorBlockZUnit e S) ∈ P)
    {i j : Fin n} (hij : i ≠ j) : project (sectorZUnit e i * sectorZUnit e j) ∈ P := by
  let T := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hjT : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hT : T.card = n-1-1 := by
    change (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n-1-1
    rw [Finset.card_erase_of_mem hjT,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨S,hST,hS⟩ := Finset.exists_subset_card_eq (s := T) (n := k-1) (by omega)
  have hi : i ∉ S := fun h => (Finset.notMem_erase i _) (Finset.mem_of_mem_erase (hST h))
  have hj : j ∉ S := fun h => (Finset.notMem_erase j _) (hST h)
  have hI := hblock (insert i S) (by rw [Finset.card_insert_of_notMem hi,hS]; omega)
  have hJ := hblock (insert j S) (by rw [Finset.card_insert_of_notMem hj,hS]; omega)
  rw [sectorBlockZUnit_insert e S hi] at hI
  rw [sectorBlockZUnit_insert e S hj] at hJ
  have hm := P.div_mem hI hJ
  rw [← map_div,div_eq_mul_inv,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at hm
  have hjinv : (sectorZUnit e j)⁻¹ = sectorZUnit e j :=
    (inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using sectorZUnit_sq e j))
  rwa [hjinv] at hm

variable (G : GateLibrary)

/-- The one-axis argument on the original width group from all its
proper, fixed-cardinality block-parity rays. -/
theorem unary_mem_of_block_parities {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
    [Fact (∀ p : P, p*p = 1)] {d k : ℕ} {e : Bit}
    (s : System P (parityLabels (d+1) e))
    (hParity : ∀ g : widthGroup G (d+1), PreservesPhysicalParity (g.val.val : QubitMatrix (d+1)))
    (hA : representedPauli s ≤ parityProjectiveWidthGroup G (d+1) e hParity)
    (hC : ((representedPauli s).subgroupOf (parityProjectiveWidthGroup G (d+1) e hParity)).Characteristic)
    (hirr : LabelIrreducible s (parityProjectiveWidthGroup G (d+1) e hParity) hA hC)
    (hlarge : 3 < d+1) (harity : ∀ a : Fin G.size, G.arity a + 1 < d+1)
    (hk : 0 < k) (hproper : k < d+1)
    (hblock : ∀ S : Finset (Fin (d+1)), S.card = k →
      project (sectorBlockZUnit e S) ∈ representedPauli s)
    (i : Fin (d+1)) : project (sectorZUnit e i) ∈ representedPauli s :=
  unary_mem_parityProjectiveWidthGroup G s hParity hA hC hirr hlarge harity
    (fun _ _ hij => pair_mem_of_block_parities hk hproper hblock hij) i

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
