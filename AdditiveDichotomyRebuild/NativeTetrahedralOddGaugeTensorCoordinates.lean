import AdditiveDichotomyRebuild.NativeTetrahedralOddGaugeFusion
import AdditiveDichotomyRebuild.NativeTetrahedralOddPhysicalBlocks
import AdditiveDichotomyRebuild.NativeTetrahedralGaugeRectangular
import AdditiveDichotomyRebuild.NativeTetrahedralCubicRank

/-! Tensor coordinates of the three original odd blocks. The
spinor insertion intertwines with the actual collective cubic action,
on the full physical blocks and before charge compression. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics NumberConservingTower Matrix TensorMonomialReflection
open ProjectiveTower NativeBellCharacterBridge NativeFlowPlacementFamily
open NativeParityTranspositionTrace NativePhysicalV4Sector
open TensorFrameReflection NativeFreshAncillaComposition BlockAlignment
open OneSitePauliAlgebra (pauliY pauliZ)
open scoped Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

abbrev TripleOddLabels (k : ℕ) := (parityLabels k 0 × parityLabels k 0) × parityLabels k 0
abbrev TripleGaugeLabels := (Bit × Bit) × Bit
abbrev TripleOddLogicalMatrix (k : ℕ) := Matrix (TripleOddLabels k) (TripleOddLabels k) ℂ

local instance tripleFullLabelsFintype (k : ℕ) : Fintype (TripleGaugeLabels × TripleOddLabels k) := by
  unfold TripleGaugeLabels TripleOddLabels
  infer_instance

local instance tripleFullLabelsDecidableEq (k : ℕ) : DecidableEq (TripleGaugeLabels × TripleOddLabels k) := by
  unfold TripleGaugeLabels TripleOddLabels
  infer_instance

private def tripleGaugeZip {k : ℕ} :
    ((Bit × parityLabels k 0) × (Bit × parityLabels k 0)) × (Bit × parityLabels k 0) ≃
      TripleGaugeLabels × TripleOddLabels k where
  toFun a := (((a.1.1.1,a.1.2.1),a.2.1),((a.1.1.2,a.1.2.2),a.2.2))
  invFun a := (((a.1.1.1,a.2.1.1),(a.1.1.2,a.2.1.2)),(a.1.2,a.2.2))
  left_inv := by rintro ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩; rfl

/-- Actual ordered splitting on the original three contiguous blocks,
followed by the same odd gauge basis in each block. -/
def tetrahedralTripleGaugeEquiv {k : ℕ} (hk : Odd k) :
    Bits ((k+k)+k) ≃ TripleGaugeLabels × TripleOddLabels k :=
  ((bitsBlockEquiv (k+k) k).trans
    (Equiv.prodCongr (bitsBlockEquiv k k) (Equiv.refl _))).trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (oddGaugeEquiv hk) (oddGaugeEquiv hk)) (oddGaugeEquiv hk)).trans
      tripleGaugeZip)

def tetrahedralTripleGauge {k : ℕ} (hk : Odd k) :
    QubitMatrix ((k+k)+k) ≃ₐ[ℂ]
      Matrix (TripleGaugeLabels × TripleOddLabels k) (TripleGaugeLabels × TripleOddLabels k) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (tetrahedralTripleGaugeEquiv hk)

theorem tetrahedralTripleGauge_collective {k : ℕ} (hk : Odd k)
    (U A : UnaryMatrix) (B : OddLogicalMatrix k)
    (h : oddGaugeMatrix hk (tensorPower U k) = A ⊗ₖ B) :
    tetrahedralTripleGauge hk (tensorPower U ((k+k)+k)) =
      (A ⊗ₖ A ⊗ₖ A) ⊗ₖ (B ⊗ₖ B ⊗ₖ B) := by
  ext y x
  obtain ⟨v,rfl⟩ := (tetrahedralTripleGaugeEquiv hk).surjective y
  obtain ⟨w,rfl⟩ := (tetrahedralTripleGaugeEquiv hk).surjective x
  simp only [tetrahedralTripleGauge,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
    Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [tensorPower_add_apply U (k+k) k,tensorPower_add_apply U k k]
  have entry (a b : Bits k) : tensorPower U k a b =
      A (oddGaugeEquiv hk a).1 (oddGaugeEquiv hk b).1 *
        B (oddGaugeEquiv hk a).2 (oddGaugeEquiv hk b).2 := by
    have he := congrArg (fun M : OddGaugeMatrix k => M (oddGaugeEquiv hk a) (oddGaugeEquiv hk b)) h
    simpa only [oddGaugeMatrix,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
      Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.kroneckerMap_apply] using he
  rw [entry,entry,entry]
  simp only [tetrahedralTripleGaugeEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.refl_apply,tripleGaugeZip,bitsBlockEquiv,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    Prod.map,splitBits]
  ring

/-- Charge-independent rectangular intertwiner in original ordered
tensor coordinates. -/
def tetrahedralTensorSpinor (k : ℕ) :
    Matrix (TripleGaugeLabels × TripleOddLabels k) (Bit × TripleOddLabels k) ℂ :=
  tetrahedralSpinorInsert ⊗ₖ (1 : TripleOddLogicalMatrix k)

theorem tetrahedralTensorSpinor_cubic {k : ℕ} (hk : Odd k) :
    tetrahedralTripleGauge hk (tensorPower cubicRotation ((k+k)+k)) * tetrahedralTensorSpinor k =
      tetrahedralTensorSpinor k *
        (oddGaugeCubic (3*k) ⊗ₖ (oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk)) := by
  rw [tetrahedralTripleGauge_collective hk cubicRotation _ _ (oddGauge_collectiveCubic hk),
    tetrahedralTensorSpinor,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    one_mul,mul_one,tetrahedralSpinorInsert_cubic hk]

theorem tetrahedralTensorSpinor_X {k : ℕ} (hk : Odd k) :
    tetrahedralTripleGauge hk (globalX ((k+k)+k)) * tetrahedralTensorSpinor k =
      tetrahedralTensorSpinor k * (OneSitePauliAlgebra.pauliX ⊗ₖ (1 : TripleOddLogicalMatrix k)) := by
  rw [show globalX ((k+k)+k) = tensorPower OneSitePauliAlgebra.pauliX ((k+k)+k) from rfl,
    tetrahedralTripleGauge_collective hk OneSitePauliAlgebra.pauliX OneSitePauliAlgebra.pauliX
      (1 : OddLogicalMatrix k) (oddGauge_globalX hk),
    Matrix.one_kronecker_one,Matrix.one_kronecker_one,tetrahedralTensorSpinor,
    ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,tetrahedralSpinorInsert_X]

theorem tetrahedralTensorSpinor_Z {k : ℕ} (hk : Odd k) :
    tetrahedralTripleGauge hk (globalZ ((k+k)+k)) * tetrahedralTensorSpinor k =
      tetrahedralTensorSpinor k * (OneSitePauliAlgebra.pauliZ ⊗ₖ (1 : TripleOddLogicalMatrix k)) := by
  rw [show globalZ ((k+k)+k) = tensorPower OneSitePauliAlgebra.pauliZ ((k+k)+k) from rfl,
    tetrahedralTripleGauge_collective hk OneSitePauliAlgebra.pauliZ OneSitePauliAlgebra.pauliZ
      (1 : OddLogicalMatrix k) (oddGauge_globalZ hk),
    Matrix.one_kronecker_one,Matrix.one_kronecker_one,tetrahedralTensorSpinor,
    ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,tetrahedralSpinorInsert_Z]

theorem tetrahedralTensorSpinor_injective (k : ℕ) :
    Function.Injective (tetrahedralTensorSpinor k).mulVec := by
  intro f g h
  have entries (b : Bit) (j : TripleOddLabels k) (f : (Bit × TripleOddLabels k) → ℂ) :
      (tetrahedralTensorSpinor k).mulVec f (((flipBit b,0),1),j) =
        pauliY (flipBit b) b * f (b,j) := by
    simp only [tetrahedralTensorSpinor,Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [tetrahedralSpinorInsert_entry]
    fin_cases b <;> simp [flipBit,pauliY,singlet,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_eq]
  funext u
  rcases u with ⟨b,j⟩
  have he := congrFun h (((flipBit b,0),1),j)
  rw [entries,entries] at he
  apply mul_left_cancel₀ _ he
  fin_cases b <;> simp [flipBit,pauliY,Complex.I_ne_zero]

private def tripleAmbientToBlocks {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    Bit × parityLabels ((k+k)+k) 0 ≃ TripleGaugeLabels × TripleOddLabels k :=
  (oddGaugeEquiv ht).symm.trans (tetrahedralTripleGaugeEquiv hk)

private theorem gaugeRect_reindex_equiv {A B C : Type*} [Fintype A] [Fintype B]
    (E : A ≃ B) (M : Matrix B C ℂ) (A₀ : Matrix B B ℂ) :
    TensorMonomialReflection.reindex E (Equiv.refl C) (A₀*M) =
      TensorMonomialReflection.reindex E E A₀ *
        TensorMonomialReflection.reindex E (Equiv.refl C) M :=
  reindex_mul E E (Equiv.refl C) A₀ M

private theorem gaugeRect_reindex_refl {A B : Type*} (M : Matrix A B ℂ) :
    TensorMonomialReflection.reindex (Equiv.refl A) (Equiv.refl B) M = M := rfl

private theorem reindex_triple_to_ambient {k : ℕ} (hk : Odd k)
    (ht : Odd ((k+k)+k)) (A : QubitMatrix ((k+k)+k)) :
    TensorMonomialReflection.reindex (tripleAmbientToBlocks hk ht) (tripleAmbientToBlocks hk ht)
      (tetrahedralTripleGauge hk A) = oddGaugeMatrix ht A := by
  ext y x
  simp [TensorMonomialReflection.reindex,tripleAmbientToBlocks,tetrahedralTripleGauge,oddGaugeMatrix,
    Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply]

def tetrahedralRectSpinor {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    Matrix (Bit × parityLabels ((k+k)+k) 0) (Bit × TripleOddLabels k) ℂ :=
  TensorMonomialReflection.reindex (tripleAmbientToBlocks hk ht) (Equiv.refl _) (tetrahedralTensorSpinor k)

theorem tetrahedralRectSpinor_Z {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    (pauliZ ⊗ₖ (1 : OddLogicalMatrix ((k+k)+k))) * tetrahedralRectSpinor hk ht =
      tetrahedralRectSpinor hk ht * (pauliZ ⊗ₖ (1 : TripleOddLogicalMatrix k)) := by
  have h := congrArg (TensorMonomialReflection.reindex
    (tripleAmbientToBlocks hk ht) (Equiv.refl (Bit × TripleOddLabels k)))
    (tetrahedralTensorSpinor_Z hk)
  rw [gaugeRect_reindex_equiv,reindex_triple_to_ambient,oddGauge_globalZ] at h
  rw [reindex_mul (tripleAmbientToBlocks hk ht) (Equiv.refl _) (Equiv.refl _)] at h
  exact h

theorem tetrahedralRectSpinor_cubic {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    (oddGaugeCubic ((k+k)+k) ⊗ₖ oddLogicalCubic ht) * tetrahedralRectSpinor hk ht =
      tetrahedralRectSpinor hk ht *
        (oddGaugeCubic ((k+k)+k) ⊗ₖ (oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk)) := by
  have h := congrArg (TensorMonomialReflection.reindex
    (tripleAmbientToBlocks hk ht) (Equiv.refl (Bit × TripleOddLabels k)))
    (tetrahedralTensorSpinor_cubic hk)
  rw [gaugeRect_reindex_equiv,reindex_triple_to_ambient,oddGauge_collectiveCubic] at h
  rw [reindex_mul (tripleAmbientToBlocks hk ht) (Equiv.refl _) (Equiv.refl _),
    gaugeRect_reindex_refl] at h
  simpa only [tetrahedralRectSpinor,show 3*k=(k+k)+k by omega] using h

/-- A tensor product of three local logical eigenspaces lies in the
ambient logical charge with eigenvalue the product of their charges. -/
def tetrahedralLogicalFusion {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    Matrix (parityLabels ((k+k)+k) 0) (TripleOddLabels k) ℂ :=
  gaugeZeroRect (tetrahedralRectSpinor hk ht)

theorem tetrahedralLogicalFusion_cubic {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    oddLogicalCubic ht * tetrahedralLogicalFusion hk ht =
      tetrahedralLogicalFusion hk ht * (oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk ⊗ₖ oddLogicalCubic hk) :=
  gaugeZeroRect_intertwines _ (tetrahedralRectSpinor_Z hk ht) _
    (oddGaugeCubic_zero_zero_ne _) _ _ (tetrahedralRectSpinor_cubic hk ht)

theorem tetrahedralLogicalFusion_injective {k : ℕ} (hk : Odd k) (ht : Odd ((k+k)+k)) :
    Function.Injective (tetrahedralLogicalFusion hk ht).mulVec := by
  apply gaugeZeroRect_mulVec_injective _ (tetrahedralRectSpinor_Z hk ht)
  intro f g h
  apply tetrahedralTensorSpinor_injective k
  funext i
  let E := tripleAmbientToBlocks hk ht
  have he := congrFun h (E.symm i)
  simpa only [tetrahedralRectSpinor,TensorMonomialReflection.reindex,E,
    Equiv.apply_symm_apply,Equiv.refl_apply,
    Matrix.mulVec,dotProduct] using he

/-- The first literal block in additive width coordinates. -/
def firstTriplePlacement (k : ℕ) : Placement k ((k+k)+k) :=
  (leadingPlacement k k).trans (leadingPlacement (k+k) k)

private theorem leadingPlacement_apply {k m : ℕ} (A : QubitMatrix k)
    (y x : Bits (k+m)) :
    place (leadingPlacement k m) A y x =
      A (splitBits y).1 (splitBits x).1 * (1 : QubitMatrix m) (splitBits y).2 (splitBits x).2 := by
  classical
  have h : AgreeOff (leadingPlacement k m) y x ↔ (splitBits y).2=(splitBits x).2 := by
    constructor
    · intro h
      funext j
      apply h (rightIndex j)
      rintro ⟨i,hi⟩
      have he := congrArg Fin.val hi
      change i.val=k+j.val at he
      have hii := i.isLt
      omega
    · intro h i hi
      obtain ⟨j,rfl⟩ := (blockIndexEquiv k m).surjective i
      rcases j with j | j
      · exact (hi ⟨j,rfl⟩).elim
      · exact congrFun h j
  change (if AgreeOff (leadingPlacement k m) y x then A (splitBits y).1 (splitBits x).1 else 0) = _
  rw [h,Matrix.one_apply]
  split_ifs <;> simp

theorem tetrahedralTripleGauge_placeFirst {k : ℕ} (hk : Odd k) (A : OddLogicalMatrix k) :
    tetrahedralTripleGauge hk (place (firstTriplePlacement k) (oddLogicalLift hk A)) =
      (1 : Matrix TripleGaugeLabels TripleGaugeLabels ℂ) ⊗ₖ
        (A ⊗ₖ (1 : OddLogicalMatrix k) ⊗ₖ (1 : OddLogicalMatrix k)) := by
  classical
  ext y x
  obtain ⟨v,rfl⟩ := (tetrahedralTripleGaugeEquiv hk).surjective y
  obtain ⟨w,rfl⟩ := (tetrahedralTripleGaugeEquiv hk).surjective x
  simp only [tetrahedralTripleGauge,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
    Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [firstTriplePlacement,←place_trans,leadingPlacement_apply,leadingPlacement_apply]
  have hEntry (a b : Bits k) :
      oddLogicalLift hk A a b = (1 : UnaryMatrix) (oddGaugeEquiv hk a).1 (oddGaugeEquiv hk b).1 *
        A (oddGaugeEquiv hk a).2 (oddGaugeEquiv hk b).2 := by
    have he := congrArg (fun Q : OddGaugeMatrix k => Q (oddGaugeEquiv hk a) (oddGaugeEquiv hk b))
      (oddGauge_logicalLift hk A)
    simpa only [oddGaugeMatrix,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
      Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.kroneckerMap_apply] using he
  rw [hEntry]
  simp only [tetrahedralTripleGaugeEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.refl_apply,tripleGaugeZip,bitsBlockEquiv,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply]
  simp only [Matrix.one_apply,← (oddGaugeEquiv hk).apply_eq_iff_eq,Prod.ext_iff]
  split_ifs <;> simp_all

/-- The placement of an actual local width element acts on the tensor
embedding by its literal local logical matrix on the first factor. -/
theorem tetrahedralLogicalFusion_placeFirst_intertwines {k : ℕ}
    (G : GateLibrary) (hk : Odd k) (ht : Odd ((k+k)+k))
    (hG : ∀ g, Fixed (G.matrix g)) (u : widthGroup G k) :
    let h := libraryGlobals_of_tetrahedral G hG
    let A := (oddLogicalUnitary G h k u).val
    let B := (oddLogicalUnitary G h ((k+k)+k) (oddBlock_widthPlacement G (firstTriplePlacement k) u)).val
    B * tetrahedralLogicalFusion hk ht =
      tetrahedralLogicalFusion hk ht * (A ⊗ₖ (1 : OddLogicalMatrix k) ⊗ₖ (1 : OddLogicalMatrix k)) := by
  dsimp only
  let h := libraryGlobals_of_tetrahedral G hG
  let A := (oddLogicalUnitary G h k u).val
  let w := oddBlock_widthPlacement G (firstTriplePlacement k) u
  let B := (oddLogicalUnitary G h ((k+k)+k) w).val
  let X := A ⊗ₖ (1 : OddLogicalMatrix k) ⊗ₖ (1 : OddLogicalMatrix k)
  have hw : (w.val : QubitMatrix ((k+k)+k)) =
      place (firstTriplePlacement k) (oddLogicalLift hk A) := by
    change place (firstTriplePlacement k) (u.val : QubitMatrix k) = _
    rw [widthMatrix_eq_oddLogicalLift G hk hG u]
  have ho : tetrahedralTripleGauge hk (w.val : QubitMatrix ((k+k)+k)) =
      (1 : Matrix TripleGaugeLabels TripleGaugeLabels ℂ) ⊗ₖ X := by
    rw [hw,tetrahedralTripleGauge_placeFirst hk]
  have hI : tetrahedralTripleGauge hk (w.val : QubitMatrix ((k+k)+k)) * tetrahedralTensorSpinor k =
      tetrahedralTensorSpinor k * ((1 : UnaryMatrix) ⊗ₖ X) := by
    rw [ho,tetrahedralTensorSpinor,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  have he := congrArg (TensorMonomialReflection.reindex
    (tripleAmbientToBlocks hk ht) (Equiv.refl (Bit × TripleOddLabels k))) hI
  rw [gaugeRect_reindex_equiv,reindex_triple_to_ambient,widthMatrix_eq_oddLogicalLift G ht hG w,
    oddGauge_logicalLift] at he
  rw [reindex_mul (tripleAmbientToBlocks hk ht) (Equiv.refl _) (Equiv.refl _)] at he
  exact gaugeZeroRect_intertwines _ (tetrahedralRectSpinor_Z hk ht) 1
    (by simp) B X he

end
end AdditiveDichotomyRebuild.NativeTetrahedral
