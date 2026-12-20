import AdditiveDichotomyRebuild.NativePhysicalV4SymmetricMoments
import AdditiveDichotomyRebuild.NativePhysicalV4OddOrthogonalMoment

/-! At the doubled width, a balanced computational word and its complement
produce a nonzero symmetric Bell coordinate in an actual joint sector. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open TransverseControlReduction NativeExtraspecialOperatorBasis
open NativeBellCharacterBridge NativeMultiplicityMoments NativeBulkCoordinates
open MultiplicitySliceCompression TensorSquareReduction HomogeneousRayReflection
open Filter Representation
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

local instance v4BalancedEuclideanInner (i : Type*) [Fintype i] :
    InnerProductSpace ℂ (EuclideanSpace ℂ i) := PiLp.innerProductSpace (fun _ : i => ℂ)

private def balancedBits (k : ℕ) : Bits (k+k) := fun i => if i.val < k then 0 else 1

private theorem balancedBits_left (k : ℕ) (i : Fin k) :
    balancedBits k (Fin.castAdd k i) = 0 := by
  change (if i.val < k then (0 : Bit) else 1) = 0
  exact ite_eq_left i.isLt

private theorem balancedBits_right (k : ℕ) (i : Fin k) :
    balancedBits k (Fin.natAdd k i) = 1 := by
  change (if k+i.val < k then (0 : Bit) else 1) = 1
  exact ite_eq_right (by omega)

private theorem balancedBits_addNat (k : ℕ) (i : Fin k) :
    balancedBits k (i.addNat k) = 1 := by
  change (if i.val+k < k then (0 : Bit) else 1) = 1
  exact ite_eq_right (by omega)

private theorem weight_balancedBits (k : ℕ) : weight (balancedBits k) = k := by
  unfold weight
  rw [Fin.sum_univ_add]
  simp [balancedBits_left,balancedBits_addNat]

private theorem globalZ_projector_column {n : ℕ} {e : Bit} {x : Bits n}
    (hx : weight x % 2 = e.val) (y : Bits n) :
    axisProjector e (globalZ n) y x = (1 : QubitMatrix n) y x := by
  classical
  have he : (-1 : ℂ)^e.val = sectorSign e := by fin_cases e <;> norm_num [sectorSign]
  by_cases h : y = x
  · subst y
    have hZ := (tensorZ_diag_eq_iff_parity x e).mpr hx
    change globalZ n x x = _ at hZ
    rw [he] at hZ
    simp only [axisProjector,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,hZ,
      smul_eq_mul,sectorSign_mul_self]
    norm_num
  · have hZ : globalZ n y x = 0 := (tensorZ_apply y x).trans (ite_eq_right h)
    simp [axisProjector,Matrix.one_apply_ne h,hZ]

/-- The literal projector column for a word of the chosen parity. -/
private theorem jointProjector_word_column {n : ℕ} (a : Bit) {b : Bit}
    {x : Bits n} (hx : weight x % 2 = b.val) (y : Bits n) :
    jointProjector a b y x = (1/2 : ℂ) *
      ((if y = x then 1 else 0) + sectorSign a * (if y = flipAll x then 1 else 0)) := by
  classical
  have hcol : jointProjector a b y x = axisProjector a (globalX n) y x := by
    calc
      _ = (axisProjector a (globalX n) * (1 : QubitMatrix n)) y x := by
        rw [jointProjector,Matrix.mul_apply,Matrix.mul_apply]
        simp only [globalZ_projector_column hx]
      _ = _ := by rw [Matrix.mul_one]
  rw [hcol]
  have hX : globalX n y x = if y = flipAll x then (1 : ℂ) else 0 := by
    rw [globalX_eq_flipAllPerm]
    rfl
  simp only [axisProjector,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.one_apply,hX]

/-- Evaluating the original joint-sector extension by zero on a
computational diagonal entry uses just the word and its complement. -/
theorem jointSandwich_word_diag {n : ℕ} (hn : Even n) (a : Bit) {b : Bit}
    {x : Bits n} (hx : weight x % 2 = b.val) (F : QubitMatrix n) :
    ((jointProjector a b * F * jointProjector a b) : QubitMatrix n) x x = (1/4 : ℂ) *
      (F x x + F (flipAll x) (flipAll x) +
        sectorSign a * (F x (flipAll x) + F (flipAll x) x)) := by
  classical
  let P : QubitMatrix n := jointProjector a b
  let s := sectorSign a
  let v := flipAll x
  have hP (y : Bits n) : P y x = (1/2 : ℂ) *
      ((if y = x then 1 else 0) + s * (if y = v then 1 else 0)) :=
    jointProjector_word_column a hx y
  have hMul (A : QubitMatrix n) (y : Bits n) :
      (A * P) y x = (1/2 : ℂ) * (A y x + s*A y v) := by
    rw [Matrix.mul_apply]
    simp_rw [hP]
    calc
      (∑ z, A y z * ((1/2 : ℂ) *
          ((if z = x then 1 else 0) + s * (if z = v then 1 else 0)))) =
        (1/2 : ℂ) * ((∑ z, if z = x then A y z else 0) +
          s * ∑ z, if z = v then A y z else 0) := by
        rw [mul_add,Finset.mul_sum,← mul_assoc (1/2 : ℂ) s,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> ring
      _ = _ := by simp
  have hLeft (y : Bits n) : (P * F) x y = (1/2 : ℂ) * (F x y + s*F v y) := by
    have he := hMul F.transpose y
    have ht : (F.transpose * P) y x = (P * F) x y := by
      have ht' : (F.transpose * P).transpose = P * F := by
        rw [Matrix.transpose_mul,Matrix.transpose_transpose]
        exact congrArg (fun T : QubitMatrix n => T * F) (jointProjector_transpose hn a b)
      exact congrArg (fun M : QubitMatrix n => M x y) ht'
    rw [ht] at he
    exact he
  rw [hMul (P * F),hLeft,hLeft]
  change (1/2 : ℂ) * ((1/2 : ℂ) * (F x x + s*F v x) +
    s*((1/2 : ℂ) * (F x v+s*F v v))) = _
  have hs : s*s = 1 := sectorSign_mul_self a
  calc
    _ = (1/4 : ℂ) * (F x x + (s*s)*F v v + s*(F x v+F v x)) := by ring
    _ = _ := by rw [hs,one_mul]

private theorem balanced_tensor_entries (k : ℕ) (B : UnaryMatrix) :
    let x := balancedBits k
    let y := flipAll x
    let T := tensorPower B (k+k)
    T x x = (B 0 0 * B 1 1)^k ∧ T y y = (B 0 0 * B 1 1)^k ∧
      T x y = (B 0 1 * B 1 0)^k ∧ T y x = (B 0 1 * B 1 0)^k := by
  dsimp only
  unfold tensorPower
  simp only [Fin.prod_univ_add,balancedBits_left,balancedBits_right,flipAll]
  have hz : flipBit (0 : Bit) = 1 := rfl
  have ho : flipBit (1 : Bit) = 0 := rfl
  simp only [hz,ho,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  simp [mul_comm]

/-- An actual doubled width always has one of these two parity-minus
joint sectors with a nonzero diagonal of the extended Bell tensor. -/
theorem exists_nonzero_balanced_jointSandwich (k : ℕ) (hk : Odd k)
    (B : UnaryMatrix) (hB : IsUnitary B) :
    ∃ a : Bit, ∃ x : Bits (k+k),
      ((jointProjector a 1 * tensorPower B (k+k) * jointProjector a 1) : QubitMatrix (k+k)) x x ≠ 0 := by
  classical
  let x := balancedBits k
  let y := flipAll x
  let T := tensorPower B (k+k)
  let d : ℂ := (B 0 0 * B 1 1)^k
  let e : ℂ := (B 0 1 * B 1 0)^k
  have hx : weight x % 2 = (1 : Bit).val := by
    change weight (balancedBits k) % 2 = 1
    rw [weight_balancedBits]
    obtain ⟨l,hl⟩ := hk
    omega
  obtain ⟨hxx,hyy,hxy,hyx⟩ := balanced_tensor_entries k B
  change T x x = d at hxx
  change T y y = d at hyy
  change T x y = e at hxy
  change T y x = e at hyx
  have hEval (a : Bit) :
      ((jointProjector a 1 * T * jointProjector a 1) : QubitMatrix (k+k)) x x =
        (1/2 : ℂ) * (d + sectorSign a * e) := by
    rw [jointSandwich_word_diag ⟨k,rfl⟩ a hx T]
    change (1/4 : ℂ) * (T x x+T y y+sectorSign a*(T x y+T y x)) = _
    rw [hxx,hyy,hxy,hyx]
    ring
  by_contra! hall
  have h₀ := hEval 0
  have h₁ := hEval 1
  rw [hall 0 x] at h₀
  rw [hall 1 x] at h₁
  have hp := (mul_eq_zero.mp h₀.symm).resolve_left (by norm_num : (1/2 : ℂ) ≠ 0)
  have hm := (mul_eq_zero.mp h₁.symm).resolve_left (by norm_num : (1/2 : ℂ) ≠ 0)
  norm_num [sectorSign] at hp hm
  have hd : d = 0 := by linear_combination (hp+hm)/2
  have he : e = 0 := by linear_combination (hp-hm)/2
  have hd' : B 0 0 * B 1 1 = 0 := by
    by_contra hn
    exact (pow_ne_zero k hn) hd
  have he' : B 0 1 * B 1 0 = 0 := by
    by_contra hn
    exact (pow_ne_zero k hn) he
  let U : UnaryMatrixˣ := ⟨B,B.conjTranspose,hB.2,hB.1⟩
  have hUnit : IsUnit B := ⟨U,rfl⟩
  have hdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  apply hdet
  rw [Matrix.det_fin_two,hd',he',sub_zero]


/-- Extension of the compressed tensor by the literal sector inclusion
has two physical projector factors. This computes the actual bilinear
matrix, including the normalization of the original Bell vector. -/
theorem extend_joint_compressedBell {G : GateLibrary} {n : ℕ} {a b : Bit}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : Even n)
    (D : OrthonormalBasis ι ℂ (jointSector n a b)) (B : NativeBellForm G) :
    let J := subspaceMatrix (jointSector n a b) D
    J * compressedBell J (bellVector B n) * J.transpose =
      BellPauliVectorization.rootTwo⁻¹ ^ n •
        (jointProjector a b * tensorPower B.frame.matrix n * jointProjector a b) := by
  dsimp only
  let J := subspaceMatrix (jointSector n a b) D
  let P : QubitMatrix n := jointProjector a b
  have hP : J * J.conjTranspose = P := jointSectorMatrix_projection hn D
  have hPt : J.conjTranspose.transpose * J.transpose = P := by
    rw [← Matrix.transpose_mul,hP,jointProjector_transpose hn]
  change J * compressedBell J (bellVector B n) * J.transpose = _
  rw [compressedBell_eq_congruence,Matrix.mul_smul,Matrix.smul_mul]
  calc
    _ = BellPauliVectorization.rootTwo⁻¹ ^ n •
        ((J * J.conjTranspose) * tensorPower B.frame.matrix n *
          (J.conjTranspose.transpose * J.transpose)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP,hPt]

/-- If there is a native Bell form, at large doubled widths one actual
joint sector is orthogonal with fourth moment three. The choice of sector
comes from the literal balanced computational Bell coefficient. -/
theorem eventually_doubledJoint_orthogonal_moment (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hp : ¬ SatisfiesProductCondition G)
    (hm : ¬ SatisfiesMonomialCondition G) (hexact : HasExactUnaryCharacters G)
    (hno : homogeneousRaySet G = ∅) (hG : libraryCommutesWithGlobals G)
    (hA : PhysicalV4AxisCover G) (hb : Nonempty (NativeBellForm G)) :
    ∀ᶠ k in atTop, Odd k → ∀ [Fintype (widthGroup G (k+k))],
      ∃ a : Bit, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (D : OrthonormalBasis ι ℂ (jointSector (k+k) a 1)), 3 ≤ Fintype.card ι →
        let σ := jointSectorUnitary G hG D
        FiniteMoment.fourthMoment (fun g => (σ g).val) = 3 ∧
          ∃ s : SourceFormNormalization.SourceData (widthGroup G (k+k)) ι,
            s.representation = jointWidthRepresentation G hG D.toBasis ∧
            FiniteMoment.IsSymmetricForm s.form ∧ FiniteMoment.IsNondegenerateForm s.form ∧
            FiniteMoment.fourthMoment (SourceFormNormalization.imageMatrix s) = 3 := by
  obtain ⟨B⟩ := hb
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (eventually_jointSector_moment_alternatives G hf hp hm hexact hno hG hA)
  filter_upwards [eventually_ge_atTop N] with k hkN
  intro hk _
  have hn : Even (k+k) := ⟨k,rfl⟩
  obtain ⟨a,x,hx⟩ := exists_nonzero_balanced_jointSandwich k hk B.frame.matrix B.frame.unitary
  refine ⟨a,?_⟩
  intro ι _ _ D hd
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let σ := jointSectorUnitary G hG D
  let J := subspaceMatrix (jointSector (k+k) a 1) D
  let T := compressedBell J (bellVector B (k+k))
  let A := J * T * J.transpose
  have hAlt := hN (k+k) (by omega) hn a 1 ι D hd
  have hI := hAlt.1
  rw [← jointSectorUnitary_matrixUnits G hG D] at hI
  have he : MultiplicityBellForms.representation σ =
      FiniteMomentCommutant.matrixRepresentation (matrixUnits σ) := by
    ext g v j
    rfl
  let : IsIrreducible (MultiplicityBellForms.representation σ) := he ▸ hI
  obtain ⟨ξ,hξ⟩ := exists_common_widthCharacter hexact (k+k)
  have hT : T ∈ MultiplicityBellForms.tensorSpace σ ξ :=
    compressedBell_mem (widthUnitaryRepresentation G (k+k)) σ ξ J
      (jointSectorMatrix_intertwines G hG D) (bellVector B (k+k)) (hξ B)
  have hNorm : BellPauliVectorization.rootTwo⁻¹ ^ (k+k) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero BellPauliVectorization.rootTwo_ne_zero)
  have hDiag : A x x ≠ 0 := by
    change (J * compressedBell J (bellVector B (k+k)) * J.transpose) x x ≠ 0
    have he := congrArg (fun M : QubitMatrix (k+k) => M x x)
      (extend_joint_compressedBell hn D B)
    rw [he,Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero hNorm hx
  have hne : T ≠ 0 := by
    intro hz
    apply hDiag
    simp [A,hz]
  have hSym : T.transpose = T := by
    rcases MultiplicityBellForms.tensor_transpose_eq_or_neg σ ξ hT hne with hs | ha
    · exact hs
    · have hAS : A.transpose = -A := by
        simp only [A,Matrix.transpose_mul,Matrix.transpose_transpose,ha,Matrix.neg_mul,
          Matrix.mul_neg,Matrix.mul_assoc]
      have h := congrArg (fun M : QubitMatrix (k+k) => M x x) hAS
      change A x x = -A x x at h
      exact (hDiag (by linear_combination h/2)).elim
  have hM := fourthMoment_three_of_nonzero_tensor σ ξ hd hT hne
    (hAlt.2.imp_right fun h => h.1)
  refine ⟨hM,?_⟩
  obtain ⟨s,hs,hSym,hNdeg,hImg⟩ := symmetricImage_of_nonzero_tensor σ ξ hT hne hSym hM
  exact ⟨s,hs.trans (jointSectorUnitary_matrixUnits G hG D),hSym,hNdeg,hImg⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
