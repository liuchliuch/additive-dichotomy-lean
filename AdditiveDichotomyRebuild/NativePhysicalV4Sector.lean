import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Trace

/-! Literal simultaneous eigenspaces of both physical global Paulis.
All products and traces below are in the original physical matrix space. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Products of the displayed Pauli factors have this phase-free label. -/
def factorProduct : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

def factorPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1,1,1,1], ![1,1,Complex.I,-Complex.I],
    ![1,-Complex.I,1,Complex.I], ![1,Complex.I,-Complex.I,1]]

theorem factorPhase_ne_zero (a b : Fin 4) : factorPhase a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [factorPhase,Complex.I_ne_zero]

theorem unaryPauli_product (a b : Fin 4) :
    unaryPauli a * unaryPauli b = factorPhase a b • unaryPauli (factorProduct a b) := by
  ext y x
  fin_cases a <;> fin_cases b <;> fin_cases y <;> fin_cases x <;>
    simp [factorPhase,factorProduct,unaryPauli,pauliX,pauliY,pauliZ,Matrix.mul_apply,
      Matrix.one_apply,Fin.sum_univ_succ,Complex.I_mul_I]

def labelProduct {n : ℕ} (p q : Label n) : Label n := fun i => factorProduct (p i) (q i)

def labelPhase {n : ℕ} (p q : Label n) : ℂ := ∏ i, factorPhase (p i) (q i)

theorem labelPhase_ne_zero {n : ℕ} (p q : Label n) : labelPhase p q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => factorPhase_ne_zero (p i) (q i)

theorem pauli_product {n : ℕ} (p q : Label n) :
    pauli p * pauli q = labelPhase p q • pauli (labelProduct p q) := by
  rw [pauli,pauli,← tensor_mul]
  ext y x
  simp only [tensor,unaryPauli_product,Matrix.smul_apply,smul_eq_mul,pauli,labelProduct,labelPhase,
    Finset.prod_mul_distrib]

def globalLabel (n : ℕ) (a : Fin 4) : Label n := fun _ => a

def globalPauli (n : ℕ) (a : Fin 4) : QubitMatrix n := pauli (globalLabel n a)

@[simp] theorem globalPauli_zero (n : ℕ) : globalPauli n 0 = 1 := by
  change tensor (fun _ : Fin n => (1 : UnaryMatrix)) = 1
  exact tensor_one n

abbrev globalX (n : ℕ) : QubitMatrix n := globalPauli n 1
abbrev globalY (n : ℕ) : QubitMatrix n := globalPauli n 2
abbrev globalZ (n : ℕ) : QubitMatrix n := globalPauli n 3

@[simp] theorem globalPauli_square (n : ℕ) (a : Fin 4) :
    globalPauli n a * globalPauli n a = 1 := pauli_square _

@[simp] theorem globalPauli_hermitian (n : ℕ) (a : Fin 4) :
    (globalPauli n a).conjTranspose = globalPauli n a := pauli_hermitian _

theorem globalX_mul_globalZ (n : ℕ) :
    globalX n * globalZ n = (-Complex.I)^n • globalY n := by
  have hp : labelProduct (globalLabel n 1) (globalLabel n 3) = globalLabel n 2 := rfl
  have he := pauli_product (globalLabel n 1) (globalLabel n 3)
  rw [hp] at he
  simpa [globalPauli,globalLabel,labelPhase,factorPhase] using he

theorem globalZ_mul_globalX (n : ℕ) :
    globalZ n * globalX n = Complex.I^n • globalY n := by
  have hp : labelProduct (globalLabel n 3) (globalLabel n 1) = globalLabel n 2 := rfl
  have he := pauli_product (globalLabel n 3) (globalLabel n 1)
  rw [hp] at he
  simpa [globalPauli,globalLabel,labelPhase,factorPhase] using he

theorem globalXZ_commute {n : ℕ} (hn : Even n) : Commute (globalX n) (globalZ n) := by
  show globalX n * globalZ n = globalZ n * globalX n
  rw [globalX_mul_globalZ,globalZ_mul_globalX,hn.neg_pow]

def sectorSign (a : Bit) : ℂ := if a = 0 then 1 else -1

@[simp] theorem sectorSign_mul_self (a : Bit) : sectorSign a * sectorSign a = 1 := by
  fin_cases a <;> norm_num [sectorSign]

@[simp] theorem sectorSign_ne_zero (a : Bit) : sectorSign a ≠ 0 := by
  fin_cases a <;> norm_num [sectorSign]

@[simp] theorem star_sectorSign (a : Bit) : star (sectorSign a) = sectorSign a := by
  fin_cases a <;> simp [sectorSign]

def axisProjector {n : ℕ} (a : Bit) (A : QubitMatrix n) : QubitMatrix n :=
  (1/2 : ℂ) • (1 + sectorSign a • A)

def jointProjector {n : ℕ} (a b : Bit) : QubitMatrix n :=
  axisProjector a (globalX n) * axisProjector b (globalZ n)

private theorem commute_axisProjector {n : ℕ} {A B : QubitMatrix n} (h : Commute A B) (a : Bit) :
    Commute A (axisProjector a B) :=
  ((Commute.one_right A).add_right (h.smul_right (sectorSign a))).smul_right (1/2 : ℂ)

private theorem axisProjectors_commute {n : ℕ} {A B : QubitMatrix n}
    (h : Commute A B) (a b : Bit) : Commute (axisProjector a A) (axisProjector b B) :=
  commute_axisProjector (commute_axisProjector h.symm a).symm b

theorem axisProjector_left_eigen {n : ℕ} (a : Bit) {A : QubitMatrix n} (h : A * A = 1) :
    A * axisProjector a A = sectorSign a • axisProjector a A := by
  calc
    _ = (1/2 : ℂ) • (A + sectorSign a • (1 : QubitMatrix n)) := by
      simp only [axisProjector,mul_smul_comm,mul_add,mul_one,h]
    _ = (1/2 : ℂ) • (sectorSign a • (1 + sectorSign a • A)) := by
      congr 1
      rw [smul_add,smul_smul,sectorSign_mul_self,one_smul,add_comm]
    _ = _ := smul_comm (1/2 : ℂ) (sectorSign a) (1 + sectorSign a • A)

theorem axisProjector_idempotent {n : ℕ} (a : Bit) {A : QubitMatrix n} (h : A * A = 1) :
    axisProjector a A * axisProjector a A = axisProjector a A := by
  calc
    _ = (1/2 : ℂ) • (axisProjector a A + sectorSign a • (A * axisProjector a A)) := by
      change ((1/2 : ℂ) • (1 + sectorSign a • A)) * axisProjector a A = _
      simp only [smul_mul_assoc,add_mul,one_mul]
    _ = (1/2 : ℂ) • (axisProjector a A + axisProjector a A) := by
      rw [axisProjector_left_eigen a h,smul_smul,sectorSign_mul_self,one_smul]
    _ = _ := by rw [← two_smul ℂ,smul_smul]; norm_num

theorem axisProjector_hermitian {n : ℕ} (a : Bit) {A : QubitMatrix n}
    (h : A.conjTranspose = A) : (axisProjector a A).conjTranspose = axisProjector a A := by
  simp [axisProjector,h,star_sectorSign]

theorem jointProjector_idempotent {n : ℕ} (hn : Even n) (a b : Bit) :
    (jointProjector (n := n) a b) * jointProjector a b = jointProjector a b := by
  let A := axisProjector a (globalX n)
  let B := axisProjector b (globalZ n)
  have h : B * A = A * B := (axisProjectors_commute (globalXZ_commute hn) a b).symm.eq
  change (A * B) * (A * B) = A * B
  calc
    _ = A * (B * A) * B := by simp only [Matrix.mul_assoc]
    _ = (A * A) * (B * B) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [axisProjector_idempotent _ (globalPauli_square _ _),
      axisProjector_idempotent _ (globalPauli_square _ _)]

theorem jointProjector_hermitian {n : ℕ} (hn : Even n) (a b : Bit) :
    (jointProjector (n := n) a b).conjTranspose = jointProjector a b := by
  rw [jointProjector,Matrix.conjTranspose_mul,
    axisProjector_hermitian _ (globalPauli_hermitian _ _),
    axisProjector_hermitian _ (globalPauli_hermitian _ _)]
  exact (axisProjectors_commute (globalXZ_commute hn) a b).symm.eq

theorem globalX_mul_jointProjector {n : ℕ} (a b : Bit) :
    globalX n * jointProjector a b = sectorSign a • jointProjector a b := by
  rw [jointProjector,← Matrix.mul_assoc,axisProjector_left_eigen _ (globalPauli_square _ _),
    smul_mul_assoc]

theorem globalZ_mul_jointProjector {n : ℕ} (hn : Even n) (a b : Bit) :
    globalZ n * jointProjector a b = sectorSign b • jointProjector a b := by
  rw [jointProjector,← Matrix.mul_assoc,
    (commute_axisProjector (globalXZ_commute hn).symm a).eq,Matrix.mul_assoc,
    axisProjector_left_eigen _ (globalPauli_square _ _),mul_smul_comm]

theorem jointProjector_expand {n : ℕ} (a b : Bit) :
    jointProjector (n := n) a b = (1/4 : ℂ) •
      (1 + sectorSign a • globalX n + sectorSign b • globalZ n +
        (sectorSign a * sectorSign b) • (globalX n * globalZ n)) := by
  unfold jointProjector axisProjector
  calc
    _ = ((1/2 : ℂ) * (1/2)) • ((1 + sectorSign a • globalX n) *
      (1 + sectorSign b • globalZ n)) := by rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    _ = _ := by
      rw [show (1/2 : ℂ) * (1/2) = 1/4 by norm_num]
      congr 1
      simp only [add_mul,mul_add,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,smul_add,
        smul_smul,mul_comm (sectorSign b) (sectorSign a)]
      abel

abbrev PhysicalSpace (n : ℕ) := EuclideanSpace ℂ (Bits n)

abbrev asOperator {n : ℕ} (A : QubitMatrix n) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A

theorem asOperator_mul_apply {n : ℕ} (A B : QubitMatrix n) (x : PhysicalSpace n) :
    asOperator (A*B) x = asOperator A (asOperator B x) := by
  exact DFunLike.congr_fun (map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B) x

theorem asOperator_smul_apply {n : ℕ} (c : ℂ) (A : QubitMatrix n) (x : PhysicalSpace n) :
    asOperator (c • A) x = c • asOperator A x := by
  exact DFunLike.congr_fun (map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) c A) x

def jointSector (n : ℕ) (a b : Bit) : Submodule ℂ (PhysicalSpace n) :=
  (asOperator (jointProjector a b)).toLinearMap.range

/-- The sector is embedded isometrically in the physical Hilbert space. -/
def jointSectorInclusion (n : ℕ) (a b : Bit) : jointSector n a b →ₗᵢ[ℂ] PhysicalSpace n :=
  (jointSector n a b).subtypeₗᵢ

private theorem axisProjector_apply_of_eigen {n : ℕ} (a : Bit) (A : QubitMatrix n)
    (v : PhysicalSpace n) (h : asOperator A v = sectorSign a • v) :
    asOperator (axisProjector a A) v = v := by
  simp only [axisProjector,map_smul,map_add,map_one,_root_.smul_apply,
    _root_.add_apply,one_apply_eq_self,h,smul_smul,sectorSign_mul_self,one_smul]
  rw [← two_smul ℂ,smul_smul]
  norm_num

/-- This range is exactly the simultaneous eigenspace of the two globals. -/
theorem mem_jointSector_iff {n : ℕ} (hn : Even n) (a b : Bit) (v : PhysicalSpace n) :
    v ∈ jointSector n a b ↔ asOperator (globalX n) v = sectorSign a • v ∧
      asOperator (globalZ n) v = sectorSign b • v := by
  constructor
  · rintro ⟨x,rfl⟩
    constructor
    · change asOperator (globalX n) (asOperator (jointProjector a b) x) =
        sectorSign a • asOperator (jointProjector a b) x
      rw [← asOperator_mul_apply,globalX_mul_jointProjector,asOperator_smul_apply]
    · change asOperator (globalZ n) (asOperator (jointProjector a b) x) =
        sectorSign b • asOperator (jointProjector a b) x
      rw [← asOperator_mul_apply,globalZ_mul_jointProjector hn,asOperator_smul_apply]
  · rintro ⟨hx,hz⟩
    refine ⟨v,?_⟩
    change asOperator (jointProjector a b) v = v
    rw [jointProjector,asOperator_mul_apply,axisProjector_apply_of_eigen _ _ _ hz,
      axisProjector_apply_of_eigen _ _ _ hx]

/-- The joint projector is the zero extension of the identity on the actual sector. -/
theorem jointProjector_fixes_sector {n : ℕ} (hn : Even n) {a b : Bit} (v : jointSector n a b) :
    asOperator (jointProjector a b) v.val = v.val := by
  obtain ⟨x,hx⟩ := v.property
  change asOperator (jointProjector a b) x = v.val at hx
  rw [← hx,← asOperator_mul_apply,jointProjector_idempotent hn]

def CommutesWithGlobals {n : ℕ} (A : QubitMatrix n) : Prop :=
  Commute A (globalX n) ∧ Commute A (globalZ n)

theorem commutesWithGlobals_jointProjector {n : ℕ} {A : QubitMatrix n}
    (hA : CommutesWithGlobals A) (a b : Bit) : Commute A (jointProjector a b) :=
  (commute_axisProjector hA.1 a).mul_right (commute_axisProjector hA.2 b)

/-- Restriction to the actual Hilbert subspace, for matrices preserving both axes. -/
def jointRestriction {n : ℕ} (a b : Bit) (A : QubitMatrix n) (hA : CommutesWithGlobals A) :
    jointSector n a b →ₗ[ℂ] jointSector n a b :=
  (asOperator A).toLinearMap.restrict (fun y hy => by
    obtain ⟨x,hx⟩ := hy
    change asOperator (jointProjector a b) x = y at hx
    refine ⟨asOperator A x,?_⟩
    change asOperator (jointProjector a b) (asOperator A x) = asOperator A y
    rw [← hx,← asOperator_mul_apply,← asOperator_mul_apply,(commutesWithGlobals_jointProjector hA a b).eq])

/-- Right multiplication by the physical projector represents the actual
restriction extended by zero from the orthogonal complement. -/
def jointCompressed {n : ℕ} (a b : Bit) (A : QubitMatrix n) : QubitMatrix n :=
  A * jointProjector a b

theorem jointCompressed_eq_sandwich {n : ℕ} (hn : Even n) (a b : Bit) {A : QubitMatrix n}
    (hA : CommutesWithGlobals A) : jointCompressed a b A = jointProjector a b * A * jointProjector a b := by
  unfold jointCompressed
  rw [← (commutesWithGlobals_jointProjector hA a b).eq,Matrix.mul_assoc,jointProjector_idempotent hn]

theorem jointRestriction_eq_iff_compressed_eq {n : ℕ} (hn : Even n) (a b : Bit)
    {A B : QubitMatrix n} (hA : CommutesWithGlobals A) (hB : CommutesWithGlobals B) :
    jointRestriction a b A hA = jointRestriction a b B hB ↔
      jointCompressed a b A = jointCompressed a b B := by
  constructor
  · intro h
    apply (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective
    ext x : 1
    let v : jointSector n a b := ⟨asOperator (jointProjector a b) x,⟨x,rfl⟩⟩
    have he := congrArg (fun f : jointSector n a b →ₗ[ℂ] jointSector n a b => (f v).val) h
    change asOperator A (asOperator (jointProjector a b) x) =
      asOperator B (asOperator (jointProjector a b) x) at he
    change asOperator (jointCompressed a b A) x = asOperator (jointCompressed a b B) x
    simpa only [jointCompressed,asOperator_mul_apply] using he
  · intro h
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have he := congrArg (fun M : QubitMatrix n => asOperator M v.val) h
    change asOperator A v.val = asOperator B v.val
    simpa only [jointCompressed,asOperator_mul_apply,jointProjector_fixes_sector hn v] using he

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
