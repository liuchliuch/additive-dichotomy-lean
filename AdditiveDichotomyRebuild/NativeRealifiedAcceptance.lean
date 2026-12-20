import AdditiveDichotomyRebuild.RealifiedGateRotations
import AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
import AdditiveDichotomyRebuild.NativeCleanBlockPlacement
import AdditiveDichotomyRebuild.NativeEncodedCleanComposition

/-! Literal local realification of the standard gates and the original
acceptance word. Unary gates use one shared identity padding wire. Every
gate uses one shared phase wire, ordered last in its three local ports. -/
namespace AdditiveDichotomyRebuild.NativeRealifiedAcceptance
open GateSemantics ComputationalBitModel MainDichotomySpecification
open StandardQuantumGateLibrary AcceptanceAmplitudeCircuit NativeFreshAncillaComposition
open NativeCleanBlockPlacement NativeEncodedCleanComposition CollectiveConservation
open PositiveNativeWordInstance (endpoint)
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def realifiedMatrix {n : ℕ} (A : QubitMatrix n) : QubitMatrix (n+1) :=
  ((Realification.realify A).map (algebraMap ℝ ℂ)).submatrix (flagBasis n) (flagBasis n)

@[simp] theorem realifiedMatrix_eval {n : ℕ} (A : QubitMatrix n) (y x : Bits (n+1)) :
    realifiedMatrix A y x = (Realification.realify A (flagBasis n y) (flagBasis n x) : ℂ) := rfl

theorem realifiedMatrix_mul {n : ℕ} (A B : QubitMatrix n) :
    realifiedMatrix (A*B) = realifiedMatrix A * realifiedMatrix B := by
  unfold realifiedMatrix
  rw [Realification.realify_mul, Matrix.map_mul, Matrix.submatrix_mul_equiv]

@[simp] theorem realifiedMatrix_one (n : ℕ) :
    realifiedMatrix (1 : QubitMatrix n) = 1 := by
  unfold realifiedMatrix
  rw [Realification.realify_one, Matrix.map_one, Matrix.submatrix_one_equiv] <;> simp

theorem realifiedMatrix_adjoint {n : ℕ} (A : QubitMatrix n) :
    realifiedMatrix A.conjTranspose = (realifiedMatrix A).conjTranspose := by
  ext y x
  simp only [realifiedMatrix_eval, Realification.realify_conjTranspose, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]

theorem realifiedMatrix_unitary {n : ℕ} (A : QubitMatrix n) (h : IsUnitary A) :
    IsUnitary (realifiedMatrix A) := by
  constructor
  · rw [← realifiedMatrix_adjoint, ← realifiedMatrix_mul, h.1, realifiedMatrix_one]
  · rw [← realifiedMatrix_adjoint, ← realifiedMatrix_mul, h.2, realifiedMatrix_one]

theorem realifiedMatrix_algebraic {n : ℕ} (A : QubitMatrix n) (h : AlgebraicMatrix A) :
    AlgebraicMatrix (realifiedMatrix A) := by
  intro y x
  rw [realifiedMatrix_eval]
  obtain ⟨y,b⟩ := flagBasis n y
  obtain ⟨x,c⟩ := flagBasis n x
  cases b <;> cases c
  · exact (algebraic_ofReal_iff _).mpr (algebraic_re (h y x))
  · exact (algebraic_ofReal_iff _).mpr (algebraic_im (h y x)).neg
  · exact (algebraic_ofReal_iff _).mpr (algebraic_im (h y x))
  · exact (algebraic_ofReal_iff _).mpr (algebraic_re (h y x))

theorem realifiedMatrix_place {k n : ℕ} (p : Placement k n) (A : QubitMatrix k) :
    realifiedMatrix (place p A) = place (blockWires p 1) (realifiedMatrix A) := by
  classical
  ext y x
  obtain ⟨⟨y,b⟩, rfl⟩ := (flagBasis n).symm.surjective y
  obtain ⟨⟨x,c⟩, rfl⟩ := (flagBasis n).symm.surjective x
  have hres (z : Bits n) (d : Bool) :
      restrict (blockWires p 1) ((flagBasis n).symm (z,d)) =
        (flagBasis k).symm (restrict p z,d) := by
    simp only [flagBasis_symm_apply, restrict_blockWires]
  have hoff :
      AgreeOff (blockWires p 1) ((flagBasis n).symm (y,b)) ((flagBasis n).symm (x,c)) ↔ AgreeOff p y x := by
    simp only [flagBasis_symm_apply, agreeOff_blockWires]
  rw [realifiedMatrix_eval]
  simp only [Equiv.apply_symm_apply, place, hres, hoff, realifiedMatrix_eval]
  split_ifs with h <;> cases b <;> cases c <;> simp [Realification.realify, place,h]

def padPort (g : Fin 3) : Placement (standardArity g) 2 :=
  Fin.castLEEmb (by fin_cases g <;> decide)

def paddedGate (g : Fin 3) : QubitMatrix 2 :=
  place (padPort g) (standardMatrix g)

def realGate (g : Fin 3) : QubitMatrix 3 := realifiedMatrix (paddedGate g)

def realLibrary : GateLibrary where
  size := 3
  arity := fun _ => 3
  matrix := realGate
  unitary g := realifiedMatrix_unitary _ (place_isUnitary _ (standardMatrix_isUnitary g))
  algebraic g := realifiedMatrix_algebraic _ (NativeSignedWordAlgebraic.application_algebraic
    (⟨g, padPort g⟩ : GateApplication standardLibrary 2))

/-- Gate numbering and the exact (data0, data1, phase) ordering of the
already proved SO(8) plane-rotation words. -/
def gateBasis : Bits 3 ≃ RealifiedGateRotations.Basis :=
  (flagBasis 2).trans (twoBitEquiv.prodCongr (Equiv.refl Bool))

def gateIndex : Bits 3 ≃ Fin 8 := gateBasis.trans RealifiedGateRotations.basisEquiv.symm

def realGateData (g : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  ![RealifiedGateRotations.realH, RealifiedGateRotations.realT, RealifiedGateRotations.realCNOT] g

private theorem paddedGate_unary (g : Fin 3) (hg : standardArity g = 1)
    (V : UnaryMatrix) (hV : ∀ x y, standardMatrix g x y = V (x ⟨0, by omega⟩) (y ⟨0, by omega⟩))
    (y x : Bits 2) :
    paddedGate g y x = RealifiedGateRotations.paddedUnary V (twoBitEquiv y) (twoBitEquiv x) := by
  classical
  have hoff : AgreeOff (padPort g) y x ↔ y 1 = x 1 := by
    constructor
    · intro h
      apply h
      rintro ⟨i, hi⟩
      have hval := congrArg Fin.val hi
      have hl := i.isLt
      simp only [padPort, Fin.castLEEmb_apply, Fin.val_castLE] at hval
      omega
    · intro h i hi
      have hne : i ≠ 0 := by
        rintro rfl
        apply hi
        exact ⟨⟨0, by omega⟩, by apply Fin.ext; rfl⟩
      have he : i = 1 := by fin_cases i <;> simp_all
      simpa only [he] using h
  simp only [paddedGate, place, hoff, RealifiedGateRotations.paddedUnary]
  rw [hV]
  rfl

private theorem paddedGate_cnot (y x : Bits 2) :
    paddedGate 2 y x = pairCNOT (twoBitEquiv y) (twoBitEquiv x) := by
  have he : padPort (2 : Fin 3) = (Function.Embedding.refl (Fin 2)) := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    rfl
  change @place 2 2 (padPort (2 : Fin 3)) (pairCNOT.submatrix twoBitEquiv twoBitEquiv) y x = _
  rw [he, place_refl]
  rfl

private theorem realify_pad_submatrix (V : Matrix (Bit × Bit) (Bit × Bit) ℂ)
    (y x : Bits 2 × Bool) :
    Realification.realify (V.submatrix twoBitEquiv twoBitEquiv) y x =
      Realification.realify V (twoBitEquiv y.1,y.2) (twoBitEquiv x.1,x.2) := by
  rcases y with ⟨y,b⟩
  rcases x with ⟨x,c⟩
  cases b <;> cases c <;> rfl

private theorem realGate_from_padded (g : Fin 3) (y x : Bits 3)
    (V : Matrix (Bit × Bit) (Bit × Bit) ℂ)
    (h₁ : paddedGate g = V.submatrix twoBitEquiv twoBitEquiv)
    (h₂ : realGateData g = (Realification.realify V).submatrix
      RealifiedGateRotations.basis RealifiedGateRotations.basis) :
    realGate g y x = (realGateData g (gateIndex y) (gateIndex x) : ℂ) := by
  have hcoord (z : Bits 3) : RealifiedGateRotations.basis (gateIndex z) = gateBasis z :=
    RealifiedGateRotations.basisEquiv.apply_symm_apply _
  unfold realGate
  rw [realifiedMatrix_eval, h₁, h₂, Matrix.submatrix_apply, hcoord, hcoord, realify_pad_submatrix]
  rfl

theorem realGate_reference (g : Fin 3) (y x : Bits 3) :
    realGate g y x = (realGateData g (gateIndex y) (gateIndex x) : ℂ) := by
  fin_cases g
  · apply realGate_from_padded 0 y x (RealifiedGateRotations.paddedUnary unaryH) _ rfl
    ext z w
    exact paddedGate_unary 0 rfl unaryH (by intro x y; rfl) z w
  · apply realGate_from_padded 1 y x (RealifiedGateRotations.paddedUnary unaryT) _ rfl
    ext z w
    exact paddedGate_unary 1 rfl unaryT (by intro x y; rfl) z w
  · apply realGate_from_padded 2 y x pairCNOT _ rfl
    ext z w
    exact paddedGate_cnot z w

def paddedPlacement {n : ℕ} : (g : Fin 3) → Placement (standardArity g) n → Placement 2 (n+1)
  | ⟨0,_⟩, p => blockWires p 1
  | ⟨1,_⟩, p => blockWires p 1
  | ⟨2,_⟩, p => p.trans (dataWires n)

theorem paddedPlacement_data {n : ℕ} (g : Fin 3) (p : Placement (standardArity g) n) :
    (padPort g).trans (paddedPlacement g p) = p.trans (dataWires n) := by
  fin_cases g <;> apply Function.Embedding.ext <;> intro i <;> fin_cases i <;> rfl

def realPlacement {n : ℕ} (a : GateApplication standardLibrary n) :
    Placement 3 (n+1+1) :=
  blockWires (paddedPlacement a.gate a.placement) 1

def realApplication {n : ℕ} (a : GateApplication standardLibrary n) :
    GateApplication realLibrary (n+1+1) := ⟨a.gate,realPlacement a⟩

theorem realApplication_matrix {n : ℕ} (a : GateApplication standardLibrary n) :
    (realApplication a).matrix = realifiedMatrix (place (dataWires n) a.matrix) := by
  change place (blockWires (paddedPlacement a.gate a.placement) 1)
    (realifiedMatrix (place (padPort a.gate) (standardMatrix a.gate))) =
      realifiedMatrix (place (dataWires n) (place a.placement (standardMatrix a.gate)))
  rw [← realifiedMatrix_place, place_trans, place_trans, paddedPlacement_data]

def realCircuit {n : ℕ} (c : Circuit standardLibrary n) : Circuit realLibrary (n+1+1) :=
  c.map realApplication

theorem realCircuit_evaluate {n : ℕ} (c : Circuit standardLibrary n) :
    evaluate (realCircuit c) = realifiedMatrix (place (dataWires n) (evaluate c)) := by
  induction c with
  | nil => simp [realCircuit]
  | cons a c ih =>
    simp only [realCircuit, List.map_cons, evaluate_cons]
    change evaluate (realCircuit c) * (realApplication a).matrix = _
    rw [ih, realApplication_matrix, ← realifiedMatrix_mul, ← place_mul]

def padEndpoint {n : ℕ} (x : Bits n) : Bits (n+1+1) :=
  (flagBasis (n+1)).symm ((flagBasis n).symm (x,false),false)

theorem encodeBits_padEndpoint {n : ℕ} (x : Bits n) :
    encodeBits (padEndpoint x) = encodeBits x ++ [false,false] := by
  have hz : encodeBits (fun _ : Fin 1 => bitBool.symm false) = [false] := rfl
  simp only [padEndpoint, flagBasis_symm_apply, encodeBits_append, hz, List.append_assoc, List.cons_append,
    List.nil_append]

theorem realCircuit_endpoint {n : ℕ} (c : Circuit standardLibrary n) (x y : Bits n) :
    evaluate (realCircuit c) (padEndpoint y) (padEndpoint x) = (((evaluate c) y x).re : ℂ) := by
  rw [realCircuit_evaluate]
  simp only [padEndpoint, realifiedMatrix_eval, Equiv.apply_symm_apply, Realification.realify_zero_zero]
  have hoff : AgreeOff (dataWires n) (Fin.append y (fun _ => bitBool.symm false))
      (Fin.append x (fun _ => bitBool.symm false)) :=
    (dataWires_agreeOff x y false false).2 rfl
  simp only [place, flagBasis_symm_apply, ite_eq_left hoff]
  have h (z : Bits n) : restrict (dataWires n) (Fin.append z (fun _ => bitBool.symm false)) = z := by
    funext i
    simp [restrict,dataWires]
  rw [h,h]

def realCompleteWord (q : QuantumInstance) : Circuit realLibrary (q.val.width+1+1+1) :=
  realCircuit (completeWord q.property (asNative q).circuit)

def realInput (q : QuantumInstance) : Bits (q.val.width+1+1+1) :=
  padEndpoint (endpoint (endpointWord q.val.width false) (endpointWord_length _ _))

def realOutput (q : QuantumInstance) : Bits (q.val.width+1+1+1) :=
  padEndpoint (endpoint (endpointWord q.val.width true) (endpointWord_length _ _))

theorem realCompleteWord_amplitude (q : QuantumInstance) :
    evaluate (realCompleteWord q) (realOutput q) (realInput q) = (acceptance q : ℂ) := by
  rw [realCompleteWord, realInput, realOutput, realCircuit_endpoint]
  have h := completeInstance_amplitude q
  unfold completeInstance at h
  rw [PositiveNativeWordInstance.nativeInstance_amplitude] at h
  rw [h, Complex.ofReal_re]

end
end AdditiveDichotomyRebuild.NativeRealifiedAcceptance
