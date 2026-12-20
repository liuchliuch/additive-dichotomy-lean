import AdditiveDichotomyRebuild.AcceptanceAmplitude
import AdditiveDichotomyRebuild.StandardQuantumGateInverse
import AdditiveDichotomyRebuild.NativeFreshAncillaComposition

/-! The acceptance-to-amplitude identity realized by literal positive gates
in the fixed quantum library. Wire zero is measured, and one last wire
holds the flag while the input register is uncomputed. -/
namespace AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
open GateSemantics ComputationalBitModel MainDichotomySpecification
open StandardQuantumGateLibrary StandardQuantumGateInverse NativeFreshAncillaComposition
open PositiveNativeWordInstance
open BinaryFiniteAlgebraicMatrixLog (reindexStarAlgEquiv)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def bitBool : Bit ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

def flagBasis (n : ℕ) : Bits (n+1) ≃ Bits n × Bool :=
  (bitsEquiv n 1).trans (Equiv.prodCongr (Equiv.refl _) (oneBitEquiv.trans bitBool))

@[simp] theorem flagBasis_symm_apply {n : ℕ} (x : Bits n) (b : Bool) :
    (flagBasis n).symm (x,b) = Fin.append x (fun _ => bitBool.symm b) := rfl

def dataWires (n : ℕ) : Placement n (n+1) := Fin.castAddEmb 1

def copyPlacement (n : ℕ) (hn : 0 < n) : Placement 2 (n+1) where
  toFun i := if i = 0 then Fin.castAdd 1 ⟨0, hn⟩ else Fin.natAdd n 0
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp at hv ⊢ <;> omega

@[simp] theorem copyPlacement_zero (n : ℕ) (hn : 0 < n) :
    copyPlacement n hn 0 = Fin.castAdd 1 (⟨0,hn⟩ : Fin n) := by simp [copyPlacement]

@[simp] theorem copyPlacement_one (n : ℕ) (hn : 0 < n) :
    copyPlacement n hn 1 = Fin.natAdd n (0 : Fin 1) := by simp [copyPlacement]

def copyFlag (n : ℕ) (hn : 0 < n) : GateApplication standardLibrary (n+1) := by
  refine ⟨⟨2, by change 2 < 3; decide⟩, ?_⟩
  change Placement 2 (n+1)
  exact copyPlacement n hn

def accepts {n : ℕ} (hn : 0 < n) (x : Bits n) : Bool := decide (x ⟨0,hn⟩ = 1)

def completeWord {n : ℕ} (hn : 0 < n) (c : Circuit standardLibrary n) :
    Circuit standardLibrary (n+1) :=
  let forward := transportCircuit (dataWires n) c
  forward ++ ([copyFlag n hn] ++ inverseCircuit forward)

theorem dataWires_agreeOff {n : ℕ} (x y : Bits n) (a b : Bool) :
    AgreeOff (dataWires n) ((flagBasis n).symm (y,b)) ((flagBasis n).symm (x,a)) ↔ b = a := by
  constructor
  · intro h
    have hb : Fin.natAdd n (0 : Fin 1) ∉ Set.range (dataWires n) := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      have hi' := i.isLt
      simp only [dataWires, Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd,
        Fin.val_zero, Nat.add_zero] at hv
      omega
    have hv := h _ hb
    simp only [flagBasis_symm_apply, Fin.append_right] at hv
    exact bitBool.symm.injective hv
  · rintro rfl i hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i hi
    · intro h
      exact False.elim (h ⟨j,rfl⟩)
    · intro h
      simp only [flagBasis_symm_apply, Fin.append_right]

theorem reindex_place_data {n : ℕ} (U : QubitMatrix n) :
    reindexStarAlgEquiv (flagBasis n) (place (dataWires n) U) = AcceptanceAmplitude.liftFlag U := by
  classical
  ext ⟨y,b⟩ ⟨x,a⟩
  have hy : restrict (dataWires n) ((flagBasis n).symm (y,b)) = y := by
    funext i; simp [restrict, dataWires]
  have hx : restrict (dataWires n) ((flagBasis n).symm (x,a)) = x := by
    funext i; simp [restrict, dataWires]
  change place (dataWires n) U ((flagBasis n).symm (y,b)) ((flagBasis n).symm (x,a)) = _
  simp only [place, dataWires_agreeOff, hx, hy, AcceptanceAmplitude.liftFlag]

theorem copyPlacement_agreeOff {n : ℕ} (hn : 0 < n) (x y : Bits n) (a b : Bool) :
    AgreeOff (copyPlacement n hn) ((flagBasis n).symm (y,b)) ((flagBasis n).symm (x,a)) ↔
      ∀ i : Fin n, i ≠ ⟨0,hn⟩ → y i = x i := by
  constructor
  · intro h i hi
    have hoff : Fin.castAdd 1 i ∉ Set.range (copyPlacement n hn) := by
      rintro ⟨j, hj⟩
      fin_cases j
      · change copyPlacement n hn (0 : Fin 2) = Fin.castAdd 1 i at hj
        rw [copyPlacement_zero] at hj
        exact hi ((Fin.castAdd_inj.mp hj).symm)
      · change copyPlacement n hn (1 : Fin 2) = Fin.castAdd 1 i at hj
        rw [copyPlacement_one] at hj
        have hv := congrArg Fin.val hj
        have hi' := i.isLt
        simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero, Fin.val_castAdd] at hv
        omega
    simpa only [flagBasis_symm_apply, Fin.append_left] using h _ hoff
  · intro h i hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i hi
    · intro hj
      have hne : j ≠ ⟨0,hn⟩ := by
        rintro rfl
        exact hj ⟨0, copyPlacement_zero n hn⟩
      simpa only [flagBasis_symm_apply, Fin.append_left] using h j hne
    · intro hj
      have hz : j = 0 := Subsingleton.elim _ _
      subst j
      exact False.elim (hj ⟨1, copyPlacement_one n hn⟩)

private theorem control_flip (c : Bit) (a : Bool) :
    (if c = 0 then bitBool.symm a else flipBit (bitBool.symm a)) =
      bitBool.symm (if c = 1 then !a else a) := by
  fin_cases c <;> cases a <;> rfl

private theorem copy_restrict {n : ℕ} (hn : 0 < n) (x : Bits n) (a : Bool) :
    twoBitEquiv (restrict (copyPlacement n hn) ((flagBasis n).symm (x,a))) =
      (x ⟨0,hn⟩, bitBool.symm a) := by
  change ((restrict _ _) 0, (restrict _ _) 1) = _
  simp only [restrict, copyPlacement_zero, copyPlacement_one, flagBasis_symm_apply,
    Fin.append_left, Fin.append_right]

theorem reindex_copyFlag {n : ℕ} (hn : 0 < n) :
    reindexStarAlgEquiv (flagBasis n) (copyFlag n hn).matrix =
      AcceptanceAmplitude.controlledFlag (accepts hn) := by
  classical
  ext ⟨y,b⟩ ⟨x,a⟩
  let c : Fin n := ⟨0,hn⟩
  have hdata : y = x ↔ y c = x c ∧ ∀ i : Fin n, i ≠ c → y i = x i := by
    constructor
    · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨hc,ho⟩
      funext i
      by_cases hi : i = c
      · simpa only [hi] using hc
      · exact ho i hi
  change place (copyPlacement n hn) (pairCNOT.submatrix twoBitEquiv twoBitEquiv)
    ((flagBasis n).symm (y,b)) ((flagBasis n).symm (x,a)) = _
  simp only [place, copyPlacement_agreeOff]
  simp only [Matrix.submatrix_apply, copy_restrict, pairCNOT, Prod.mk.injEq, control_flip,
    AcceptanceAmplitude.controlledFlag, accepts, decide_eq_true_eq]
  change (if ∀ i : Fin n, i ≠ c → y i = x i then
    if y c = x c ∧ bitBool.symm b = bitBool.symm (if x c = 1 then !a else a) then 1 else 0 else 0) =
      (if y = x then if b = (if x c = 1 then !a else a) then 1 else 0 else (0:ℂ))
  by_cases h₁ : y c = x c <;> by_cases h₂ : ∀ i : Fin n, i ≠ c → y i = x i <;>
    simp [h₁, h₂, hdata]

theorem evaluate_completeWord {n : ℕ} (hn : 0 < n) (c : Circuit standardLibrary n) :
    reindexStarAlgEquiv (flagBasis n) (evaluate (completeWord hn c)) =
      AcceptanceAmplitude.completeCircuit (evaluate c) (accepts hn) := by
  unfold completeWord
  simp only [evaluate_append, evaluate_inverseCircuit, evaluate_cons, evaluate_nil, one_mul,
    evaluate_transportCircuit, mul_assoc, map_mul]
  change star (reindexStarAlgEquiv (flagBasis n) (place (dataWires n) (evaluate c))) *
    (reindexStarAlgEquiv (flagBasis n) (copyFlag n hn).matrix *
      reindexStarAlgEquiv (flagBasis n) (place (dataWires n) (evaluate c))) = _
  rw [reindex_place_data, reindex_copyFlag]
  have h : star (AcceptanceAmplitude.liftFlag (evaluate c)) =
      AcceptanceAmplitude.liftFlag (AcceptanceAmplitude.dagger (evaluate c)) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change star (AcceptanceAmplitude.liftFlag (evaluate c) (y,b) (x,a)) = _
    by_cases hab : a=b <;> simp [AcceptanceAmplitude.liftFlag, AcceptanceAmplitude.dagger, hab, eq_comm]
  rw [h]
  rfl

def endpointWord (n : ℕ) (b : Bool) : Binary := List.replicate n false ++ [b]

@[simp] theorem endpointWord_length (n : ℕ) (b : Bool) :
    (endpointWord n b).length = n+1 := by simp [endpointWord]

theorem endpoint_endpointWord (n : ℕ) (b : Bool) :
    endpoint (endpointWord n b) (endpointWord_length n b) =
      (flagBasis n).symm ((fun _ => 0),b) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hget : (endpointWord n b)[(Fin.castAdd 1 i).val]'(by
        rw [endpointWord_length]; exact (Fin.castAdd 1 i).isLt) = false := by
      have hi : i.val < (List.replicate n false).length := by simp
      simp only [endpointWord, Fin.val_castAdd, List.getElem_append_left hi, List.getElem_replicate]
    simp only [endpoint, hget, Bool.false_eq_true, ite_false, flagBasis_symm_apply, Fin.append_left]
  | right i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hget : (endpointWord n b)[(Fin.natAdd n (0 : Fin 1)).val]'(by
        rw [endpointWord_length]; exact (Fin.natAdd n (0 : Fin 1)).isLt) = b := by
      have hi : (List.replicate n false).length ≤ n := by simp
      simp only [endpointWord, Fin.val_natAdd, Fin.val_zero, Nat.add_zero,
        List.getElem_append_right hi, List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
    simp only [endpoint, hget, flagBasis_symm_apply, Fin.append_right]
    rfl

def completeInstance (q : QuantumInstance) : Instance (nativeSignature standardLibrary) :=
  nativeInstance (endpointWord q.val.width false) (endpointWord q.val.width true)
    (completeWord q.property (asNative q).circuit) (endpointWord_length _ _) (endpointWord_length _ _)

theorem completeInstance_amplitude (q : QuantumInstance) :
    (completeInstance q).amplitude = (acceptance q : ℂ) := by
  unfold completeInstance
  rw [nativeInstance_amplitude, endpoint_endpointWord, endpoint_endpointWord]
  let z : Bits q.val.width := fun _ => 0
  have h := congrArg (fun M : Matrix (Bits q.val.width × Bool) (Bits q.val.width × Bool) ℂ =>
    M (z,true) (z,false)) (evaluate_completeWord q.property (asNative q).circuit)
  change evaluate (completeWord q.property (asNative q).circuit)
    ((flagBasis q.val.width).symm (z,true)) ((flagBasis q.val.width).symm (z,false)) =
    AcceptanceAmplitude.completeCircuit (evaluate (asNative q).circuit) (accepts q.property)
      (z,true) (z,false) at h
  rw [h, AcceptanceAmplitude.completeCircuit_entry_eq_acceptance,
    ← quantumMatrix_eq_evaluate q]
  simp [AcceptanceAmplitude.acceptanceProbability, accepts, AcceptanceAmplitude.probabilityWeight_eq_norm_sq, acceptance, z]
  rfl

theorem completeInstance_modulus (q : QuantumInstance) :
    (completeInstance q).modulus = acceptance q := by
  rw [Instance.modulus, completeInstance_amplitude]
  simp [Real.norm_eq_abs, abs_of_nonneg (acceptance_nonneg q)]

theorem completeInstance_probability (q : QuantumInstance) :
    (completeInstance q).probability = acceptance q ^ 2 := by
  rw [Instance.probability_eq_modulus_sq, completeInstance_modulus]

end
end AdditiveDichotomyRebuild.AcceptanceAmplitudeCircuit
