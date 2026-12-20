import AdditiveDichotomyRebuild.NativeRealifiedAcceptance
import AdditiveDichotomyRebuild.EncodedDualRailControls

/-! Lift exact local six-rail representations to the full register and
compose them without an intermediate projection. All first rails precede
all second rails, just as in the compiler's six-rail representation. -/
namespace AdditiveDichotomyRebuild.NativeRealifiedAcceptance
open GateSemantics MainDichotomySpecification EncodedNativeLieControls EncodedInvariantCore
open NativeEncodedCleanComposition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def railCode (n : ℕ) : Bits n ↪ Bits (n+n) where
  toFun x := Fin.append x (flipBit ∘ x)
  inj' := by
    intro x y h
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i)

@[simp] theorem railCode_left {n : ℕ} (x : Bits n) (i : Fin n) :
    railCode n x (Fin.castAdd n i) = x i := by simp [railCode]

@[simp] theorem railCode_right {n : ℕ} (x : Bits n) (i : Fin n) :
    railCode n x (Fin.natAdd n i) = flipBit (x i) := by
  change Fin.append x (flipBit ∘ x) (Fin.natAdd n i) = _
  simp only [Fin.append_right, Function.comp_apply]

theorem railCode_three : railCode 3 = sixRailCode := by
  apply Function.Embedding.ext
  intro x
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [railCode_left]
    change x j = Fin.append (fun k => DualRailHopping.code (x k) 0)
      (fun k => DualRailHopping.code (x k) 1) (Fin.castAdd 3 j)
    rw [Fin.append_left]
    generalize x j = b
    fin_cases b <;> rfl
  · rw [railCode_right]
    change flipBit (x j) = Fin.append (fun k => DualRailHopping.code (x k) 0)
      (fun k => DualRailHopping.code (x k) 1) (Fin.natAdd 3 j)
    rw [Fin.append_right]
    generalize x j = b
    fin_cases b <;> rfl

theorem mem_range_railCode {n : ℕ} (y : Bits (n+n)) :
    y ∈ Set.range (railCode n) ↔ ∀ i : Fin n, y (Fin.natAdd n i) = flipBit (y (Fin.castAdd n i)) := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [railCode_right,railCode_left]
  · intro hy
    refine ⟨fun i => y (Fin.castAdd n i),?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact railCode_left _ _
    · rw [railCode_right, hy]

def railPlacement {k n : ℕ} (p : Placement k n) : Placement (k+k) (n+n) where
  toFun := Fin.append (fun i => Fin.castAdd n (p i)) (fun i => Fin.natAdd n (p i))
  inj' := by
    intro i j h
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at h
    · exact congrArg (Fin.castAdd k) (p.injective (Fin.castAdd_inj.mp h))
    · have hv := congrArg Fin.val h
      have hi := (p ‹Fin k›).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · have hv := congrArg Fin.val h
      rename_i a b
      have hb := (p b).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · exact congrArg (Fin.natAdd k) (p.injective ((Fin.natAdd_inj n).mp h))

@[simp] theorem railPlacement_left {k n : ℕ} (p : Placement k n) (i : Fin k) :
    railPlacement p (Fin.castAdd k i) = Fin.castAdd n (p i) := by simp [railPlacement]

@[simp] theorem railPlacement_right {k n : ℕ} (p : Placement k n) (i : Fin k) :
    railPlacement p (Fin.natAdd k i) = Fin.natAdd n (p i) := by
  change Fin.append (fun j => Fin.castAdd n (p j)) (fun j => Fin.natAdd n (p j)) (Fin.natAdd k i) = _
  rw [Fin.append_right]

theorem railPlacement_left_mem {k n : ℕ} (p : Placement k n) (i : Fin n) :
    Fin.castAdd n i ∈ Set.range (railPlacement p) ↔ i ∈ Set.range p := by
  constructor
  · rintro ⟨j,hj⟩
    induction j using Fin.addCases with
    | left j => exact ⟨j,Fin.castAdd_inj.mp (by simpa only [railPlacement_left] using hj)⟩
    | right j =>
      have hv := congrArg Fin.val hj
      have hi := i.isLt
      simp only [railPlacement_right, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.castAdd k j,railPlacement_left p j⟩

theorem railPlacement_right_mem {k n : ℕ} (p : Placement k n) (i : Fin n) :
    Fin.natAdd n i ∈ Set.range (railPlacement p) ↔ i ∈ Set.range p := by
  constructor
  · rintro ⟨j,hj⟩
    induction j using Fin.addCases with
    | left j =>
      have hv := congrArg Fin.val hj
      have hi := (p j).isLt
      simp only [railPlacement_left, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    | right j => exact ⟨j,(Fin.natAdd_inj n).mp (by simpa only [railPlacement_right] using hj)⟩
  · rintro ⟨j,rfl⟩
    exact ⟨Fin.natAdd k j,railPlacement_right p j⟩

@[simp] theorem restrict_railCode {k n : ℕ} (p : Placement k n) (x : Bits n) :
    restrict (railPlacement p) (railCode n x) = railCode k (restrict p x) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [restrict, railPlacement_left, railCode_left]
  · simp only [restrict, railPlacement_right, railCode_right]

theorem agreeOff_railCode {k n : ℕ} (p : Placement k n) (x y : Bits n) :
    AgreeOff (railPlacement p) (railCode n y) (railCode n x) ↔ AgreeOff p y x := by
  constructor
  · intro h i hi
    simpa only [railCode_left] using h (Fin.castAdd n i) (mt (railPlacement_left_mem p i).mp hi)
  · intro h i hi
    revert hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro hj
      simpa only [railCode_left] using h j (mt (railPlacement_left_mem p j).mpr hj)
    · intro hj
      simpa only [railCode_right] using congrArg flipBit (h j (mt (railPlacement_right_mem p j).mpr hj))

theorem restrict_outside_railCode {k n : ℕ} (p : Placement k n) {x : Bits n}
    {y : Bits (n+n)} (hy : y ∉ Set.range (railCode n))
    (hoff : AgreeOff (railPlacement p) y (railCode n x)) :
    restrict (railPlacement p) y ∉ Set.range (railCode k) := by
  intro h
  apply hy
  apply (mem_range_railCode (n := n) y).mpr
  intro i
  by_cases hi : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hi
    simpa only [restrict, railPlacement_left, railPlacement_right] using
      (mem_range_railCode (n := k) (restrict (railPlacement p) y)).mp h j
  · have h₀ := hoff (Fin.castAdd n i) (mt (railPlacement_left_mem p i).mp hi)
    have h₁ := hoff (Fin.natAdd n i) (mt (railPlacement_right_mem p i).mp hi)
    rw [h₀,h₁,railCode_left,railCode_right]

theorem represents_place_rails {k n : ℕ} (p : Placement k n) {P : QubitMatrix (k+k)}
    {A : QubitMatrix k} (h : Represents (railCode k) P A) :
    Represents (railCode n) (place (railPlacement p) P) (place p A) := by
  obtain ⟨hon,hoff⟩ := (represents_iff _ _ _).mp h
  apply (represents_iff _ _ _).mpr
  constructor
  · intro y x
    have he := agreeOff_railCode p x y
    by_cases hp : AgreeOff p y x
    · simp only [place, ite_eq_left hp, ite_eq_left (he.mpr hp), restrict_railCode, hon]
    · simp only [place, ite_eq_right hp, ite_eq_right (mt he.mp hp)]
  · intro y hy x
    by_cases he : AgreeOff (railPlacement p) y (railCode n x)
    · simp only [place, ite_eq_left he, restrict_railCode, hoff _ (restrict_outside_railCode p hy he)]
    · simp only [place, ite_eq_right he]

def liftedWord {n : ℕ} (U : Fin 3 → QubitMatrix 6)
    (c : Circuit StandardQuantumGateLibrary.standardLibrary n) :
    QubitMatrix ((n+1+1)+(n+1+1)) :=
  Realification.evaluateMatrices (c.map (fun a => place (railPlacement (realPlacement a)) (U a.gate)))

theorem liftedWord_represents {n : ℕ} (U : Fin 3 → QubitMatrix 6)
    (hU : ∀ g, Represents sixRailCode (U g) (realGate g))
    (c : Circuit StandardQuantumGateLibrary.standardLibrary n) :
    Represents (railCode (n+1+1)) (liftedWord U c) (evaluate (realCircuit c)) := by
  induction c with
  | nil =>
    change Represents (railCode (n+1+1)) 1 1
    exact represents_one _
  | cons a w ih =>
    change Represents _ (liftedWord U w * place (railPlacement (realPlacement a)) (U a.gate))
      (evaluate (realCircuit w) * (realApplication a).matrix)
    apply ih.mul
    change Represents _ (place (railPlacement (realPlacement a)) (U a.gate)) (place (realPlacement a) (realGate a.gate))
    apply represents_place_rails
    rw [railCode_three]
    exact hU _

def realWidth (q : QuantumInstance) : ℕ := q.val.width+1+1+1

def liftedCompleteMatrix (q : QuantumInstance) (U : Fin 3 → QubitMatrix 6) :
    QubitMatrix (realWidth q + realWidth q) :=
  liftedWord U (AcceptanceAmplitudeCircuit.completeWord q.property
    (StandardQuantumGateLibrary.asNative q).circuit)

theorem liftedCompleteMatrix_acceptance (q : QuantumInstance) (U : Fin 3 → QubitMatrix 6)
    (hU : ∀ g, Represents sixRailCode (U g) (realGate g)) :
    liftedCompleteMatrix q U (railCode (realWidth q) (realOutput q)) (railCode (realWidth q) (realInput q)) =
      (acceptance q : ℂ) := by
  have h := (represents_iff _ _ _).mp (liftedWord_represents U hU
    (AcceptanceAmplitudeCircuit.completeWord q.property (StandardQuantumGateLibrary.asNative q).circuit))
  exact (h.1 (realOutput q) (realInput q)).trans (realCompleteWord_amplitude q)

end
end AdditiveDichotomyRebuild.NativeRealifiedAcceptance
