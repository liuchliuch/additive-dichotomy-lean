import AdditiveDichotomyRebuild.StandardQuantumToffoli
import AdditiveDichotomyRebuild.BinaryNativeCircuitTransport

/-! Physical layout for measuring a complete endpoint. Wire zero is
the measured flag, and wire one starts the prefix computation at one.
The two wires at each position carry the data bit and the new prefix
bit. Prefix scratch starts at zero and can remain at the final endpoint:
the comparator is a reversible transformation on the entire register. -/
namespace AdditiveDichotomyRebuild.StandardEndpointCircuitMachine

open GateSemantics ComputationalBitModel MainDichotomySpecification
open StandardQuantumGateLibrary StandardQuantumToffoli
open NativeFreshAncillaComposition (transportCircuit)
noncomputable section

def width (n : ℕ) : ℕ := 2*n+2

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; omega

def flagWire (n : ℕ) : Fin (width n) := ⟨0,width_pos n⟩

def dataWire (n : ℕ) (i : Fin n) : Fin (width n) :=
  ⟨2*i.val+2, by unfold width; omega⟩

def prefixWire (n : ℕ) (i : Fin (n+1)) : Fin (width n) :=
  ⟨2*i.val+1, by unfold width; omega⟩

@[simp] theorem flagWire_val (n : ℕ) : (flagWire n).val = 0 := rfl
@[simp] theorem dataWire_val (n : ℕ) (i : Fin n) : (dataWire n i).val = 2*i.val+2 := rfl
@[simp] theorem prefixWire_val (n : ℕ) (i : Fin (n+1)) : (prefixWire n i).val = 2*i.val+1 := rfl

theorem dataWire_injective (n : ℕ) : Function.Injective (dataWire n) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [dataWire_val] at hv
  exact Fin.ext (by omega)

theorem prefixWire_injective (n : ℕ) : Function.Injective (prefixWire n) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [prefixWire_val] at hv
  exact Fin.ext (by omega)

theorem data_ne_prefix (n : ℕ) (i : Fin n) (j : Fin (n+1)) :
    dataWire n i ≠ prefixWire n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [dataWire_val,prefixWire_val] at hv
  omega

theorem data_ne_flag (n : ℕ) (i : Fin n) : dataWire n i ≠ flagWire n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [dataWire_val,flagWire_val] at hv
  omega

theorem prefix_ne_flag (n : ℕ) (i : Fin (n+1)) : prefixWire n i ≠ flagWire n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [prefixWire_val,flagWire_val] at hv
  omega

def dataPlacement (n : ℕ) : Placement n (width n) :=
  ⟨dataWire n,dataWire_injective n⟩

def prefixPlacement (n : ℕ) (i : Fin n) : Placement 3 (width n) where
  toFun a := ⟨2*i.val+a.val+1, by unfold width; omega⟩
  inj' := by
    intro a b h
    have hv : 2*i.val+a.val+1 = 2*i.val+b.val+1 := congrArg Fin.val h
    exact Fin.ext (by omega)

@[simp] theorem prefixPlacement_zero (n : ℕ) (i : Fin n) :
    prefixPlacement n i 0 = prefixWire n i.castSucc := rfl
@[simp] theorem prefixPlacement_one (n : ℕ) (i : Fin n) :
    prefixPlacement n i 1 = dataWire n i := rfl
@[simp] theorem prefixPlacement_two (n : ℕ) (i : Fin n) :
    prefixPlacement n i 2 = prefixWire n i.succ := by
  apply Fin.ext
  change 2*i.val+2+1 = 2*(i.val+1)+1
  omega

def localCnot : Circuit standardLibrary 2 :=
  [cnotApplication 0 1 (by decide)]

def placedX {N : ℕ} (i : Fin N) : Circuit standardLibrary N :=
  transportCircuit (wirePlacement i) (xWord (0 : Fin 1))

def maskWord {n : ℕ} (selected : Fin n → Bool) : Circuit standardLibrary (width n) :=
  (List.finRange n).flatMap (fun i => if selected i then placedX (dataWire n i) else [])

def prefixTerm (n : ℕ) (i : Fin n) : Circuit standardLibrary (width n) :=
  transportCircuit (prefixPlacement n i) toffoliWord

def prefixWord (n : ℕ) : Circuit standardLibrary (width n) :=
  (List.finRange n).flatMap (prefixTerm n)

def markerWord (n : ℕ) : Circuit standardLibrary (width n) :=
  placedX (prefixWire n 0)

def flagWord (n : ℕ) : Circuit standardLibrary (width n) :=
  transportCircuit (pairPlacement (prefixWire n (Fin.last n)) (flagWire n) (prefix_ne_flag _ _)) localCnot

def compareWord {n : ℕ} (y : Bits n) : Circuit standardLibrary (width n) :=
  maskWord (fun i => decide (y i = 0)) ++ markerWord n ++ prefixWord n ++ flagWord n

def endpointWord {n : ℕ} (x y : Bits n) (c : Circuit standardLibrary n) :
    Circuit standardLibrary (width n) :=
  maskWord (fun i => decide (x i = 1)) ++ transportCircuit (dataPlacement n) c ++ compareWord y

def endpointQuantumInstance (i : Instance (nativeSignature standardLibrary)) : QuantumInstance :=
  ofCircuit
    (endpointWord (PositiveNativeWordInstance.endpoint i.val.2.1 i.property.1)
      (PositiveNativeWordInstance.endpoint i.val.2.2.1 i.property.2.1) i.circuit) (width_pos i.width)

end
end AdditiveDichotomyRebuild.StandardEndpointCircuitMachine
