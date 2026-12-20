import AdditiveDichotomyRebuild.SeededControlCalculus

/-! Exact complete computational pinning to two ordered physical ports. -/
namespace AdditiveDichotomyRebuild.FullUnaryPauliPin

open GateSemantics HomogeneousPowerActivation PauliSamplingCoordinates
open scoped BigOperators
noncomputable section

def twoPorts {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Placement 2 n where
  toFun := ![i, j]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all

@[simp] theorem twoPorts_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoPorts i j hij 0 = i := rfl

@[simp] theorem twoPorts_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoPorts i j hij 1 = j := rfl

/-- Every discarded factor is evaluated at the actual endpoint 0,0.
The hypothesis is a literal entry equality, not a normalization condition. -/
theorem orderedCompression_tensor_pair {n : ℕ} (p : Placement 2 n)
    (F : Fin n → UnaryMatrix)
    (hF : ∀ w, w ∉ Set.range p → F w 0 0 = 1) :
    orderedCompression p (fun _ => 0) (tensor F) =
      DualRailHopping.pair (F (p 0)) (F (p 1)) := by
  classical
  ext y x
  let f : Fin n → ℂ := fun w =>
    F w (fillPlacement p (fun _ => 0) y w) (fillPlacement p (fun _ => 0) x w)
  change (∏ w, f w) = _
  calc
    (∏ w, f w) = ∏ w ∈ Finset.univ.image p, f w := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro w _ hw
      have hn : w ∉ Set.range p := by
        simpa using hw
      have hy := fillPlacement_agreeOff p (fun _ => 0) y w hn
      have hx := fillPlacement_agreeOff p (fun _ => 0) x w hn
      simpa only [f, hy, hx] using hF w hn
    _ = ∏ a : Fin 2, f (p a) := Finset.prod_image p.injective.injOn
    _ = ∏ a : Fin 2, F (p a) (y a) (x a) := by
      apply Finset.prod_congr rfl
      intro a _
      have hy := congrFun (restrict_fillPlacement p (fun _ => 0) y) a
      have hx := congrFun (restrict_fillPlacement p (fun _ => 0) x) a
      exact congrArg₂ (F (p a)) hy hx
    _ = _ := by simp [DualRailHopping.pair, tensor, Fin.prod_univ_succ]

/-- Ordered port exchange on the literal two-site tensor. -/
theorem swap_pair (A B : UnaryMatrix) :
    place (Equiv.swap (0 : Fin 2) 1).toEmbedding (DualRailHopping.pair A B) =
      DualRailHopping.pair B A := by
  ext y x
  rw [NativeFreshAncillaComposition.place_equiv_apply]
  simp [DualRailHopping.pair, tensor, Fin.prod_univ_succ, restrict, mul_comm]

end
end AdditiveDichotomyRebuild.FullUnaryPauliPin
