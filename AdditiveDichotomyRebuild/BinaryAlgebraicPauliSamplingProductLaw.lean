import AdditiveDichotomyRebuild.BinaryAlgebraicPauliSamplingLaw

/-! Physical grouping of the three Bernoulli outputs for every original
wire, and the exact squared Pauli-coordinate product law. -/
namespace AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
open GateSemantics CommonUnaryFrame NativeFrameTowerTransport ComputationalBitModel
open PauliSamplingCoordinates BinaryProductBernoulliSampler DyadicSamplingApproximation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem pi_map {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (p : Fin n → FiniteLaw α) (f : Fin n → α → β) :
    (FiniteLaw.pi p).map (fun xs i => f i (xs i)) =
      FiniteLaw.pi (fun i => (p i).map (f i)) := by
  apply FiniteLaw.ext
  intro ys
  simp only [FiniteLaw.map_mass,FiniteLaw.pi]
  change (∑ xs : Fin n → α, if ys = (fun i => f i (xs i)) then ∏ i, (p i).mass (xs i) else 0) =
    ∏ i, ∑ x, if ys i = f i x then (p i).mass x else 0
  rw [← sum_pi_product]
  apply Finset.sum_congr rfl
  intro xs _
  by_cases h : ∀ i, ys i = f i (xs i)
  · rw [ite_eq_left (funext h)]
    simp only [h,ite_true]
  · have hn : ys ≠ (fun i => f i (xs i)) := fun he => h (congrFun he)
    rw [ite_eq_right hn]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

def parameterPairEquiv : Bit × Fin 3 ≃ Fin 6 := finProdFinEquiv

def probabilityTable (V : UnaryFrame) (hV : AlgebraicFrame V) : List FixedProbability :=
  List.ofFn (fun k : Fin 6 => parameter V hV (parameterPairEquiv.symm k).1 (parameterPairEquiv.symm k).2)

def tableIndex (b : Bit) (j : Fin 3) : Fin 6 := parameterPairEquiv (b,j)

@[simp] theorem probabilityTable_get (V : UnaryFrame) (hV : AlgebraicFrame V)
    (b : Bit) (j : Fin 3) :
    (probabilityTable V hV).get (tableIndex b j) = parameter V hV b j := by
  simp only [probabilityTable,List.get_ofFn,tableIndex]
  simp only [Fin.cast_eq_self,Equiv.symm_apply_apply]

def parameterIndices (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ} (x : Bits n) :
    Fin (n*3) → Fin (probabilityTable V hV).length :=
  fun k => tableIndex (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

def labelProjection (n : ℕ) (bits : Fin (n*3) → Bool) : Label n :=
  fun i => treeLabel (blockEquiv n 3 bits i)

theorem grouped_pi (n : ℕ) (p : Fin n → Fin 3 → FiniteLaw Bool) :
    (FiniteLaw.pi (fun k : Fin (n*3) => p (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).map
      (blockEquiv n 3) = FiniteLaw.pi (fun i => FiniteLaw.pi (p i)) := by
  apply FiniteLaw.ext
  intro xs
  rw [FiniteLaw.map_equiv_mass]
  change (∏ k : Fin (n*3), (p (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).mass
      ((blockEquiv n 3).symm xs k)) = ∏ i, ∏ j, (p i j).mass (xs i j)
  have hi (i : Fin n) (j : Fin 3) :
      (blockEquiv n 3).symm xs (finProdFinEquiv (i,j)) = xs i j := by
    change xs (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
    simp only [Equiv.symm_apply_apply]
  have hh := (finProdFinEquiv : Fin n × Fin 3 ≃ Fin (n*3)).prod_comp
    (fun k => (p (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).mass
      ((blockEquiv n 3).symm xs k))
  simpa only [Equiv.symm_apply_apply,hi,Fintype.prod_prod_type] using hh.symm

theorem law_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : FiniteLaw α) (f : α → β) (g : β → γ) : (p.map f).map g = p.map (fun x => g (f x)) := by
  apply FiniteLaw.ext
  intro z
  simp only [FiniteLaw.map_mass]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have he (b : β) : (if z = g b then if b = f a then p.mass a else 0 else 0) =
      if b = f a then (if z = g (f a) then p.mass a else 0) else 0 := by
    by_cases h : b = f a <;> simp [h]
  simp_rw [he]
  simp

def endpointLaw (V : UnaryFrame) {n : ℕ} (x : Bits n) : FiniteLaw (Label n) :=
  FiniteLaw.pi (fun i => pauliLaw V (x i))

theorem endpointLaw_mass (V : UnaryFrame) {n : ℕ} (x : Bits n) (p : Label n) :
    (endpointLaw V x).mass p = ‖endpointCoordinates V x p‖^2 := by
  rw [endpointCoordinates_mass_product]
  rfl

theorem projected_table_product (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) :
    (FiniteLaw.pi (fun k : Fin (n*3) =>
      bernoulliLaw ((probabilityTable V hV).get (parameterIndices V hV x k)))).map
        (labelProjection n) = endpointLaw V x := by
  have hp : (fun k : Fin (n*3) =>
      bernoulliLaw ((probabilityTable V hV).get (parameterIndices V hV x k))) =
      (fun k => bernoulliLaw (parameter V hV (x (finProdFinEquiv.symm k).1)
        (finProdFinEquiv.symm k).2)) := by
    funext k
    rw [parameterIndices,probabilityTable_get]
  rw [hp]
  have hgroup := grouped_pi n (fun i j => bernoulliLaw (parameter V hV (x i) j))
  have hm := congrArg (fun law => law.map (fun xs : Fin n → (Fin 3 → Bool) =>
    fun i => treeLabel (xs i))) hgroup
  have hmap := pi_map n (fun i => FiniteLaw.pi (fun j => bernoulliLaw (parameter V hV (x i) j)))
    (fun _ => treeLabel)
  rw [hmap] at hm
  rw [law_map_comp] at hm
  change _ = FiniteLaw.pi (fun i => treeLaw V hV (x i)) at hm
  simp_rw [treeLaw_eq_pauliLaw] at hm
  exact hm

def canonicalLabels (V : UnaryFrame) (hV : AlgebraicFrame V) {n : ℕ}
    (x : Bits n) (clock : Binary) (seed : Seed ((n*3)*(clock.length+1))) : Label n :=
  labelProjection n (canonicalTableOutput (probabilityTable V hV) clock (n*3)
    (parameterIndices V hV x) seed)

theorem canonicalLabels_tv_le (V : UnaryFrame) (hV : AlgebraicFrame V)
    {n : ℕ} (x : Bits n) (clock : Binary) :
    (outputLaw ((n*3)*(clock.length+1)) (canonicalLabels V hV x clock)).tv (endpointLaw V x) ≤
      3*(n:ℝ)*(2:ℝ)^(-(clock.length:ℤ)) := by
  have hh := canonicalTableOutput_tv_le (probabilityTable V hV) clock (n*3)
    (parameterIndices V hV x)
  have hm := FiniteLaw.tv_map_le
    (outputLaw ((n*3)*(clock.length+1)) (canonicalTableOutput (probabilityTable V hV) clock (n*3)
      (parameterIndices V hV x)))
    (FiniteLaw.pi (fun k => bernoulliLaw ((probabilityTable V hV).get (parameterIndices V hV x k))))
    (labelProjection n)
  rw [projected_table_product] at hm
  unfold canonicalLabels
  rw [BinaryMonomialMixtureSampler.outputLaw_postprocess]
  have hbound := hm.trans hh
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (n:ℝ) 3] using hbound

end
end AdditiveDichotomyRebuild.BinaryAlgebraicPauliSampling
