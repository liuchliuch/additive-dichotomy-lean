import AdditiveDichotomyRebuild.ComputationalAxisRecipes
import AdditiveDichotomyRebuild.SeededControlCalculus
import AdditiveDichotomyRebuild.SeededUnaryGeneration

namespace AdditiveDichotomyRebuild.ComputationalAxisControl
open GateSemantics OneSitePauliAlgebra GlobalCommonDiagonal
open ComputationalSlicing TransverseControlReduction PauliSamplingCoordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : GateLibrary} {s : ℕ} {S : QubitMatrix s}

/-- A supplied computational axis removes the only homogeneous exception
in transverse reduction, using one actual local bracket and port exchange. -/
theorem transverse_with_Z_hopping {n : ℕ} (hn : 2 ≤ n) {A : QubitMatrix n}
    (hT : IsTransverse A) (hH : A.conjTranspose=A) (hA : A≠0)
    (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ))
    (rA : SeededControlRecipe G S A) :
    Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have he : n=k+2 := by omega
  clear hk
  subst n
  rcases transverse_alternatives hT hH hA with h | h
  · obtain ⟨c,P,hc,hP,he⟩ := h
    let B := hermitianBracket (siteOperator (0:Fin (k+2)) pauliZ) A
    have hh := homogeneous_Z_bracket_nonsimple (n:=k) c hc P hP
    rw [← he] at hh
    change IsTransverse B ∧ B.conjTranspose=B ∧
      ¬ IsSimpleRealTensor (realXYCoefficient (B+exchangePorts B 0 1)) at hh
    have rP : SeededControlRecipe G S (siteOperator (0:Fin (k+2)) pauliZ) :=
      (recipe_siteZ rZ 0).cast (siteOperator_pauliZ 0).symm
    have rB : SeededControlRecipe G S B := rP.bracket rA
    have hsum : IsTransverse (B+exchangePorts B 0 1) :=
      add_transverse hh.1 (exchangePorts_transverse hh.1 0 1)
    have hsumH : (B+exchangePorts B 0 1).conjTranspose=B+exchangePorts B 0 1 := by
      simp only [Matrix.conjTranspose_add,hh.2.1,exchangePorts_hermitian hh.2.1]
    exact ⟨(rB.exchangeAdd 0 1).ofTransverse
      (nonsimple_transverse_recipe hsum hsumH hh.2.2 TransverseMatrixRecipe.initial)⟩
  · exact ⟨rA.ofTransverse h⟩

/-- The Z branch starts at the actual native library and terminates with a
second noncommuting unary matrix or hopping. No support, slice, native gate,
or transverse classification witness is provided as a premise. -/
theorem computational_axis_recipe_alternatives (hm : ¬ SatisfiesMonomialCondition G)
    (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ)) :
    (∃ P : GateSemantics.UnaryMatrix, P.conjTranspose=P ∧ pauliZ*P≠P*pauliZ ∧
      Nonempty (SeededControlRecipe G S (unaryQubitMatrix P))) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  obtain ⟨g,i,j,hA,hH,hD⟩ := native_nonzero_dephasing G hm
  let A := zOdd j (G.matrix g * siteOperator i pauliZ * (G.matrix g).conjTranspose)
  have rA : SeededControlRecipe G S A := recipe_zOdd rZ (recipe_native_siteZ rZ g i) j
  rcases zero_diagonal_slicing hA hH hD with h | h
  · obtain ⟨i',z,a,b,hne,hh,he⟩ := h
    exact Or.inl ⟨unarySlice A i' z,hh,equatorial_noncommuting hne a b he,
      ⟨recipe_unarySlice rA i' z⟩⟩
  · obtain ⟨c,t,z,ht,hne,hh,htrans⟩ := h
    have rB := (rA.sub (SeededControlRecipe.scale c (SeededControlRecipe.identity _))).compress t z
    exact Or.inr (transverse_with_Z_hopping ht htrans hh hne rZ rB)

/-- Closing the unary alternative by the proved finite noncommuting-unary
construction gives all Hermitian one-qubit matrices or the hopping control. -/
theorem computational_axis_full_unary_or_hopping (hm : ¬ SatisfiesMonomialCondition G)
    (rZ : SeededControlRecipe G S (unaryQubitMatrix pauliZ)) :
    (∀ C : QubitMatrix 1, C.conjTranspose=C → Nonempty (SeededControlRecipe G S C)) ∨
      Nonempty (SeededControlRecipe G S DualRailHopping.hopping) := by
  rcases computational_axis_recipe_alternatives hm rZ with h | h
  · obtain ⟨P,hP,hcomm,⟨rP⟩⟩ := h
    left
    intro C hC
    have hZH : (unaryQubitMatrix pauliZ).conjTranspose=unaryQubitMatrix pauliZ := by
      ext y x
      change star (pauliZ (x 0) (y 0)) = pauliZ (y 0) (x 0)
      generalize x 0 = a
      generalize y 0 = b
      fin_cases a <;> fin_cases b <;> simp [pauliZ]
    have hPH : (unaryQubitMatrix P).conjTranspose=unaryQubitMatrix P := by
      exact congrArg (fun M : GateSemantics.UnaryMatrix => unaryQubitMatrix M) hP
    have hcomm' : unaryQubitMatrix pauliZ * unaryQubitMatrix P ≠
        unaryQubitMatrix P * unaryQubitMatrix pauliZ := by
      intro he
      apply hcomm
      apply NoncommutingUnaryNativeControl.unaryMatrixEquiv.injective
      have hZ : NoncommutingUnaryNativeControl.unaryMatrixEquiv.toRingEquiv pauliZ =
          unaryQubitMatrix pauliZ := by ext y x; rfl
      have hP' : NoncommutingUnaryNativeControl.unaryMatrixEquiv.toRingEquiv P =
          unaryQubitMatrix P := by ext y x; rfl
      simpa only [map_mul,hZ,hP'] using he
    exact ⟨SeededControlRecipe.noncommuting_unary_generate hZH hPH hcomm' rZ rP C hC⟩
  · exact Or.inr h

/-- The initial resource is exactly computational Z; all remaining
resources in the conclusion are constructed from it and the original library. -/
theorem computational_Z_classification (G : GateLibrary) :
    SatisfiesMonomialCondition G ∨
    (∀ C : QubitMatrix 1, C.conjTranspose=C →
      Nonempty (SeededControlRecipe G (unaryQubitMatrix pauliZ) C)) ∨
    Nonempty (SeededControlRecipe G (unaryQubitMatrix pauliZ) DualRailHopping.hopping) := by
  classical
  by_cases hm : SatisfiesMonomialCondition G
  · exact Or.inl hm
  · exact Or.inr (computational_axis_full_unary_or_hopping hm SeededControlRecipe.seed)

end
end AdditiveDichotomyRebuild.ComputationalAxisControl
