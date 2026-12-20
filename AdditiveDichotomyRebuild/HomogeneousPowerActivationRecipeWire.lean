import AdditiveDichotomyRebuild.HomogeneousPowerActivationFreshPlacement

/-! Every local I/X/YZ projection is a finite homogeneous-power recipe. -/
namespace AdditiveDichotomyRebuild.HomogeneousPowerActivation
open GateSemantics PauliNormalForm GlobalCommonDiagonal OneSitePauliAlgebra
noncomputable section

theorem recipe_wireAdX {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (r : FiniteControlRecipe G m A) (i : Fin n) :
    Nonempty (FiniteControlRecipe G m (wireAdX i A)) := by
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have rQ : FiniteControlRecipe G m
      (blockTensor (siteOperator i pauliX) (xPower (m - 1))) :=
    (FiniteControlRecipe.power.place p).cast hp
  have rA := r.place (originalBlockPlacement n (m - 1))
  have rc := rQ.involutionConjugate rA (freshPower_square i)
  exact ⟨(rc.orderedCompress (originalBlockPlacement n (m - 1)) (fun _ => 0)).cast
    (freshPower_conjugation_pin i A (fun _ => 0))⟩

theorem recipe_wireProject {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (r : FiniteControlRecipe G m A) (i : Fin n) (k : Fin 3) :
    Nonempty (FiniteControlRecipe G m (wireProject i k A)) := by
  obtain ⟨rX⟩ := recipe_wireAdX hm r i
  fin_cases k
  · exact ⟨(r.wireProjectI i).cast rfl⟩
  · refine ⟨((FiniteControlRecipe.scale (1 / 2) (r.add rX)).sub
      (r.wireProjectI i)).cast ?_⟩
    simp [wireProject, wireProjectX]
  · refine ⟨(FiniteControlRecipe.scale (1 / 2) (r.sub rX)).cast ?_⟩
    simp [wireProject, wireProjectYZ]

theorem recipe_projectWires {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (r : FiniteControlRecipe G m A)
    (is : List (Fin n)) (k : Fin n → Fin 3) :
    Nonempty (FiniteControlRecipe G m (projectWires is k A)) := by
  induction is with
  | nil => exact ⟨r⟩
  | cons i is ih => exact recipe_wireProject hm ih.some i (k i)

theorem recipe_pauliComponent {G : GateLibrary} {m n : ℕ} (hm : 2 ≤ m)
    {A : QubitMatrix n} (r : FiniteControlRecipe G m A) (k : Fin n → Fin 3) :
    Nonempty (FiniteControlRecipe G m (pauliComponent A k)) := by
  obtain ⟨r'⟩ := recipe_projectWires hm r (List.ofFn (fun i : Fin n => i)) k
  exact ⟨r'.cast (projectAllWires_eq_pauliComponent k A)⟩

theorem recipe_native_X_padded {G : GateLibrary} {m : ℕ} (hm : 2 ≤ m)
    (g : Fin G.size) (i : Fin (G.arity g)) :
    Nonempty (FiniteControlRecipe G m
      (blockTensor (G.matrix g * siteOperator i pauliX * (G.matrix g).conjTranspose)
        (xPower (m - 1)))) := by
  obtain ⟨p,hp⟩ := freshPower_place_of_ge_two i hm
  have rQ : FiniteControlRecipe G m
      (blockTensor (siteOperator i pauliX) (xPower (m - 1))) :=
    (FiniteControlRecipe.power.place p).cast hp
  let a : GateApplication G (G.arity g + (m - 1)) :=
    ⟨g, originalBlockPlacement (G.arity g) (m - 1)⟩
  refine ⟨(rQ.nativeConjugate a).cast ?_⟩
  exact originalBlock_conjugation (G.matrix g) (siteOperator i pauliX) (xPower (m - 1))

end
end AdditiveDichotomyRebuild.HomogeneousPowerActivation
