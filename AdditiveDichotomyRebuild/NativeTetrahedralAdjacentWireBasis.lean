import AdditiveDichotomyRebuild.NativeTetrahedralOddNaturalSupport

/-! The adjacent wire roots give coordinates on the full supported sum-zero
space. The basis works in every characteristic-two width with a first wire. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

noncomputable section

variable {F : Type*} [Field F] [CharP F 2]

private theorem wireRoot_self_zero {I : Type*} [DecidableEq I] (a : I) :
    (wireRoot a a : I → F) = 0 := by
  funext i
  simp only [wireRoot,Pi.add_apply,Pi.zero_apply,CharTwo.add_self_eq_zero]

private theorem wireRoot_add_through {I : Type*} [DecidableEq I] (a b c : I) :
    (wireRoot a b : I → F) + wireRoot b c = wireRoot a c := by
  funext i
  let x : F := (Pi.single a (1 : F) : I → F) i
  let y : F := (Pi.single b (1 : F) : I → F) i
  let z : F := (Pi.single c (1 : F) : I → F) i
  change x + y + (y + z) = x + z
  rw [add_assoc,← add_assoc y y z,CharTwo.add_self_eq_zero,zero_add]

private theorem wireRoot_first_mem_adjacent_span {r : ℕ} (j : Fin (r+1)) :
    (wireRoot 0 j : Fin (r+1) → F) ∈
      Submodule.span F (Set.range fun i : Fin r => wireRoot i.castSucc i.succ) := by
  induction j using Fin.induction with
  | zero =>
    rw [wireRoot_self_zero]
    exact Submodule.zero_mem _
  | succ i hi =>
    have hadj : (wireRoot i.castSucc i.succ : Fin (r+1) → F) ∈
        Submodule.span F (Set.range fun k : Fin r => wireRoot k.castSucc k.succ) :=
      Submodule.subset_span ⟨i,rfl⟩
    have h := Submodule.add_mem _ hi hadj
    rwa [wireRoot_add_through] at h

/-- The adjacent roots span the full supported sum-zero subspace. -/
theorem span_adjacentWireRoots (r : ℕ) :
    Submodule.span F (Set.range fun i : Fin r => (wireRoot i.castSucc i.succ : Fin (r+1) → F)) =
      supportedSumZero (F := F) (I := Fin (r+1)) Finset.univ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact root_mem_supportedSumZero (Finset.mem_univ i.castSucc) (Finset.mem_univ i.succ)
  · rw [supportedSumZero_eq_span_wireRoots (Finset.univ : Finset (Fin (r+1)))
      (Finset.mem_univ (0 : Fin (r+1)))]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact wireRoot_first_mem_adjacent_span j

/-- A standard adjacent root as a vector of the full sum-zero space. -/
def adjacentWireRoot (F : Type*) [Field F] [CharP F 2] {r : ℕ} (i : Fin r) :
    supportedSumZero (F := F) (I := Fin (r+1)) Finset.univ :=
  ⟨wireRoot i.castSucc i.succ,
    root_mem_supportedSumZero (Finset.mem_univ i.castSucc) (Finset.mem_univ i.succ)⟩

@[simp] theorem adjacentWireRoot_val {r : ℕ} (i : Fin r) :
    (adjacentWireRoot F i).val = wireRoot i.castSucc i.succ := rfl

private theorem adjacentWireRoot_top_le_span (F : Type*) [Field F] [CharP F 2] (r : ℕ) :
    ⊤ ≤ Submodule.span F (Set.range fun i : Fin r => adjacentWireRoot F i) := by
  let U := supportedSumZero (F := F) (I := Fin (r+1)) Finset.univ
  let W := Submodule.span F (Set.range fun i : Fin r => adjacentWireRoot F i)
  have hmap : W.map U.subtype = U := by
    dsimp [W]
    rw [Submodule.map_span,← Set.range_comp]
    exact span_adjacentWireRoots (F := F) r
  intro x _
  have hx : x.val ∈ W.map U.subtype := hmap.symm ▸ x.property
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hx
  exact (Subtype.ext he : y = x) ▸ hy

private theorem adjacentWireRoot_card_eq_finrank (F : Type*) [Field F] [CharP F 2] (r : ℕ) :
    Fintype.card (Fin r) =
      Module.finrank F (supportedSumZero (F := F) (I := Fin (r+1)) Finset.univ) := by
  simpa using (supportedSumZero_finrank (F := F) (Finset.univ : Finset (Fin (r+1)))
    (Finset.mem_univ (0 : Fin (r+1)))).symm

/-- The standard adjacent roots, ordered by their initial wire. -/
def adjacentWireBasis (F : Type*) [Field F] [CharP F 2] (r : ℕ) :
    Module.Basis (Fin r) F (supportedSumZero (F := F) (I := Fin (r+1)) Finset.univ) :=
  basisOfTopLeSpanOfCardEqFinrank (adjacentWireRoot F)
    (adjacentWireRoot_top_le_span F r) (adjacentWireRoot_card_eq_finrank F r)

@[simp] theorem adjacentWireBasis_apply (F : Type*) [Field F] [CharP F 2] (r : ℕ) (i : Fin r) :
    adjacentWireBasis F r i = adjacentWireRoot F i := by
  simp [adjacentWireBasis]

@[simp] theorem adjacentWireBasis_val (F : Type*) [Field F] [CharP F 2] (r : ℕ) (i : Fin r) :
    (adjacentWireBasis F r i).val = wireRoot i.castSucc i.succ := by
  simp only [adjacentWireBasis_apply,adjacentWireRoot_val]

end

end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
