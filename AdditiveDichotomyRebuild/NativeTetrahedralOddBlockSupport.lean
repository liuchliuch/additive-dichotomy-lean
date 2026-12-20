import AdditiveDichotomyRebuild.NativeTetrahedralOddNaturalSupport

/-! Once a natural subspace is stable under the internal swaps, their
action is either trivial or detects the full coordinate sum-zero block. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

variable {F I : Type*} [Field F] [CharP F 2] [Fintype I] [DecidableEq I]

omit [CharP F 2] [Fintype I] in
private theorem wireRoot_swap_tail (a b j : I) (hab : a ≠ b) (haj : a ≠ j) :
    (fun l => (wireRoot a b : I → F) (Equiv.swap b j l)) = wireRoot a j := by
  funext l
  have ha : Equiv.swap b j a = a := Equiv.swap_apply_of_ne_of_ne hab haj
  have hleft : Equiv.swap b j l = a ↔ l = a := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, ha]
  have hright : Equiv.swap b j l = b ↔ l = j := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  simp [wireRoot, Pi.single_apply, hleft, hright]

/-- The actual natural subspace of an odd block is the supported
sum-zero module if the internal swaps preserve it, its dimension agrees,
and one swap acts nontrivially. -/
theorem eq_supportedSumZero_of_internal_swap_action (S : Finset I)
    (U : Submodule F (I → F)) (hdim : Module.finrank F U = S.card - 1)
    (hStable : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ U, (fun l => x (Equiv.swap a b l)) ∈ U)
    (hNontrivial : ∃ a ∈ S, ∃ b ∈ S, ∃ x ∈ U, (fun l => x (Equiv.swap a b l)) ≠ x) :
    U = supportedSumZero S := by
  obtain ⟨a,ha,b,hb,x,hx,hchange⟩ := hNontrivial
  have hab : a ≠ b := by
    rintro rfl
    exact hchange (by simp)
  have hmove : x a + x b ≠ 0 := by
    intro hzero
    apply hchange
    rw [wireSwap_root_formula hab, hzero, zero_smul, add_zero]
  have habRoot : (wireRoot a b : I → F) ∈ U :=
    wireRoot_mem_of_swap_stable hab U hx (hStable a ha b hb x hx) hmove
  apply eq_supportedSumZero_of_internal_roots S ha U hdim
  intro j hj
  obtain ⟨hja,hjS⟩ := Finset.mem_erase.mp hj
  have h := hStable b hb j hjS (wireRoot a b) habRoot
  rwa [wireRoot_swap_tail a b j hab hja.symm] at h

end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
