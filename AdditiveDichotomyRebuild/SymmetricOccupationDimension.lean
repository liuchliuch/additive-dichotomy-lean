import AdditiveDichotomyRebuild.SymmetricCoherentSpanning

/-! # Exact dimension of the actual symmetric word sector

An explicit pullback from functions on multisets of size n realizes the
permutation-fixed tensor subspace. The inverse evaluates at a chosen word
representative whose existence is proved from actual finite multisets.
-/
namespace AdditiveDichotomyRebuild.SymmetricOccupationDimension
open CoherentExcitationDecay CoherentSphereResolution CoherentSphereMonomials
open PolynomialExcitationRecurrence PolynomialAnnihilationBridge SymmetricCoherentSpanning
open scoped BigOperators
noncomputable section
set_option autoImplicit false
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The actual multiset of letters in an ordered word. -/
def wordSym {n : ℕ} (w : Fin n → α) : Sym α n :=
  ⟨Finset.univ.val.map w, by simp⟩

@[simp] theorem wordSym_count {n : ℕ} (w : Fin n → α) (a : α) :
    (wordSym w : Multiset α).count a = wordOccupation w a := by
  change (Finset.univ.val.map w).count a = _
  rw [Multiset.count_map]
  simp only [wordOccupation, Finset.card, Finset.filter_val, eq_comm]

theorem wordSym_eq_iff {n : ℕ} (u v : Fin n → α) :
    wordSym u = wordSym v ↔ wordOccupation u = wordOccupation v := by
  constructor
  · intro h
    funext a
    simpa using congrArg (fun s : Sym α n => (s : Multiset α).count a) h
  · intro h
    apply Sym.ext
    apply Multiset.ext.mpr
    intro a
    simpa using congrFun h a

/-- Every finite multiset has an actual ordered-word representative. -/
theorem wordSym_surjective (n : ℕ) : Function.Surjective (wordSym (α := α) (n := n)) := by
  intro s
  let m : Multiset α := s.val
  have hc : Fintype.card (Fin n) = Fintype.card m := by
    rw [Fintype.card_fin, Multiset.card_coe]
    exact s.property.symm
  let e : Fin n ≃ m := Fintype.equivOfCardEq hc
  refine ⟨fun i => ((e i : m) : α), ?_⟩
  apply Sym.ext
  change Finset.univ.val.map ((fun x : m => (x : α)) ∘ e) = m
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv e, Multiset.map_univ_coe]

/-- Word permutations preserve the exact multiset label. -/
theorem wordSym_permute {n : ℕ} (w : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    wordSym (w ∘ τ) = wordSym w := by
  apply Sym.ext
  change Finset.univ.val.map (w ∘ τ) = Finset.univ.val.map w
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv τ]

def representative (n : ℕ) : Sym α n → Fin n → α :=
  Function.surjInv (wordSym_surjective (α := α) n)

@[simp] theorem wordSym_representative (n : ℕ) (s : Sym α n) :
    wordSym (representative n s) = s := Function.surjInv_eq _ s

/-- Explicit occupation-coordinate realization of the existing symmetric sector. -/
def occupationEquiv (n : ℕ) : (Sym α n → ℂ) ≃ₗ[ℂ] symmetricSector (α := α) n where
  toFun f := ⟨WithLp.toLp 2 (fun w => f (wordSym w)), by
    intro τ w
    change f (wordSym (w ∘ τ)) = f (wordSym w)
    rw [wordSym_permute]⟩
  invFun x s := x.val (representative n s)
  left_inv f := by funext s; simp
  right_inv x := by
    apply Subtype.ext
    ext w
    change x.val (representative n (wordSym w)) = x.val w
    apply symmetric_eq_of_wordOccupation_eq x.val x.property
    apply (wordSym_eq_iff _ _).mp
    exact wordSym_representative n _
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; rfl

/-- Exact finite dimension of the actual permutation-symmetric Hilbert sector. -/
theorem finrank_symmetricSector (n : ℕ) :
    Module.finrank ℂ (symmetricSector (α := α) n) =
      (Fintype.card α + n - 1).choose n := by
  rw [← (occupationEquiv (α := α) n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym.card_sym_eq_choose]

/-- The exact sector dimension equals the source's literal binomial D_n. -/
theorem finrank_symmetricSector_eq_dimension [Nonempty α] (n : ℕ) :
    Module.finrank ℂ (symmetricSector (α := α) n) = symmetricDimension (α := α) n := by
  rw [finrank_symmetricSector, symmetricDimension]
  rw [Nat.add_comm (Fintype.card α) n]
  apply Nat.choose_symm_of_eq_add
  have hp := Fintype.card_pos (α := α)
  omega

end
end AdditiveDichotomyRebuild.SymmetricOccupationDimension
