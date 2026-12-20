import CFSG.LieType.SpecialLinear.ExteriorModel.WeightDim
import CFSG.HardMathSupport.Meierfrankenfeld.PSUScalar.CaseAnalysis
import CFSG.LieType.Universal.Unitary.BinaryModel.FixedLine

/-! Actual dimension bounds for the one-digit binary exterior model used
by CFSG's unitary Curtis parameterization.  The bounds are obtained from
CFSG's proved Weyl-orbit counts and actual model weight-space independence.
-/
namespace AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
open Module
open CFSG.LieType.SpecialLinear.ExteriorModel
open CFSG.HardMathSupport.Meierfrankenfeld.PSUScalar
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

/-- In one binary digit the actual weight-orbit product is the single
nontrivial digit's orbit size. -/
theorem single_digit_orbit_le_finrank (ε : Fin 1 → Finset (Fin n)) (hne : ε 0 ≠ ∅) :
    orbitSize (ε 0) ≤ finrank k (BModel k ε) := by
  classical
  have hactive : Finset.univ.filter (fun r : Fin 1 => ε r ≠ ∅) = {0} := by
    ext r
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp [hne]
  simpa only [hactive, Finset.prod_singleton] using prod_orbitSize_le_finrank (k := k) ε

/-- Every nonempty normalized digit has actual model dimension at least n. -/
theorem single_digit_finrank_ge_n (hn : 5 ≤ n) (ε : Fin 1 → Finset (Fin n))
    (h0 : (⟨0, by omega⟩ : Fin n) ∉ ε 0) (hne : ε 0 ≠ ∅) :
    n ≤ finrank k (BModel k ε) :=
  (n_le_orbitSize (by omega) h0 hne).trans (single_digit_orbit_le_finrank ε hne)

/-- Away from the natural and dual digits the actual model dimension is at
least the second binomial coefficient. -/
theorem single_digit_finrank_ge_choose_two (hn : 5 ≤ n) (ε : Fin 1 → Finset (Fin n))
    (h0 : (⟨0, by omega⟩ : Fin n) ∉ ε 0) (hne : ε 0 ≠ ∅)
    (hleft : ε 0 ≠ {(⟨1, by omega⟩ : Fin n)})
    (hright : ε 0 ≠ {(⟨n - 1, by omega⟩ : Fin n)}) :
    n.choose 2 ≤ finrank k (BModel k ε) :=
  (choose_two_le_orbitSize_of_nonnatural hn h0 hne (not_or.mpr ⟨hleft, hright⟩)).trans
    (single_digit_orbit_le_finrank ε hne)

/-- Below the second binomial coefficient the actual digit is empty,
natural, or dual; the alternatives are literal finite-set equalities. -/
theorem single_digit_cases_of_finrank_lt_choose_two (hn : 5 ≤ n)
    (ε : Fin 1 → Finset (Fin n)) (h0 : (⟨0, by omega⟩ : Fin n) ∉ ε 0)
    (hd : finrank k (BModel k ε) < n.choose 2) :
    ε 0 = ∅ ∨ ε 0 = {(⟨1, by omega⟩ : Fin n)} ∨
      ε 0 = {(⟨n - 1, by omega⟩ : Fin n)} := by
  classical
  by_cases he : ε 0 = ∅
  · exact Or.inl he
  by_cases hl : ε 0 = {(⟨1, by omega⟩ : Fin n)}
  · exact Or.inr (Or.inl hl)
  by_cases hr : ε 0 = {(⟨n - 1, by omega⟩ : Fin n)}
  · exact Or.inr (Or.inr hr)
  exact False.elim ((not_lt_of_ge
    (single_digit_finrank_ge_choose_two hn ε h0 he hl hr)) hd)

omit [CharP k 2] in
/-- For an empty digit every exterior degree is zero, so the literal
matrix family on the tensor exterior space is the identity. -/
theorem single_empty_digit_matrix (ε : Fin 1 → Finset (Fin n)) (he : ε 0 = ∅)
    (H : Fin 1 → Matrix (Fin n) (Fin n) k) : bMat ε H = 1 := by
  classical
  have hminor (A : Matrix (Fin n) (Fin n) k) {m : ℕ} (hm : m = 0)
      (s t : Set.powersetCard (Fin n) m) : minor A s t = 1 := by
    subst m
    have hs : s = (⟨∅, by simp⟩ : Set.powersetCard (Fin n) 0) :=
      Subtype.ext (Finset.card_eq_zero.mp s.property)
    have ht : t = (⟨∅, by simp⟩ : Set.powersetCard (Fin n) 0) :=
      Subtype.ext (Finset.card_eq_zero.mp t.property)
    rw [hs, ht, minor, Matrix.det_fin_zero]
  have hd (p : Fin 1 × Fin n) : bdeg ε p = 0 := by
    simp only [bdeg, Subsingleton.elim p.1 (0 : Fin 1), he, Finset.notMem_empty, ite_false]
  calc
    bMat ε H = bMat ε (fun _ => (1 : Matrix (Fin n) (Fin n) k)) := by
      ext s t
      change (∏ p : Fin 1 × Fin n, minor (H p.1) (s p) (t p)) =
        ∏ p : Fin 1 × Fin n, minor (1 : Matrix (Fin n) (Fin n) k) (s p) (t p)
      apply Finset.prod_congr rfl
      intro p _
      rw [hminor _ (hd p), hminor _ (hd p)]
    _ = 1 := bMat_one ε

/-- The empty digit gives the literal trivial action on the actual CFSG
unitary model, rather than an extra action-triviality assumption. -/
theorem single_empty_digit_action {F : Type} [Field F] [Finite F] [CharP F 2]
    (ε : Fin 1 → Finset (Fin n)) (he : ε 0 = ∅) (φ₀ : F →+* k)
    (g : CFSG.LieType.Universal.Unitary.SU
      (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) n) (x : BModel k ε) :
    CFSG.LieType.Universal.Unitary.suRep φ₀ n ε g x = x := by
  change bRep ε (CFSG.LieType.Universal.Unitary.suTwist φ₀ 1 n g) x = x
  induction x using Submodule.Quotient.induction_on with
  | _ w =>
    rw [bRep_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (bMat ε (fun r =>
      (CFSG.LieType.Universal.Unitary.suTwist φ₀ 1 n g r : Matrix (Fin n) (Fin n) k))) *ᵥ
        (w : BIdx ε → k) = (w : BIdx ε → k)
    rw [single_empty_digit_matrix ε he, Matrix.one_mulVec]

end
end AdditiveDichotomyRebuild.NativeCFSGUnitaryModularDegrees
