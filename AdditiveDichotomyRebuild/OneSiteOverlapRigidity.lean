import AdditiveDichotomyRebuild.GlobalCommonDiagonal

/-!
# Rigidity of one-site overlaps

For a family of Hermitian operators, suppose every physical one-site
overlap commutes up to sign. In a common unary frame either all operators
are diagonal or each is a real multiple of a Pauli tensor. Unitarity
reduces the multiples to signs, and exact commutation of all overlaps
gives a common diagonal frame. The overlap equations are hypotheses.
-/

namespace AdditiveDichotomyRebuild.OneSiteOverlapRigidity

open GateSemantics OneSiteCoefficientExtraction PortLocalAxisGeometry
open LocalPauliLineClassification PortTensorFactorization
open CommonUnaryFrame GlobalCommonDiagonal

/-- One actual unary frame, outside the quantifier over all family members,
their widths, ports and matrix entries. -/
def HasCommonDiagonalFrame {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) : Prop :=
  ∃ V : UnaryFrame, ∀ t, IsDiagonal (inFrame V (T t))

/-- The fixed physical representatives are I,Z,X,-Y. In particular the
third representative retains the exact sign of i P Q. Coefficients are
real, not arbitrary complex phases. -/
def HasCommonPauliTensorFrame {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) : Prop :=
  ∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
    inFrame V (T t) = (c : ℂ) •
      tensorFactors (fun i => standardLineGenerator (label i))

def HasCommonSignedPauliTensorFrame {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t)) : Prop :=
  ∃ V : UnaryFrame, ∀ t, ∃ label : Fin (width t) → LineLabel, ∃ c : ℝ,
    (c = 1 ∨ c = -1) ∧ inFrame V (T t) = (c : ℂ) •
      tensorFactors (fun i => standardLineGenerator (label i))

/-- Actual one-site signed overlaps imply the complete geometric
alternative. The operator index type is arbitrary; only each width is
finite. Independent-tail expansions, local axes, the noncommuting pair,
global tensor factors and the common frame are all derived internally.
The argument even permits zero members, a stronger domain than the source. -/
theorem one_site_overlap_rigidity {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    HasCommonDiagonalFrame width T ∨ HasCommonPauliTensorFrame width T := by
  exact actual_family_common_frame_rigidity width T hT hoverlap

/-- For actual Hermitian unitaries, the global coefficient is a sign. No
nonzero or positive-width premise is needed in addition to unitarity. -/
theorem one_site_overlap_rigidity_unitary {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hTH : ∀ t, TailHermitian (T t)) (hTU : ∀ t, IsUnitary (T t))
    (hoverlap : ∀ t u, PhysicalOverlapSigned (T t) (T u)) :
    HasCommonDiagonalFrame width T ∨ HasCommonSignedPauliTensorFrame width T := by
  exact actual_unitary_family_common_frame_rigidity width T hTH hTU hoverlap

/-- The all-commuting assertion of the source selects the diagonal branch,
rather than merely leaving a disjunction with the tensor branch. -/
theorem one_site_commuting_overlap_rigidity {ι : Type*} (width : ι → ℕ)
    (T : (t : ι) → QubitMatrix (width t))
    (hT : ∀ t, TailHermitian (T t))
    (hoverlap : ∀ t u, PhysicalOverlapCommutes (T t) (T u)) :
    HasCommonDiagonalFrame width T :=
  actual_family_commuting_common_diagonal width T hT hoverlap

end AdditiveDichotomyRebuild.OneSiteOverlapRigidity
