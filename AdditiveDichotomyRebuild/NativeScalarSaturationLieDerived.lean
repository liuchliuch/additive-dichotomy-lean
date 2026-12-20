import AdditiveDichotomyRebuild.NativeScalarSaturationLieBrackets

/-! The scalar-saturated and original native flow Lie algebras have exactly
the same derived matrices. Perfectness is proved by the positive trace form. -/
namespace AdditiveDichotomyRebuild.NativeScalarSaturationLie
open GateSemantics ProjectiveTower NativeCompactFlowWitness
open ClosedMatrixIdentityComponent ClosedMatrixFlowLie PositiveInvariantLieDecomposition
open scoped Matrix.Norms.L2Operator
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The derived ideal viewed as actual ambient matrices, retaining no
subtype bookkeeping in the comparison. -/
def ambientDerived (L : LieSubalgebra ℝ Mat) : Submodule ℝ Mat :=
  (derived L).toSubmodule.map L.incl.toLinearMap

theorem ambient_bracket_mem (L : LieSubalgebra ℝ Mat) {X Y : Mat}
    (hX : X ∈ L) (hY : Y ∈ L) : X * Y - Y * X ∈ ambientDerived L := by
  exact ⟨⁅(⟨X,hX⟩ : L), (⟨Y,hY⟩ : L)⁆, bracket_mem_derived _ _, rfl⟩

theorem ambientDerived_mono {L M : LieSubalgebra ℝ Mat} (hLM : L ≤ M) :
    ambientDerived L ≤ ambientDerived M := by
  rintro X ⟨x, hx, rfl⟩
  rw [derived_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨a,b⟩, rfl⟩ := hx
      exact ambient_bracket_mem M (hLM a.property) (hLM b.property)
  | zero => exact (ambientDerived M).zero_mem
  | add x y _ _ hx hy => exact (ambientDerived M).add_mem hx hy
  | smul c x _ hx => exact (ambientDerived M).smul_mem c hx

/-- If all brackets of a larger skew matrix algebra already lie in a smaller
one, every matrix in the larger derived ideal belongs to the smaller algebra. -/
theorem derived_values_mem_of_brackets {L M : LieSubalgebra ℝ Mat}
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ M)
    (x : L) (hx : x ∈ derived L) : (x : Mat) ∈ M := by
  change x ∈ (derived L).toSubmodule at hx
  rw [derived_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨a,b⟩, rfl⟩ := hx
      exact hbr _ a.property _ b.property
  | zero => exact M.zero_mem
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul c x _ hx => exact M.smul_mem c hx

/-- Positive-definite invariant trace geometry makes the larger derived ideal
perfect. Hence inclusion of its bracket generators upgrades to equality of
the two actual ambient derived spaces. -/
theorem ambientDerived_eq_of_brackets {L M : LieSubalgebra ℝ Mat}
    (hML : M ≤ L) (hskew : ∀ X ∈ L, X.conjTranspose = -X)
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ M) :
    ambientDerived L = ambientDerived M := by
  apply le_antisymm _ (ambientDerived_mono hML)
  rintro X ⟨x, hx, rfl⟩
  have hall (d : derived L) : ((d : L) : Mat) ∈ ambientDerived M := by
    have hd : d ∈ Submodule.span ℝ
        (Set.range (fun p : derived L × derived L => ⁅p.1,p.2⁆)) := by
      rw [SkewHermitianLieDecomposition.derived_perfect_span L hskew]
      trivial
    induction hd using Submodule.span_induction with
    | mem d hd =>
        obtain ⟨⟨a,b⟩, rfl⟩ := hd
        exact ambient_bracket_mem M
          (derived_values_mem_of_brackets hbr a.val a.property)
          (derived_values_mem_of_brackets hbr b.val b.property)
    | zero => exact (ambientDerived M).zero_mem
    | add x y _ _ hx hy => exact (ambientDerived M).add_mem hx hy
    | smul c x _ hx => exact (ambientDerived M).smul_mem c hx
  exact hall ⟨x,hx⟩

theorem ambientDerived_eq_bot_iff (L : LieSubalgebra ℝ Mat) :
    ambientDerived L = ⊥ ↔ derived L = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    intro x hx
    have hm : (x : Mat) ∈ ambientDerived L := ⟨x,hx,rfl⟩
    rw [h, Submodule.mem_bot] at hm
    have hx0 : x = 0 := Subtype.ext hm
    simpa only [hx0] using (⊥ : LieIdeal ℝ L).zero_mem
  · intro h
    unfold ambientDerived
    rw [h]
    exact Submodule.map_bot _

end Algebra

/-- Exact removal of all ambient scalar saturation from the derived matrix
space. In particular, no radial or phase direction survives this endpoint. -/
theorem saturated_native_ambientDerived_eq (G : GateLibrary) (n : ℕ) :
    ambientDerived (nativeFlowLieAlgebra G n) =
      ambientDerived (actualNativeFlowLieAlgebra G n) := by
  apply ambientDerived_eq_of_brackets (actualNativeFlowLieAlgebra_le_saturated G n)
  · intro X hX
    exact ((mem_nativeFlowLieAlgebra G n X).mp hX).1
  · intro X hX Y hY
    exact saturated_bracket_mem_actual_native hX hY

/-- A nonzero derived direction obtained through scalar saturation really
survives in the original native closure's derived Lie algebra. -/
theorem actual_native_derived_ne_bot_of_saturated (G : GateLibrary) (n : ℕ)
    (h : derived (nativeFlowLieAlgebra G n) ≠ ⊥) :
    derived (actualNativeFlowLieAlgebra G n) ≠ ⊥ := by
  intro hn
  apply h
  apply (ambientDerived_eq_bot_iff _).mp
  rw [saturated_native_ambientDerived_eq]
  exact (ambientDerived_eq_bot_iff _).mpr hn

/-- Pointwise form for transport into the actual native commutator subgroup. -/
theorem saturated_derived_exists_native_derived (G : GateLibrary) (n : ℕ)
    (X : nativeFlowLieAlgebra G n) (hX : X ∈ derived (nativeFlowLieAlgebra G n)) :
    ∃ Y : actualNativeFlowLieAlgebra G n,
      Y ∈ derived (actualNativeFlowLieAlgebra G n) ∧
      (Y : QubitMatrix n) = (X : QubitMatrix n) := by
  have hm : (X : QubitMatrix n) ∈ ambientDerived (nativeFlowLieAlgebra G n) := ⟨X,hX,rfl⟩
  rw [saturated_native_ambientDerived_eq] at hm
  exact hm

end
end AdditiveDichotomyRebuild.NativeScalarSaturationLie
