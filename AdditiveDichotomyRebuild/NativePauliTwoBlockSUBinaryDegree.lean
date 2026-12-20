import AdditiveDichotomyRebuild.NativePauliTwoBlockSUScalarDescent
import AdditiveDichotomyRebuild.NativePauliTwoBlockSUTraceWitness

/-! The binary single-factor degree for the actual four-element-field
special unitary group. A small absolute simple factor has a nonbinary
trace at the fixed three-element, whereas a scalar-extended binary module
has binary trace at every element. -/
namespace AdditiveDichotomyRebuild.NativePauliTwoBlockSUBinaryDegree

open Representation
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open NativeCFSGUnitaryModularDegrees
open NativePauliTwoBlockSUTraceWitness NativePauliTwoBlockSUScalarDescent
open scoped TensorProduct Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Binary := ZMod 2
abbrev BinaryClosure := AlgebraicClosure Binary

private theorem some_displacement_of_ne_one {k G V : Type} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {g : G} (h : ρ g ≠ 1) :
    ∃ v, ρ g v ≠ v := by
  by_contra h0
  push Not at h0
  exact h (LinearMap.ext h0)

theorem choose_two_ge_mul_width {n k : ℕ} (h : 2*k ≤ n-1) :
    k*n ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  calc
    k*n*2 = n*(2*k) := by ring
    _ ≤ n*(n-1) := Nat.mul_le_mul_left n h

private theorem trace_eq_matrix_of_intertwines {k V ι : Type} [Field k] [AddCommGroup V]
    [Module k V] [Fintype ι] [DecidableEq ι] (f : Module.End k V)
    (E : V ≃ₗ[k] (ι → k)) (M : Matrix ι ι k)
    (h : ∀ v, E (f v) = M *ᵥ E v) :
    LinearMap.trace k V f = Matrix.trace M := by
  have he : E.conj f = M.toLin' := by
    apply LinearMap.ext
    intro v
    change E (f (E.symm v)) = M *ᵥ v
    rw [h, E.apply_symm_apply]
  rw [← LinearMap.trace_conj' f E, he, Matrix.trace_toLin'_eq]

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

abbrev suNatural (g : StandardSU F n) := SUExtras.mat (unitaryInvolution F 2 1) n g

/-- The cube-one detector is nonidentity since the trace of identity
is a natural scalar, hence fixed by squaring. -/
theorem detector_ne_one {g : StandardSU F n}
    (hg : (Matrix.trace (suNatural g))^2 ≠ Matrix.trace (suNatural g)) : g ≠ 1 := by
  intro h
  subst g
  apply hg
  rw [show suNatural (1 : StandardSU F n) = 1 from map_one _, Matrix.trace_one]
  exact map_natCast (frobenius F 2) _

theorem ne_one_at_detector {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [IsSimpleGroup (StandardSU F n)] (ρ : Representation k (StandardSU F n) V)
    {g : StandardSU F n} (hg : g ≠ 1)
    (hnt : ∃ a v, ρ a v ≠ v) : ρ g ≠ 1 := by
  intro h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hbot | htop
  · apply hg
    exact Subgroup.mem_bot.mp (hbot ▸ (show g ∈ ρ.ker from h))
  · obtain ⟨a,v,hv⟩ := hnt
    apply hv
    rw [(MonoidHom.ker_eq_top_iff).mp htop]
    rfl

theorem simple_su_lower_bound {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    (hF : Nat.card F = 4) (hn : 5 ≤ n) (g : StandardSU F n) :
    SimpleActionLowerBound (K := k) g n := by
  intro U _ _ _ ρ _ h
  obtain ⟨v,hv⟩ := some_displacement_of_ne_one h
  exact algClosed_irreducible_finrank_ge_n hF hn ρ ⟨g,v,hv⟩

/-- Below the second-binomial threshold the already verified CFSG
classification gives the natural or dual trace at the actual detector. -/
theorem simple_su_trace_not_fixed {k U : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (hF : Nat.card F = 4) (hn : 5 ≤ n) (g : StandardSU F n)
    (h₁ : (Matrix.trace (suNatural g))^2 ≠ Matrix.trace (suNatural g))
    (h₂ : (Matrix.trace (suNatural g⁻¹))^2 ≠ Matrix.trace (suNatural g⁻¹))
    (ρ : Representation k (StandardSU F n) U) [IsIrreducible ρ]
    (h : ρ g ≠ 1) (hd : Module.finrank k U < n.choose 2) :
    (LinearMap.trace k U (ρ g))^2 ≠ LinearMap.trace k U (ρ g) := by
  classical
  obtain ⟨v,hv⟩ := some_displacement_of_ne_one h
  obtain ⟨φ, he | he⟩ := algClosed_low_dimension_natural_or_dual hF hn ρ ⟨g,v,hv⟩ hd
  · obtain ⟨E,hE⟩ := he
    rw [trace_eq_matrix_of_intertwines (ρ g) E _ (hE g),
      ← AddMonoidHom.map_trace φ, ← map_pow]
    exact fun e => h₁ (φ.injective e)
  · obtain ⟨E,hE⟩ := he
    rw [trace_eq_matrix_of_intertwines (ρ g) E _ (hE g),
      Matrix.trace_transpose, su_matrix_map_inv, ← AddMonoidHom.map_trace φ, ← map_pow]
    exact fun e => h₂ (φ.injective e)

section BaseChange
variable {G V : Type} [Group G] [AddCommGroup V] [Module Binary V]

def extendBinary (ρ : Representation Binary G V) :
    Representation BinaryClosure G (BinaryClosure ⊗[Binary] V) :=
  (Module.End.baseChangeHom Binary BinaryClosure V).toMonoidHom.comp ρ

theorem extendBinary_ne_one (ρ : Representation Binary G V) (g : G) (hg : ρ g ≠ 1) :
    extendBinary ρ g ≠ 1 := by
  intro h
  apply hg
  have hh : (ρ g).baseChange BinaryClosure = (1 : Module.End Binary V).baseChange BinaryClosure :=
    h.trans (LinearMap.baseChange_one (A := BinaryClosure) Binary V).symm
  exact LinearMap.baseChangeHom_injective (R := Binary) (S := BinaryClosure) (M := V) (N := V) hh

theorem extendBinary_trace_fixed [FiniteDimensional Binary V]
    (ρ : Representation Binary G V) (g : G) :
    (LinearMap.trace BinaryClosure (BinaryClosure ⊗[Binary] V) (extendBinary ρ g))^2 =
      LinearMap.trace BinaryClosure (BinaryClosure ⊗[Binary] V) (extendBinary ρ g) := by
  change (LinearMap.trace BinaryClosure (BinaryClosure ⊗[Binary] V)
        ((ρ g).baseChange BinaryClosure))^2 =
      LinearMap.trace BinaryClosure (BinaryClosure ⊗[Binary] V) ((ρ g).baseChange BinaryClosure)
  rw [LinearMap.trace_baseChange, ← map_pow]
  congr 1
  generalize LinearMap.trace Binary V (ρ g) = x
  fin_cases x <;> decide

end BaseChange

/-- Every nontrivial binary module of the actual simple special unitary
core has dimension at least twice its natural width. -/
theorem binary_su_finrank_ge_twice
    [IsSimpleGroup (StandardSU F n)] (hF : Nat.card F = 4) (hn : 5 ≤ n)
    {V : Type} [AddCommGroup V] [Module Binary V] [FiniteDimensional Binary V]
    (ρ : Representation Binary (StandardSU F n) V) (hnt : ∃ g v, ρ g v ≠ v) :
    2*n ≤ Module.finrank Binary V := by
  by_contra! hd
  obtain ⟨g,hcube,h₁,h₂⟩ := exists_su_trace_witness_inverse hF
    (le_trans (by decide : 3 ≤ 5) hn)
  have hg := ne_one_at_detector ρ (detector_ne_one h₁) hnt
  have hσ := extendBinary_ne_one ρ g hg
  have hdim : Module.finrank BinaryClosure (BinaryClosure ⊗[Binary] V) < 2*n := by
    rwa [Module.finrank_baseChange]
  have hsimple : SimpleActionTraceObstruction (K := BinaryClosure) g n := by
    intro U _ _ _ τ _ hτ hτdim
    exact simple_su_trace_not_fixed hF hn g h₁ h₂ τ hτ
      (hτdim.trans_le (choose_two_ge_mul_width (k := 2) (by omega)))
  exact (trace_square_ne_of_small g hcube n (simple_su_lower_bound hF hn g) hsimple hσ hdim)
    (extendBinary_trace_fixed ρ g)

end
end AdditiveDichotomyRebuild.NativePauliTwoBlockSUBinaryDegree
