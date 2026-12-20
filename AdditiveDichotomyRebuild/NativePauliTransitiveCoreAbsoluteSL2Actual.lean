import AdditiveDichotomyRebuild.NativePauliTransitiveCoreActualSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAbsoluteSL2

/-! No extension-field `SL₂` can itself be the actual prime-width
socle. This uses the actual binary action, with no hypothesis on its index. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
  [Nontrivial V] [FiniteDimensional (ZMod 2) V]
local notation "E" => Module.End (ZMod 2) V

private theorem irreducible_of_full_span (ρ : Representation (ZMod 2) G V)
    (hspan : Submodule.span (ZMod 2) (Set.range ρ) = ⊤) : ρ.IsIrreducible := by
  let : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h => bot_ne_top
    (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) h :
      (⊥ : Submodule (ZMod 2) V) = ⊤)⟩⟩
  refine ⟨?_⟩
  intro S
  by_cases hbot : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · right
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, hx, hx0⟩ := S.toSubmodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hx0
    have hf : φ.smulRight y ∈ Submodule.span (ZMod 2) (Set.range ρ) := by rw [hspan]; trivial
    have hy (f : E) (h : f ∈ Submodule.span (ZMod 2) (Set.range ρ)) : f x ∈ S.toSubmodule := by
      induction h using Submodule.span_induction with
      | mem z hz => obtain ⟨g,rfl⟩ := hz; exact S.apply_mem_toSubmodule g hx
      | zero => exact S.toSubmodule.zero_mem
      | add a b ha hb ia ib => exact S.toSubmodule.add_mem ia ib
      | smul c z hz ih => exact S.toSubmodule.smul_mem c ih
    have h := hy (φ.smulRight y) hf
    change φ x • y ∈ S.toSubmodule at h
    simpa only [hφ,one_smul] using h

private theorem commutes_scalar_of_full_span (ρ : Representation (ZMod 2) G V)
    (hspan : Submodule.span (ZMod 2) (Set.range ρ) = ⊤)
    (f : E) (hf : ∀ g v, f (ρ g v) = ρ g (f v)) :
    ∃ a : ZMod 2, ∀ v, f v = a • v := by
  have hcomm (a : E) (ha : a ∈ Submodule.span (ZMod 2) (Set.range ρ)) (v : V) :
      a (f v) = f (a v) := by
    induction ha using Submodule.span_induction with
    | mem z hz => obtain ⟨g,rfl⟩ := hz; exact (hf g v).symm
    | zero => simp
    | add x y hx hy ix iy => simp only [LinearMap.add_apply, map_add, ix, iy]
    | smul c x hx ix => simp only [LinearMap.smul_apply, map_smul, ix]
  have hcen : f ∈ Subalgebra.center (ZMod 2) E := by
    rw [Subalgebra.mem_center_iff]
    intro a
    exact LinearMap.ext fun v => hcomm a (hspan.symm ▸ Submodule.mem_top) v
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff (ZMod 2)).mp hcen
  exact ⟨a, LinearMap.congr_fun ha⟩

/-- In the actual binary representation, a subgroup with full operator
span cannot be `SL₂(2^s)` in odd prime half-dimension. -/
theorem no_SL2_of_binary_full_span (ρ : Representation (ZMod 2) G V)
    (hspan : Submodule.span (ZMod 2) (Set.range ρ) = ⊤) (hnt : ∃ g, ρ g ≠ 1)
    {F : Type*} [Field F] [Fintype F] {s d : ℕ}
    (hs : 1 ≤ s) (hF : Fintype.card F = 2^s)
    (hp : d.Prime) (hd : 2 < d) (hdim : finrank (ZMod 2) V = 2*d)
    (e : G ≃* SL(2,F)) : False := by
  let τ := ρ.comp e.symm.toMonoidHom
  have he : Set.range τ = Set.range ρ := by
    ext a
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨e.symm g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨e g, by simp [τ]⟩
  have ht : Submodule.span (ZMod 2) (Set.range τ) = ⊤ := he.symm ▸ hspan
  obtain ⟨x,hx⟩ := hnt
  have htnt : ∃ g, τ g ≠ 1 := ⟨e x, by simpa [τ] using hx⟩
  let : Finite V := Module.finite_of_finite (ZMod 2)
  exact no_absolute_SL2_at_odd_prime_half_dimension hs hF hp hd hdim τ
    (irreducible_of_full_span τ ht) htnt (commutes_scalar_of_full_span τ ht)

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- Exclude `SL₂(2^s)` as the actual minimal normal subgroup of the prime
unitary Pauli quotient, without a supplied index bound. -/
theorem actualPauli_no_minimal_normal_SL2
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∀ (A : Subgroup U), A.Normal → A ≠ ⊥ →
      (∀ B : Subgroup U, B.Normal → B ≤ A → B = ⊥ ∨ B = A) →
      ∀ (F : Type*) [Field F] [Fintype F] {j : ℕ}, 1 ≤ j → Fintype.card F = 2^j →
        (A ≃* SL(2,F)) → False := by
  intro U A hA hAne hAmin F _ _ j hj hF e
  obtain ⟨N, hn, hne, hpN, hmin, huniq, hspan, hfaith⟩ :=
    actualPauli_prime_socle s L hN hperm hp hd hm
  have hAN : A = N := huniq A hA hAne hAmin
  subst A
  have hdim := physical_label_dimension s
  let : Nontrivial (Additive P) := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let ρ : Representation (ZMod 2) N (Additive P) :=
    ((Units.coeHom (Module.End (ZMod 2) (Additive P))).comp U.subtype).comp N.subtype
  have hnt : ∃ g, ρ g ≠ 1 := by
    obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    refine ⟨x, fun he => hx ?_⟩
    exact Subtype.ext (Subtype.ext (Units.ext he))
  exact no_SL2_of_binary_full_span ρ hspan hnt hj hF hp (by omega) hdim e

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
