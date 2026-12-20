import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleTransport
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-! Odd-dimensional simple constituents of binary orthogonal actions. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module NormalInvariantTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- Every odd-dimensional binary simple constituent of degree greater than
one in an orthogonal action is totally singular. -/
theorem odd_simple_invariant_totally_singular
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) {N : Subgroup G}
    {P : Submodule (ZMod 2) V} (hP : IsSimpleInvariant ρ N P)
    (A : QuadraticForm (ZMod 2) V) (hA : ∀ n ∈ N, ∀ x, A (ρ n x) = A x)
    (hodd : Odd (finrank (ZMod 2) P)) (hlarge : 1 < finrank (ZMod 2) P) :
    ∀ x ∈ P, A x = 0 := by
  let q := A.comp P.subtype
  let B : LinearMap.BilinForm (ZMod 2) P := q.polarBilin
  let act (n : G) (hn : n ∈ N) (x : P) : P := ⟨ρ n x.val, hP.1 n hn _ x.property⟩
  have hq (n : G) (hn : n ∈ N) (x : P) : q (act n hn x) = q x := hA n hn x.val
  have hact_add (n : G) (hn : n ∈ N) (x y : P) :
      act n hn (x + y) = act n hn x + act n hn y := Subtype.ext (map_add (ρ n) _ _)
  have hact_inv (n : G) (hn : n ∈ N) (y : P) : act n hn (act n⁻¹ (N.inv_mem hn) y) = y := by
    apply Subtype.ext
    change ρ n (ρ n⁻¹ y.val) = y.val
    rw [map_inv]
    exact (ρ n).apply_symm_apply _
  have hBinv (n : G) (hn : n ∈ N) (x y : P) : B (act n hn x) (act n hn y) = B x y := by
    dsimp only [B]
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, QuadraticMap.polar, ← hact_add n hn x y, hq n hn (x+y),
      hq n hn x, hq n hn y]
  have halt : B.IsAlt := by
    intro x
    change q.polarBilin x x = 0
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
      nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hcases (R : Submodule (ZMod 2) P)
      (hR : ∀ n (hn : n ∈ N) (x : P), x ∈ R → act n hn x ∈ R) : R = ⊥ ∨ R = ⊤ := by
    have hs : IsInvariant ρ N (R.map P.subtype) := by
      rintro n hn _ ⟨x,hx,rfl⟩
      exact ⟨act n hn x,hR n hn x hx,rfl⟩
    have hle : R.map P.subtype ≤ P := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have hinj := Submodule.map_injective_of_injective P.subtype_injective
    rcases hP.2.2 _ hs hle with hb | ht
    · exact Or.inl (hinj (by simpa only [Submodule.map_bot] using hb))
    · exact Or.inr (hinj (by simpa only [Submodule.map_top, Submodule.range_subtype] using ht))
  have hbdom := hcases B.ker fun n hn x hx => by
    apply LinearMap.mem_ker.mpr
    ext y
    rw [LinearMap.zero_apply]
    change B (act n hn x) y = 0
    rw [← hact_inv n hn y, hBinv n hn x (act n⁻¹ (N.inv_mem hn) y)]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) _
  have hB : B = 0 := by
    apply LinearMap.ker_eq_top.mp
    refine hbdom.resolve_left fun hb => ?_
    have hleft : B.SeparatingLeft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr hb
    exact (Nat.not_even_iff_odd.mpr hodd) (LinearMap.BilinForm.IsAlt.even_finrank halt
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hleft))
  let L : P →ₗ[ZMod 2] ZMod 2 :=
    { toFun := q
      map_add' := by
        intro x y
        rw [QuadraticMap.map_add q x y, ← QuadraticMap.polarBilin_apply_apply, ← show B = q.polarBilin from rfl,
          hB, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
      map_smul' := by
        intro c x
        rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl <;> simp }
  have hLker := hcases L.ker fun n hn x hx => by
    apply LinearMap.mem_ker.mpr
    change q (act n hn x) = 0
    rw [hq n hn x]
    exact LinearMap.mem_ker.mp hx
  have hL : L = 0 := by
    apply LinearMap.ker_eq_top.mp
    refine hLker.resolve_left fun hb => ?_
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hb)
    rw [Module.finrank_self] at hdim
    omega
  intro x hx
  exact LinearMap.congr_fun hL ⟨x,hx⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
