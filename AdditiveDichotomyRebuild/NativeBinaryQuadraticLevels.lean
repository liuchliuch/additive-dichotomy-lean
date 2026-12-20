import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.Arf
import AdditiveDichotomyRebuild.NativeCharacteristicPCore

/-! The two level sizes for the standard binary quadratic spaces from
the finite Pauli branch. The Arf character sum is reused from CFSG. -/
namespace AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels

open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def singular (Q : QuadraticForm (ZMod 2) V) : Finset V :=
  (Finset.univ.filter fun v => Q v = 0).erase 0

def nonsingular (Q : QuadraticForm (ZMod 2) V) : Finset V :=
  Finset.univ.filter fun v => Q v ≠ 0

/-- For dimension 2(k+1), the deleted zero level and the nonsingular
level have the sizes used by the Pauli quotient orbit profile. -/
theorem level_cardinalities {ε : Bool} {k : ℕ} {Q : QuadraticForm (ZMod 2) V}
    (h : IsStdSpace ε Q (k+1)) :
    ((singular Q).card : ℤ) = 2^(2*k+1) + (if ε then 2^k else -2^k)-1 ∧
      ((nonsingular Q).card : ℤ) = 2^(2*k+1) - (if ε then 2^k else -2^k) := by
  classical
  let zeros := Finset.univ.filter (fun v => Q v = 0)
  have h0 : 0 ∈ zeros := by simp [zeros]
  have hpos : 1 ≤ zeros.card := Finset.card_pos.mpr ⟨0,h0⟩
  have hsing : ((singular Q).card : ℤ) = (zeros.card : ℤ)-1 := by
    change (((zeros.erase 0).card : ℕ) : ℤ) = _
    rw [Finset.card_erase_of_mem h0, Nat.cast_sub hpos, Nat.cast_one]
  have htotal : (Fintype.card V : ℤ) = 2 * 2^(2*k+1) := by
    have hdim := finrank_of_isStdSpace_arf h (fun _ => Nat.succ_pos _)
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    have hd : Fintype.card V = 2^(2*(k+1)) := by simpa [hdim] using hcard
    rw [hd,Nat.cast_pow,Nat.cast_ofNat, show 2*(k+1) = 2*k+1+1 by omega, pow_succ,mul_comm]
  have hcount : (zeros.card : ℤ) + ((nonsingular Q).card : ℤ) = Fintype.card V := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun v => Q v = 0))
  have hcs := cs_of_isStdSpace h (fun _ => Nat.succ_pos _)
  rw [cs_eq_two_mul_card_sub, htotal, pow_succ] at hcs
  change 2*(zeros.card:ℤ)-2*2^(2*k+1) = _ at hcs
  rw [htotal] at hcount
  rw [hsing]
  cases ε <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hcs ⊢ <;> omega

end

section Spanning

open QuadraticMap
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]

/-- Each nonzero quadratic level spans. If an annihilating functional
existed, the form would be constant on one affine hyperplane. Its
direction space would then be totally isotropic of codimension one. -/
theorem span_nonzero_level {Q : QuadraticForm (ZMod 2) W} (hQ : PolarNondeg Q)
    (hd : 2 < Module.finrank (ZMod 2) W) (e : ZMod 2) :
    Submodule.span (ZMod 2) {v : W | Q v = e ∧ v ≠ 0} = ⊤ := by
  classical
  let P := Submodule.span (ZMod 2) {v : W | Q v = e ∧ v ≠ 0}
  by_contra hp
  obtain ⟨f,hf,hP⟩ := P.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hp)
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hv1 := (zero_or_one_zmod (f v)).resolve_left hv
  have he (x : W) (hx : f x = 1) : Q x ≠ e := by
    intro hqx
    have hn : x ≠ 0 := by
      intro h
      simp [h] at hx
    have hm : x ∈ P := Submodule.subset_span ⟨hqx,hn⟩
    have hh := (LinearMap.mem_ker.mp (hP hm) : f x = 0)
    rw [hx] at hh
    exact one_ne_zero hh
  have hsame (x : W) (hx : f x = 1) : Q x = Q v :=
    (show ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b by decide) _ _ _
      (he x hx) (he v hv1)
  let B := polarBilin Q
  have hiso (x y : W) (hx : f x = 0) (hy : f y = 0) : B x y = 0 := by
    have hx1 : f (v+x) = 1 := by simp [hv1,hx]
    have hy1 : f (v+y) = 1 := by simp [hv1,hy]
    have hxy1 : f (v+x+y) = 1 := by simp [hv1,hx,hy]
    have hc : B (v+x) y = B v y := by
      simp only [B,polarBilin_apply_apply,polar,hsame _ hx1,hsame _ hy1,hsame _ hxy1]
    have h := add_left_cancel (show B v y+B x y = B v y+0 by
      rw [← LinearMap.add_apply, ← map_add, hc,add_zero])
    exact h
  let g : f.ker →ₗ[ZMod 2] ZMod 2 := (B.flip v).comp f.ker.subtype
  have hginj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (g.ker.eq_bot_iff).mpr
    intro x hx
    apply Subtype.ext
    apply hQ.1
    intro y
    have hx0 : B x.val v = 0 := LinearMap.mem_ker.mp hx
    have hxy : f (y - f y • v) = 0 := by simp [hv1]
    have h := hiso x.val (y - f y • v) x.property hxy
    simpa only [map_sub,map_smul,hx0,smul_zero,sub_zero] using h
  have hker : Module.finrank (ZMod 2) f.ker ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hginj
  have hrange : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    simpa using (Submodule.finrank_le (LinearMap.range f))
  have hdim := f.finrank_range_add_finrank_ker
  omega

/-- An action transitive on each nonzero level has no proper nonzero
invariant linear subspace in the original binary label module. -/
theorem invariant_eq_bot_or_top {Q : QuadraticForm (ZMod 2) W} (hQ : PolarNondeg Q)
    (hd : 2 < Module.finrank (ZMod 2) W) {G : Type*} [Group G]
    (ρ : Representation (ZMod 2) G W)
    (htrans : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q x = Q y → ∃ g, ρ g x = y)
    (S : Submodule (ZMod 2) W)
    (hstable : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · obtain ⟨x,hx,hx0⟩ := S.ne_bot_iff.mp hbot
    have H : Submodule.span (ZMod 2) {y : W | Q y = Q x ∧ y ≠ 0} ≤ S := by
      apply Submodule.span_le.mpr
      rintro y ⟨hy,hy0⟩
      obtain ⟨g,hg⟩ := htrans x y hx0 hy0 hy.symm
      exact hg ▸ hstable g x hx
    rw [span_nonzero_level hQ hd] at H
    exact Or.inr (top_unique H)

theorem irreducible_of_level_transitive {Q : QuadraticForm (ZMod 2) W} (hQ : PolarNondeg Q)
    (hd : 2 < Module.finrank (ZMod 2) W) {G : Type*} [Group G]
    (ρ : Representation (ZMod 2) G W)
    (htrans : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q x = Q y → ∃ g, ρ g x = y) :
    Representation.IsIrreducible ρ := by
  let : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) W)
  let : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥,⊤,fun h => bot_ne_top
    (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) h :
      (⊥ : Submodule (ZMod 2) W) = ⊤)⟩⟩
  refine ⟨?_⟩
  intro S
  rcases invariant_eq_bot_or_top hQ hd ρ htrans S.toSubmodule
      (fun g _ hx => S.apply_mem_toSubmodule g hx) with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- The characteristic two-core follows from the actual transitivity
and a faithful quotient action, using fixed points in characteristic two. -/
theorem eq_twoCore_of_level_transitive {Q : QuadraticForm (ZMod 2) W} (hQ : PolarNondeg Q)
    (hd : 2 < Module.finrank (ZMod 2) W) {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : IsPGroup 2 N)
    (ρ : Representation (ZMod 2) (G ⧸ N) W) (hfaith : Function.Injective ρ)
    (htrans : ∀ x y : W, x ≠ 0 → y ≠ 0 → Q x = Q y → ∃ g, ρ g x = y) :
    N = NativeCharacteristicPCore.pCore 2 G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite W := Module.finite_of_finite (ZMod 2)
  let : Representation.IsIrreducible ρ := irreducible_of_level_transitive hQ hd ρ htrans
  exact NativeCharacteristicPCore.normal_p_subgroup_eq_pCore_of_quotient N hN ρ hfaith

end Spanning
end AdditiveDichotomyRebuild.NativeBinaryQuadraticLevels
