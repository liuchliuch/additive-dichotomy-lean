import Mathlib

/-! Exact finite-cardinality control for reducing a uniform finite source
modulo a positive target size. The event bound is derived from explicit
injections between quotient/residue pairs and the source event. -/
namespace AdditiveDichotomyRebuild.BinaryFiniteCoinSampling

def moduloResidue {K N : ℕ} (hN : 0 < N) (x : Fin K) : Fin N :=
  ⟨x.val % N, Nat.mod_lt _ hN⟩

noncomputable def uniformEventCard {N : ℕ} (E : Fin N → Prop) : ℕ := by
  classical
  exact Fintype.card {x : Fin N // E x}

noncomputable def moduloEventCard (K N : ℕ) (hN : 0 < N) (E : Fin N → Prop) : ℕ := by
  classical
  exact Fintype.card {x : Fin K // E (moduloResidue hN x)}

theorem uniformEventCard_le {N : ℕ} (E : Fin N → Prop) : uniformEventCard E ≤ N := by
  classical
  simpa only [uniformEventCard, Fintype.card_fin] using Fintype.card_subtype_le E

/-- Each complete block contributes every residue exactly once; the
possibly incomplete last block contributes each residue at most once.
Both inequalities are proved by explicit injective finite maps. -/
theorem moduloEventCard_bounds (K N : ℕ) (hN : 0 < N) (E : Fin N → Prop) :
    (K / N) * uniformEventCard E ≤ moduloEventCard K N hN E ∧
      moduloEventCard K N hN E ≤ (K / N + 1) * uniformEventCard E := by
  classical
  let lower : (Fin (K / N) × {y : Fin N // E y}) →
      {x : Fin K // E (moduloResidue hN x)} := fun p =>
    ⟨⟨p.1.val * N + p.2.val.val, by
      have hi := p.1.isLt
      have hy := p.2.val.isLt
      have hq := Nat.div_mul_le_self K N
      nlinarith⟩, by
      have he : moduloResidue hN ⟨p.1.val * N + p.2.val.val, by
          have hi := p.1.isLt
          have hy := p.2.val.isLt
          have hq := Nat.div_mul_le_self K N
          nlinarith⟩ = p.2.val := by
        apply Fin.ext
        simp [moduloResidue, Nat.add_mod, Nat.mod_eq_of_lt p.2.val.isLt]
      rw [he]
      exact p.2.property⟩
  have hlower : Function.Injective lower := by
    intro p q h
    have hv : p.1.val * N + p.2.val.val = q.1.val * N + q.2.val.val :=
      congrArg (fun x => x.val.val) h
    have hr : p.2.val.val = q.2.val.val := by
      have hm := congrArg (fun x => x % N) hv
      simpa [Nat.add_mod, Nat.mod_eq_of_lt p.2.val.isLt,
        Nat.mod_eq_of_lt q.2.val.isLt] using hm
    apply Prod.ext
    · apply Fin.ext
      nlinarith
    · exact Subtype.ext (Fin.ext hr)
  let upper : {x : Fin K // E (moduloResidue hN x)} →
      Fin (K / N + 1) × {y : Fin N // E y} := fun x =>
    (⟨x.val.val / N, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.val.isLt))⟩,
      ⟨moduloResidue hN x.val, x.property⟩)
  have hupper : Function.Injective upper := by
    intro x y h
    have hq : x.val.val / N = y.val.val / N := congrArg (fun p => p.1.val) h
    have hr : x.val.val % N = y.val.val % N := congrArg (fun p => p.2.val.val) h
    apply Subtype.ext
    apply Fin.ext
    calc
      x.val.val = x.val.val % N + N * (x.val.val / N) := (Nat.mod_add_div _ _).symm
      _ = y.val.val % N + N * (y.val.val / N) := by rw [hq, hr]
      _ = y.val.val := Nat.mod_add_div _ _
  constructor
  · simpa only [uniformEventCard, moduloEventCard, Fintype.card_prod, Fintype.card_fin]
      using Fintype.card_le_of_injective lower hlower
  · simpa only [uniformEventCard, moduloEventCard, Fintype.card_prod, Fintype.card_fin]
      using Fintype.card_le_of_injective upper hupper

/-- Uniform reduction modulo `N` differs from uniform `Fin N` on every
event by at most `N / K`. This is an actual finite counting theorem, with
no equidistribution or random-source assumption in its proof. -/
theorem modulo_event_error (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (E : Fin N → Prop) :
    |(moduloEventCard K N hN E : ℝ) / K - (uniformEventCard E : ℝ) / N| ≤
      (N : ℝ) / K := by
  have hcounts := moduloEventCard_bounds K N hN E
  have hc := uniformEventCard_le E
  have hlo : K / N * N ≤ K := Nat.div_mul_le_self K N
  have hhi : K ≤ (K / N + 1) * N := by
    have hm := Nat.mod_lt K hN
    have hd := Nat.mod_add_div K N
    nlinarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcr : (uniformEventCard E : ℝ) ≤ N := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ uniformEventCard E := Nat.cast_nonneg _
  have hlor : (K / N : ℕ) * (N : ℝ) ≤ K := by exact_mod_cast hlo
  have hhir : (K : ℝ) ≤ ((K / N : ℕ) + 1) * (N : ℝ) := by exact_mod_cast hhi
  have hCl : (K / N : ℕ) * (uniformEventCard E : ℝ) ≤ moduloEventCard K N hN E := by
    exact_mod_cast hcounts.1
  have hCu : (moduloEventCard K N hN E : ℝ) ≤ ((K / N : ℕ) + 1) * (uniformEventCard E : ℝ) := by
    exact_mod_cast hcounts.2
  have hbound : |(moduloEventCard K N hN E : ℝ) * N - (uniformEventCard E : ℝ) * K| ≤
      (N : ℝ) * N := by
    have hClN := mul_le_mul_of_nonneg_right hCl hNr.le
    have hCuN := mul_le_mul_of_nonneg_right hCu hNr.le
    have hloC := mul_le_mul_of_nonneg_right hlor hc0
    have hhiC := mul_le_mul_of_nonneg_right hhir hc0
    have hcN := mul_le_mul_of_nonneg_right hcr hNr.le
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have he : (moduloEventCard K N hN E : ℝ) / K - (uniformEventCard E : ℝ) / N =
      ((moduloEventCard K N hN E : ℝ) * N - (uniformEventCard E : ℝ) * K) / ((K : ℝ) * N) := by
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hKr hNr)]
  apply (div_le_iff₀ (mul_pos hKr hNr)).mpr
  have he' : ((N : ℝ) / K) * ((K : ℝ) * N) = (N : ℝ) * N := by
    field_simp
  rw [he']
  exact hbound

end AdditiveDichotomyRebuild.BinaryFiniteCoinSampling
