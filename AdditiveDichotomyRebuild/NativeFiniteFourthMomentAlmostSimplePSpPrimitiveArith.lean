import Mathlib.Tactic

/-! Arithmetic of the full trace for a primitive point character and
its incompatibility with the unsigned symplectic point traces. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

private theorem primitive_two_ne_zero_mod {p : ℕ} (hp : 7 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hp₂ := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)
  have := Nat.le_of_dvd (by decide : 0 < 2) hp₂
  omega

/-- The full point trace at fourth moment two forces the dimension
to be prime to the defining prime. -/
theorem psp_primitive_moment_two_not_dvd {p a d : ℕ}
    (hp : 7 ≤ p) (ha : 2 ≤ a)
    (h : (d : ℂ)^2-1 = (((p : ℂ)^a)^2-1)/((p : ℂ)-1)) :
    ¬ p ∣ d := by
  intro hd
  have hpC : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  have hC := (eq_div_iff hpC).mp h
  have hZ : ((d : ℤ)^2-1)*((p : ℤ)-1) = ((p : ℤ)^a)^2-1 := by
    exact_mod_cast hC
  have hm := congrArg (fun z : ℤ => (z : ZMod p)) hZ
  push_cast at hm
  have hd0 : (d : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [hd0,ZMod.natCast_self,zero_pow (by omega : a ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,neg_mul_neg,one_mul] at hm
  apply primitive_two_ne_zero_mod hp
  linear_combination hm

/-- The full point trace on the negative form constituent likewise
forces the dimension to be prime to the defining prime. -/
theorem psp_primitive_moment_three_not_dvd {p a d : ℕ} {s : ℤ}
    (hp : 7 ≤ p) (ha : 2 ≤ a)
    (h : (d : ℂ)*((d : ℂ)-(s : ℂ))/2 = (((p : ℂ)^a)^2-1)/((p : ℂ)-1)) :
    ¬ p ∣ d := by
  intro hd
  have hpC : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  have hC := (eq_div_iff hpC).mp h
  have hZ : (d : ℤ)*((d : ℤ)-s)*((p : ℤ)-1) = 2*(((p : ℤ)^a)^2-1) := by
    exact_mod_cast (show (d : ℂ)*((d : ℂ)-(s : ℂ))*((p : ℂ)-1) =
      2*(((p : ℂ)^a)^2-1) by linear_combination 2*hC)
  have hm := congrArg (fun z : ℤ => (z : ZMod p)) hZ
  push_cast at hm
  have hd0 : (d : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [hd0,ZMod.natCast_self,zero_pow (by omega : a ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,zero_mul] at hm
  apply primitive_two_ne_zero_mod hp
  linear_combination hm

private theorem primitive_point_count_bounds {p a : ℕ} (hp : 7 ≤ p) (ha : 2 ≤ a) :
    let q := (p : ℚ)^a
    let N := (q^2-1)/((p : ℚ)-1)
    1<q ∧ 3*q+1<N ∧ N<q*(q-1)/2 := by
  dsimp only
  let q := (p : ℚ)^a
  change 1<q ∧ 3*q+1<(q^2-1)/((p : ℚ)-1) ∧
    (q^2-1)/((p : ℚ)-1)<q*(q-1)/2
  have hpQ : (7 : ℚ) ≤ p := by exact_mod_cast hp
  have hqSq : (p : ℚ)^2 ≤ q := by
    change (p : ℚ)^2 ≤ (p : ℚ)^a
    exact_mod_cast Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ a by omega)
  have hq4 : 4*(p : ℚ) ≤ q := by
    have h := mul_nonneg (show (0 : ℚ) ≤ p by positivity) (show 0 ≤ (p : ℚ)-4 by linarith)
    nlinarith only [h,hqSq]
  have hq : 1 < q := by linarith only [hq4,hpQ]
  have hden : 0 < (p : ℚ)-1 := by linarith only [hpQ]
  refine ⟨hq,?_,?_⟩
  · have hN : 4*q < (q^2-1)/((p : ℚ)-1) := by
      rw [lt_div_iff₀ hden]
      have h := mul_nonneg (sub_nonneg.mpr hq4) (show 0 ≤ q by linarith)
      nlinarith only [h,hq]
    linarith only [hN,hq]
  · rw [div_lt_iff₀ hden]
    have h₁ : 0 ≤ q*(q-1)/2*((p : ℚ)-7) := by
      apply mul_nonneg
      · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      · linarith only [hpQ]
    have h₂ : 0 < (2*q-1)*(q-1) := mul_pos (by linarith) (by linarith)
    nlinarith only [h₁,h₂]

private theorem primitive_unsigned_trace_rat {p a : ℕ} (D : ℚ)
    (h : let q := (p : ℂ)^a
         let N := (q^2-1)/((p : ℂ)-1)
         (D : ℂ)=N-1 ∨ 2*(D : ℂ)=N-1+q ∨ 2*(D : ℂ)=N-1-q) :
    let q := (p : ℚ)^a
    let N := (q^2-1)/((p : ℚ)-1)
    D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q := by
  dsimp only at h ⊢
  rcases h with h|h|h
  · left
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  · right; left
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  · right; right
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h

/-- At fourth moment two, the full primitive trace is incompatible
with all unsigned point traces. -/
theorem psp_primitive_moment_two_trace_clash {p a d : ℕ}
    (hp : 7 ≤ p) (ha : 2 ≤ a) :
    let q := (p : ℂ)^a
    let N := (q^2-1)/((p : ℂ)-1)
    let D := (d : ℂ)^2-1
    D=N → (D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q) → False := by
  dsimp only
  intro h hU
  let q := (p : ℚ)^a
  let N := (q^2-1)/((p : ℚ)-1)
  let D := (d : ℚ)^2-1
  have h' : D=N := by
    apply Rat.cast_injective (α := ℂ)
    push_cast [D,N,q]
    exact h
  have hU' : D=N-1 ∨ 2*D=N-1+q ∨ 2*D=N-1-q := by
    apply primitive_unsigned_trace_rat D
    dsimp only
    simpa only [D,Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] using hU
  obtain ⟨hq,hN,_⟩ : 1<q ∧ 3*q+1<N ∧ N<q*(q-1)/2 :=
    primitive_point_count_bounds hp ha
  rcases hU' with hu|hu|hu <;> linarith only [h',hu,hq,hN]

/-- At fourth moment three, the full primitive trace on the negative
form constituent is incompatible with all unsigned traces on the positive
traceless form constituent. -/
theorem psp_primitive_moment_three_trace_clash {p a d : ℕ} {s : ℤ}
    (hp : 7 ≤ p) (ha : 2 ≤ a) (hd : 3 ≤ d) (hs : s=1 ∨ s=-1) :
    let q := (p : ℂ)^a
    let N := (q^2-1)/((p : ℂ)-1)
    let Dm := (d : ℂ)*((d : ℂ)-(s : ℂ))/2
    let Dp := (d : ℂ)*((d : ℂ)+(s : ℂ))/2-1
    Dm=N → (Dp=N-1 ∨ 2*Dp=N-1+q ∨ 2*Dp=N-1-q) → False := by
  dsimp only
  intro hm hU
  let q := (p : ℚ)^a
  let N := (q^2-1)/((p : ℚ)-1)
  let Dm := (d : ℚ)*((d : ℚ)-(s : ℚ))/2
  let Dp := (d : ℚ)*((d : ℚ)+(s : ℚ))/2-1
  have hm' : Dm=N := by
    apply Rat.cast_injective (α := ℂ)
    push_cast [Dm,N,q]
    exact hm
  have hU' : Dp=N-1 ∨ 2*Dp=N-1+q ∨ 2*Dp=N-1-q := by
    apply primitive_unsigned_trace_rat Dp
    dsimp only
    simpa only [Dp,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_one] using hU
  obtain ⟨hq,hN,hupper⟩ : 1<q ∧ 3*q+1<N ∧ N<q*(q-1)/2 :=
    primitive_point_count_bounds hp ha
  have hdQ : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hsQ : (s : ℚ) ≤ 1 := by rcases hs with rfl|rfl <;> norm_num
  have hdq : (d : ℚ) < q := by
    by_contra! h
    have hle : q*(q-1) ≤ (d : ℚ)*((d : ℚ)-(s : ℚ)) :=
      mul_le_mul h (by linarith only [h,hsQ]) (by linarith only [hq]) (by positivity)
    change (d : ℚ)*((d : ℚ)-(s : ℚ))/2=N at hm'
    linarith only [hm',hle,hupper]
  have hdiff : Dp-Dm=(s : ℚ)*(d : ℚ)-1 := by dsimp [Dp,Dm]; ring
  rcases hs with rfl|rfl <;> norm_num at hdiff <;>
    rcases hU' with hu|hu|hu <;> linarith only [hm',hu,hdiff,hq,hN,hdq,hdQ]

theorem psp_odd_field_weight_multiplicity_lt {p f m : ℕ} (hp : 3 ≤ p) (hf : 1 ≤ f)
    (hm : m ≤ f) : m+1 < p^f := by
  have he : f+1 ≤ 2^f := Nat.succ_le_of_lt Nat.lt_two_pow_self
  exact lt_of_le_of_lt ((Nat.succ_le_succ hm).trans he)
    (Nat.pow_lt_pow_left (by omega) (by omega : f ≠ 0))

/-- The actual weighted trace prevents divisibility by the whole field
order at fourth moment two. -/
theorem psp_odd_field_moment_two_not_dvd {q a d m : ℕ}
    (hq : 7 ≤ q) (ha : 2 ≤ a) (hm : m+1 < q)
    (h : (d : ℂ)^2-1 = (m : ℂ)*(((q : ℂ)^a)^2-1)/((q : ℂ)-1)) :
    ¬ q ∣ d := by
  intro hd
  have hqC : (q : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hC := (eq_div_iff hqC).mp h
  have hZ : ((d : ℤ)^2-1)*((q : ℤ)-1) = (m : ℤ)*(((q : ℤ)^a)^2-1) := by
    exact_mod_cast hC
  have hz := congrArg (fun i : ℤ => (i : ZMod q)) hZ
  push_cast at hz
  have hd0 : (d : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [hd0,ZMod.natCast_self,zero_pow (by omega : a ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,mul_neg,mul_one] at hz
  have he : ((m+1 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination hz
  have hdiv : q ∣ m+1 := (ZMod.natCast_eq_zero_iff _ _).mp he
  have := Nat.le_of_dvd (by omega : 0 < m+1) hdiv
  omega

/-- The same divisibility conclusion on the negative form constituent. -/
theorem psp_odd_field_moment_three_not_dvd {q a d m : ℕ} {s : ℤ}
    (hq : 7 ≤ q) (hqodd : Odd q) (ha : 2 ≤ a) (hm : 1 ≤ m) (hmq : m < q)
    (h : (d : ℂ)*((d : ℂ)-(s : ℂ))/2 = (m : ℂ)*(((q : ℂ)^a)^2-1)/((q : ℂ)-1)) :
    ¬ q ∣ d := by
  intro hd
  have hqC : (q : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hC := (eq_div_iff hqC).mp h
  have hZ : (d : ℤ)*((d : ℤ)-s)*((q : ℤ)-1) = 2*(m : ℤ)*(((q : ℤ)^a)^2-1) := by
    exact_mod_cast (show (d : ℂ)*((d : ℂ)-(s : ℂ))*((q : ℂ)-1) =
      2*(m : ℂ)*(((q : ℂ)^a)^2-1) by linear_combination 2*hC)
  have hz := congrArg (fun i : ℤ => (i : ZMod q)) hZ
  push_cast at hz
  have hd0 : (d : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [hd0,ZMod.natCast_self,zero_pow (by omega : a ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,zero_mul,mul_neg,mul_one] at hz
  have he : ((2*m : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination hz
  have hdiv : q ∣ 2*m := (ZMod.natCast_eq_zero_iff _ _).mp he
  have := Nat.le_of_dvd (by omega : 0 < m) (hqodd.coprime_two_right.dvd_of_dvd_mul_left hdiv)
  omega

/-- A positive multiple of the full point degree is too large to be
an unsigned constituent at moment two. -/
theorem psp_odd_field_moment_two_trace_clash {q a d m : ℕ}
    (hq : 7 ≤ q) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    let x := (q : ℂ)^a
    let N := (x^2-1)/((q : ℂ)-1)
    let D := (d : ℂ)^2-1
    D=(m : ℂ)*(x^2-1)/((q : ℂ)-1) →
    (D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x) → False := by
  dsimp only
  intro h hU
  let x := (q : ℚ)^a
  let N := (x^2-1)/((q : ℚ)-1)
  let D := (d : ℚ)^2-1
  have h' : D=(m : ℚ)*N := by
    apply Rat.cast_injective (α := ℂ)
    push_cast [D,N,x]
    rwa [← mul_div_assoc]
  have hU' : D=N-1 ∨ 2*D=N-1+x ∨ 2*D=N-1-x := by
    apply primitive_unsigned_trace_rat D
    dsimp only
    simpa only [D,Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] using hU
  obtain ⟨hx,hN,_⟩ : 1<x ∧ 3*x+1<N ∧ N<x*(x-1)/2 :=
    primitive_point_count_bounds hq ha
  have hle : N ≤ D := calc
    N = 1*N := (one_mul N).symm
    _ ≤ (m : ℚ)*N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by linarith only [hx,hN])
    _ = D := h'.symm
  rcases hU' with hu|hu|hu <;> linarith only [hle,hu,hx,hN]

/-- The positive constituent bounds the weighted multiplicity at
moment three, and multiplicity one is incompatible with its unsigned trace. -/
theorem psp_odd_field_moment_three_trace_clash {q a d m : ℕ} {s : ℤ}
    (hq : 7 ≤ q) (ha : 2 ≤ a) (hd : 3 ≤ d) (hs : s=1 ∨ s=-1) (hm : 1 ≤ m) :
    let x := (q : ℂ)^a
    let N := (x^2-1)/((q : ℂ)-1)
    let Dm := (d : ℂ)*((d : ℂ)-(s : ℂ))/2
    let Dp := (d : ℂ)*((d : ℂ)+(s : ℂ))/2-1
    Dm=(m : ℂ)*(x^2-1)/((q : ℂ)-1) →
    (Dp=N-1 ∨ 2*Dp=N-1+x ∨ 2*Dp=N-1-x) → False := by
  dsimp only
  intro h hU
  by_cases hOne : m=1
  · subst m
    simp only [Nat.cast_one,one_mul] at h
    exact psp_primitive_moment_three_trace_clash hq ha (by omega) hs h hU
  let x := (q : ℚ)^a
  let N := (x^2-1)/((q : ℚ)-1)
  let Dm := (d : ℚ)*((d : ℚ)-(s : ℚ))/2
  let Dp := (d : ℚ)*((d : ℚ)+(s : ℚ))/2-1
  have h' : Dm=(m : ℚ)*N := by
    apply Rat.cast_injective (α := ℂ)
    push_cast [Dm,N,x]
    rwa [← mul_div_assoc]
  have hU' : Dp=N-1 ∨ 2*Dp=N-1+x ∨ 2*Dp=N-1-x := by
    apply primitive_unsigned_trace_rat Dp
    dsimp only
    simpa only [Dp,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_one] using hU
  obtain ⟨hx,hN,_⟩ : 1<x ∧ 3*x+1<N ∧ N<x*(x-1)/2 :=
    primitive_point_count_bounds hq ha
  have hUpp : Dp ≤ N-1 := by
    rcases hU' with hu|hu|hu <;> linarith only [hu,hx,hN]
  have hLo : 2*N ≤ Dm := by
    rw [h']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ m))
      (by linarith only [hx,hN])
  by_cases hd4 : 4 ≤ d
  · have hdQ : (4 : ℚ) ≤ d := by exact_mod_cast hd4
    have hsQ : (-1 : ℚ) ≤ s := by rcases hs with rfl|rfl <;> norm_num
    have hprod : 0 < (d : ℚ)*((d : ℚ)+3*(s : ℚ)) :=
      mul_pos (by linarith only [hdQ]) (by linarith only [hdQ,hsQ])
    have hdiff : 2*(Dp+1)-Dm = ((d : ℚ)*((d : ℚ)+3*(s : ℚ)))/2 := by
      dsimp [Dp,Dm]
      ring
    linarith only [hUpp,hLo,hprod,hdiff]
  · have hd3 : d = 3 := by omega
    subst d
    rcases hs with rfl|rfl <;> norm_num [Dm] at hLo <;> linarith only [hx,hN,hLo]

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
