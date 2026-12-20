import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpEvenArithmetic

/-! The exact two original odd D3 dimensions do not occur in the
rank-two even point spectrum, including an index-two translate. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section
set_option maxHeartbeats 3500000

private theorem pow_two_zmod64_nil (k : ℕ) (hk : 6 ≤ k) : (2 : ZMod 64)^k=0 :=
  pow_eq_zero_of_le hk (by decide : (2 : ZMod 64)^6=0)

private theorem d3_degree_zmod64 {d w : ℕ} (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1) :
    3*(d:ZMod 64) = -1 ∨ 3*(d:ZMod 64) = 1 := by
  rcases hD with h|h
  · left
    have he := congrArg (fun z : ℤ => (z:ZMod 64)) h
    push_cast at he
    simpa only [pow_two_zmod64_nil w (by omega),zero_sub] using he
  · right
    have he := congrArg (fun z : ℤ => (z:ZMod 64)) h
    push_cast at he
    simpa only [pow_two_zmod64_nil (w-1) (by omega),zero_add] using he

private theorem even_psp_four_field_zmod64 {f : ℕ} (hf : 2 ≤ f) :
    let q := (2:ZMod 64)^f
    (q=4 ∨ q=8 ∨ q=16 ∨ q=32 ∨ q=0) ∧ q^2 = (if q=4 then (16:ZMod 64) else 0) := by
  dsimp only
  by_cases h : f<6
  · interval_cases f <;> decide
  · rw [pow_two_zmod64_nil f (by omega)]
    decide

private theorem even_psp_four_mod64_exclusions (q d u m b : ZMod 64)
    (hq : q=4 ∨ q=8 ∨ q=16 ∨ q=32 ∨ q=0)
    (hd : 3*d = -1 ∨ 3*d = 1)
    (ht : (m=1 ∧ u=d^2) ∨ (m=2 ∧ u=d*(d+1))) (hb : b=1 ∨ b=2) :
    let x := if q=4 then (16 : ZMod 64) else 0
    (q-1)*(u+m*(b-1)) ≠ m*b*(x^2-1) ∧
      (q-1)*(2*u+m*(b-2)) ≠ m*b*(x^2-1+(q-1)*x) ∧
      (q-1)*(2*u+m*(b-2)) ≠ m*b*(x^2-1-(q-1)*x) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases dihedral_residues_mod64 hd with rfl | rfl <;>
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hb with rfl | rfl <;> decide

/-- Mode one is the trace-zero dimension. Mode two is the symmetric
trace-zero dimension. The scale is the literal number of graph
translates of the point orbit. -/
theorem no_dihedral_even_psp_four_scaled_trace {d f w : ℕ}
    (hf : 2 ≤ f) (hw : 7 ≤ w)
    (hD : 3*(d:ℤ) = (2:ℤ)^w-1 ∨ 3*(d:ℤ) = (2:ℤ)^(w-1)+1)
    (u m : ℤ) (ht : (m=1 ∧ u=(d:ℤ)^2) ∨ (m=2 ∧ u=(d:ℤ)*((d:ℤ)+1))) :
    let q := (2:ℂ)^f
    let x := q^2
    let N := (x^2-1)/(q-1)
    let D := (u:ℂ)/(m:ℂ)-1
    ¬ ∃ b : ℕ, (b=1 ∨ b=2) ∧
      (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x)) := by
  dsimp only
  let q := (2:ℂ)^f
  let x := q^2
  let N := (x^2-1)/(q-1)
  let D := (u:ℂ)/(m:ℂ)-1
  change ¬ ∃ b : ℕ, (b=1 ∨ b=2) ∧
    (D=(b:ℂ)*(N-1) ∨ 2*D=(b:ℂ)*(N-1+x) ∨ 2*D=(b:ℂ)*(N-1-x))
  have hq : q-1 ≠ 0 := by
    change (2 : ℂ)^f - 1 ≠ 0
    have he : (1:ℕ) < 2^f :=
      (by decide : 1 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) hf)
    exact sub_ne_zero.mpr (by exact_mod_cast he.ne')
  have hm : (m:ℂ) ≠ 0 := by rcases ht with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> norm_num
  obtain ⟨hqZ,hxZ⟩ := even_psp_four_field_zmod64 hf
  have hdZ := d3_degree_zmod64 hw hD
  rintro ⟨b,hb,h⟩
  have htZ : ((m : ZMod 64)=1 ∧ (u : ZMod 64)=(d : ZMod 64)^2) ∨
      ((m : ZMod 64)=2 ∧ (u : ZMod 64)=(d : ZMod 64)*((d : ZMod 64)+1)) := by
    rcases ht with ⟨hm,hu⟩ | ⟨hm,hu⟩
    · left
      constructor
      · simpa using congrArg (fun z : ℤ => (z : ZMod 64)) hm
      · simpa using congrArg (fun z : ℤ => (z : ZMod 64)) hu
    · right
      constructor
      · simpa using congrArg (fun z : ℤ => (z : ZMod 64)) hm
      · simpa using congrArg (fun z : ℤ => (z : ZMod 64)) hu
  have hbZ : (b : ZMod 64)=1 ∨ (b : ZMod 64)=2 := by
    rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hMod := even_psp_four_mod64_exclusions _ _ _ _ _ hqZ hdZ htZ hbZ
  rcases h with he|he|he
  · have hC : (q-1)*((u:ℂ)+(m:ℂ)*((b:ℂ)-1)) =
        (m:ℂ)*(b:ℂ)*(x^2-1) := by
      dsimp only [D,N] at he
      have ho := congrArg (fun z : ℂ => (m:ℂ)*(q-1)*z) he
      field_simp [hm,hq] at ho
      linear_combination ho
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(u+m*((b:ℤ)-1)) =
        m*(b:ℤ)*((((2:ℤ)^f)^2)^2-1) := by exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 64)) hI
    push_cast at hZ
    rw [hxZ] at hZ
    exact hMod.1 hZ
  · have hC : (q-1)*(2*(u:ℂ)+(m:ℂ)*((b:ℂ)-2)) =
        (m:ℂ)*(b:ℂ)*(x^2-1+(q-1)*x) := by
      dsimp only [D,N] at he
      have ho := congrArg (fun z : ℂ => (m:ℂ)*(q-1)*z) he
      field_simp [hm,hq] at ho
      linear_combination ho
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(2*u+m*((b:ℤ)-2)) =
        m*(b:ℤ)*((((2:ℤ)^f)^2)^2-1+((2:ℤ)^f-1)*((2:ℤ)^f)^2) := by exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 64)) hI
    push_cast at hZ
    rw [hxZ] at hZ
    exact hMod.2.1 hZ
  · have hC : (q-1)*(2*(u:ℂ)+(m:ℂ)*((b:ℂ)-2)) =
        (m:ℂ)*(b:ℂ)*(x^2-1-(q-1)*x) := by
      dsimp only [D,N] at he
      have ho := congrArg (fun z : ℂ => (m:ℂ)*(q-1)*z) he
      field_simp [hm,hq] at ho
      linear_combination ho
    dsimp only [q,x] at hC
    have hI : ((2:ℤ)^f-1)*(2*u+m*((b:ℤ)-2)) =
        m*(b:ℤ)*((((2:ℤ)^f)^2)^2-1-((2:ℤ)^f-1)*((2:ℤ)^f)^2) := by exact_mod_cast hC
    have hZ := congrArg (fun z : ℤ => (z:ZMod 64)) hI
    push_cast at hZ
    rw [hxZ] at hZ
    exact hMod.2.2 hZ

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
