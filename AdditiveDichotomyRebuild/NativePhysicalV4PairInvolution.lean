import AdditiveDichotomyRebuild.NativePhysicalV4PairSpace

/-! Traceless involutions in the actual physical two-wire Bell-diagonal
commutant. The coefficients may be complex: the square equation already
forces a real sign and eliminates every mixed pair. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem pairLabel_injective {n : ℕ} (i j : Fin n) :
    Function.Injective (fun t : Fin 4 => pairLabel t i j) := by
  intro a b h
  simpa [pairLabel] using congrFun h i

@[simp] theorem pairedPauli_zero {n : ℕ} (i j : Fin n) :
    pairedPauli 0 i j = (1 : QubitMatrix n) := by
  have h : pairLabel 0 i j = globalLabel n 0 := by
    funext t
    simp [pairLabel,globalLabel]
  rw [show pairedPauli 0 i j = globalPauli n 0 from congrArg pauli h,globalPauli_zero]

theorem pairedPauli_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : Fin 4) :
    pairedPauli a i j * pairedPauli b i j =
      (factorPhase a b)^2 • pairedPauli (factorProduct a b) i j := by
  rw [pauli_product]
  have hl : labelProduct (pairLabel a i j) (pairLabel b i j) =
      pairLabel (factorProduct a b) i j := by
    funext t
    by_cases ht : t = i ∨ t = j <;> simp [labelProduct,pairLabel,ht,factorProduct]
  have hphase (t : Fin n) : factorPhase (pairLabel a i j t) (pairLabel b i j t) =
      (if t = i then factorPhase a b else 1) * (if t = j then factorPhase a b else 1) := by
    by_cases hi : t = i
    · subst t
      simp [pairLabel,hij]
    · by_cases hj : t = j
      · subst t
        simp [pairLabel,hij.symm]
      · simp [pairLabel,hi,hj,factorPhase]
  have hp : labelPhase (pairLabel a i j) (pairLabel b i j) = (factorPhase a b)^2 := by
    calc
      _ = ∏ t : Fin n, (if t = i then factorPhase a b else 1) *
          (if t = j then factorPhase a b else 1) :=
        Finset.prod_congr rfl (fun t _ => hphase t)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [pow_two]
  rw [hl,hp]

theorem trace_pairedPauli_pair {n : ℕ} (i j : Fin n) (a b : Fin 4) :
    Matrix.trace (pairedPauli a i j * pairedPauli b i j) = if a = b then (2 : ℂ)^n else 0 := by
  rw [pauli_trace_orthogonal]
  by_cases h : a = b
  · subst b
    simp
  · have hlabel : pairLabel a i j ≠ pairLabel b i j := fun he => h (pairLabel_injective i j he)
    rw [ite_eq_right hlabel,ite_eq_right h]

theorem trace_pairedPauli_nonzero_label {n : ℕ} (i j : Fin n) {a : Fin 4} (ha : a ≠ 0) :
    Matrix.trace (pairedPauli a i j) = 0 := by
  simpa only [pairedPauli_zero,mul_one,ite_eq_right ha] using trace_pairedPauli_pair i j a 0

private theorem trace_pairedPauli_sum {n : ℕ} (i j : Fin n) (c : Fin 4 → ℂ) (p : Fin 4) :
    Matrix.trace (pairedPauli p i j * (∑ t : Fin 4, c t • pairedPauli t i j)) =
      c p * (2 : ℂ)^n := by
  simp only [Matrix.mul_sum,Matrix.trace_sum,mul_smul_comm,Matrix.trace_smul,
    trace_pairedPauli_pair,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem pairedPauli_triple_square {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b c : ℂ) :
    let X := pairedPauli 1 i j
    let Y := pairedPauli 2 i j
    let Z := pairedPauli 3 i j
    (a • X + b • Y + c • Z) * (a • X + b • Y + c • Z) =
      (a^2+b^2+c^2) • (1 : QubitMatrix n) + (-2*b*c) • X + (-2*a*c) • Y + (-2*a*b) • Z := by
  let X := pairedPauli 1 i j
  let Y := pairedPauli 2 i j
  let Z := pairedPauli 3 i j
  change (a • X + b • Y + c • Z) * (a • X + b • Y + c • Z) = _
  have hXX : X*X = 1 := pauli_square _
  have hYY : Y*Y = 1 := pauli_square _
  have hZZ : Z*Z = 1 := pauli_square _
  have hXY : X*Y = (-1 : ℂ) • Z := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 1 2
  have hYX : Y*X = (-1 : ℂ) • Z := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 2 1
  have hYZ : Y*Z = (-1 : ℂ) • X := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 2 3
  have hZY : Z*Y = (-1 : ℂ) • X := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 3 2
  have hZX : Z*X = (-1 : ℂ) • Y := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 3 1
  have hXZ : X*Z = (-1 : ℂ) • Y := by
    simpa [X,Y,Z,factorPhase,factorProduct,pow_two,Complex.I_mul_I] using pairedPauli_mul hij 1 3
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    hXX,hYY,hZZ,hXY,hYX,hYZ,hZY,hZX,hXZ]
  module

/-- Every traceless involution in the two-site global commutant is one
of the three nonidentity same-axis pairs, up to a sign. -/
theorem traceless_pair_involution_is_signed_pairedPauli {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {A : QubitMatrix n} (hA : A ∈ localSpace ({i,j} : Set (Fin n)))
    (hAc : CommutesWithGlobals A) (htr : A.trace = 0) (hsq : A*A = 1) :
    ∃ t : Fin 4, t ≠ 0 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ A = s • pairedPauli t i j := by
  have hspan : A ∈ Submodule.span ℂ (Set.range (fun t : Fin 4 => pairedPauli t i j)) := by
    rw [← localSpace_inf_globalCommutingSpace_pair hij]
    exact ⟨hA,hAc⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  have hn : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hz := trace_pairedPauli_sum i j c 0
  rw [hc,pairedPauli_zero,one_mul,htr] at hz
  have hc₀ : c 0 = 0 := (mul_eq_zero.mp hz.symm).resolve_right hn
  have hform : A = c 1 • pairedPauli 1 i j + c 2 • pairedPauli 2 i j +
      c 3 • pairedPauli 3 i j := by
    rw [← hc]
    simp [Fin.sum_univ_succ,hc₀,add_assoc]
  let d : Fin 4 → ℂ :=
    ![c 1^2+c 2^2+c 3^2, -2*c 2*c 3, -2*c 1*c 3, -2*c 1*c 2]
  have hd : (∑ t : Fin 4, d t • pairedPauli t i j) = 1 := by
    have he := hsq
    rw [hform,pairedPauli_triple_square hij] at he
    simpa [d,Fin.sum_univ_succ,add_assoc] using he
  have hz' (t : Fin 4) (ht : t ≠ 0) : d t = 0 := by
    have he := trace_pairedPauli_sum i j d t
    rw [hd,mul_one,trace_pairedPauli_nonzero_label i j ht] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  have hCross {x y : ℂ} (h : -2*x*y = 0) : x*y = 0 := by
    rw [mul_assoc] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hxY : c 1*c 2 = 0 := hCross (hz' 3 (by decide))
  have hxZ : c 1*c 3 = 0 := hCross (hz' 2 (by decide))
  have hyZ : c 2*c 3 = 0 := hCross (hz' 1 (by decide))
  have hsign (t : Fin 4) {v : ℂ} (hV : A = v • pairedPauli t i j) : v = 1 ∨ v = -1 := by
    apply sq_eq_one_iff.mp
    have h := hsq
    rw [hV,smul_mul_assoc,mul_smul_comm,smul_smul] at h
    change (v*v) • (pauli (pairLabel t i j) * pauli (pairLabel t i j)) = 1 at h
    rw [pauli_square] at h
    let x : Bits n := fun _ => 0
    simpa [pow_two] using congrFun (congrFun h x) x
  by_cases h₁ : c 1 = 0
  · by_cases h₂ : c 2 = 0
    · have h : A = c 3 • pairedPauli 3 i j := by
        simpa only [h₁,h₂,zero_smul,zero_add] using hform
      exact ⟨3,by decide,c 3,hsign 3 h,h⟩
    · have h₃ : c 3 = 0 := (mul_eq_zero.mp hyZ).resolve_left h₂
      have h : A = c 2 • pairedPauli 2 i j := by
        simpa only [h₁,h₃,zero_smul,zero_add,add_zero] using hform
      exact ⟨2,by decide,c 2,hsign 2 h,h⟩
  · have h₂ : c 2 = 0 := (mul_eq_zero.mp hxY).resolve_left h₁
    have h₃ : c 3 = 0 := (mul_eq_zero.mp hxZ).resolve_left h₁
    have h : A = c 1 • pairedPauli 1 i j := by
      simpa only [h₂,h₃,zero_smul,add_zero] using hform
    exact ⟨1,by decide,c 1,hsign 1 h,h⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
