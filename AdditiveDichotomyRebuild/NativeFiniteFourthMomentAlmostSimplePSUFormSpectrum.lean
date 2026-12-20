import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOrbitSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSU

/-! Fourth moments on the original matrix source give an actual quotient
of the unitary isotropic-line permutation representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open CFSG.Blueprint CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher Module Representation
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

omit [Fintype G] in
private theorem psu_involution_formAdjoint (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (x : G) (hx : x^2=1) (B : MatUnit ι)
    (hB : (ρ x).val*(B : Mat ι)*(ρ x).val.transpose = (B : Mat ι)) :
    formAdjoint B (ρ x).val = (ρ x).val := by
  let M := (ρ x).val
  have hM : M*M = 1 := by
    have he := congrArg (fun z => (ρ z).val) hx
    simpa [M,pow_two] using he
  change M * (B : Mat ι) * M.transpose = (B : Mat ι) at hB
  calc
    formAdjoint B M = (B : Mat ι) * M.transpose * (↑B⁻¹ : Mat ι) :=
      formAdjoint_apply B M
    _ = (M*(M*(B : Mat ι)*M.transpose)) * (↑B⁻¹ : Mat ι) := by
      simp only [← Matrix.mul_assoc,hM,Matrix.one_mul]
    _ = M := by rw [hB,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]

/-- The actual involutions of the binary unitary socle give the integer
trace alternatives for the form-fixed traceless irreducible constituent. -/
theorem psu_two_moment_three_line_trace_eqs
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι) {s : ℂ}
    (hs : s=1 ∨ s= -1) (hsB : (B:Mat ι).transpose = s • (B:Mat ι))
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose = (B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) :
    let x := (-2:ℤ)^(n-2)
    let t := (finrank ℂ (formFixedTraceless B) : ℤ)
    3*t = 8*x^2+2*x-4 ∨ 9*t = 8*x^2+14*x-4 ∨ 9*t = 16*x^2-8*x-8 := by
  classical
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r,ε,hr,hε,rfl⟩ : ∃ r ε : ℕ, 2 ≤ r ∧ ε ≤ 1 ∧ n = 2*r+ε :=
    ⟨n/2,n%2,by omega,by omega,by omega⟩
  obtain ⟨F,_,_,h,T,η,hT,hG,hinner⟩ :=
    psu_two_actual_line_transvections A e (by omega : 1 ≤ r) hε hn hK
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
  let σ := W.toRepresentation
  let _ : Representation.IsIrreducible σ := formFixedTraceless_irreducible_of_moment_three ρ hd B hs hsB hB hm
  let L (x : UnitaryLines h r ε) : formFixedTraceless B :=
    ⟨(traceFree (ρ (T x)).val).val, (mem_formFixedTraceless B _).mpr
      ⟨(traceFree (ρ (T x)).val).property,by
        change formAdjoint B ((ρ (T x)).val - (Matrix.trace (ρ (T x)).val /
          (Fintype.card ι:ℂ)) • 1) = _
        rw [map_sub,map_smul,formAdjoint_one,psu_involution_formAdjoint ρ (T x) (hT x).1 B (hB (T x))]
        rfl⟩⟩
  have hL (g : G) (x : UnitaryLines h r ε) : L (η g x) = σ g (L x) := by
    apply Subtype.ext
    change (traceFree (ρ (T (η g x))).val).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (ρ (T x)).val).val
    rw [traceFree_conjugation, psu_matrix_conj ρ g (T x) _ (hG g x)]
  obtain ⟨x₀⟩ := unitaryLines_nonempty (ε := ε) h hr
  have hx₀ : L x₀ ≠ 0 := by
    intro hz
    have hzero : (traceFree (ρ (T x₀)).val).val = 0 :=
      congrArg (fun z : formFixedTraceless B => (z : Mat ι)) hz
    exact psu_traceFree_ne_zero ρ hρ (hT x₀).2 (Subtype.ext hzero)
  exact psu_orbit_trace_eqs h hr η hinner σ
    (one_lt_finrank_formFixedTraceless B hd hs hsB) L ⟨x₀,hx₀⟩ hL

theorem psu_two_form_fixed_trace_dimension [Nonempty ι] {B : MatUnit ι} {s : ℤ}
    (hs : s=1 ∨ s= -1) (hsB : (B:Mat ι).transpose = (s:ℂ) • (B:Mat ι)) :
    2*((finrank ℂ (formFixedTraceless B):ℤ)+1) =
      (Fintype.card ι:ℤ)*((Fintype.card ι:ℤ)+s) := by
  have hs₂ : (s:ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have h := finrank_formFixedTraceless B hs₂ hsB
  exact_mod_cast (show 2*((finrank ℂ (formFixedTraceless B):ℂ)+1) =
    (Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+(s:ℂ)) by linear_combination 2*h)

/-- A represented unitary socle of rank at least eight is impossible in a
form-preserving fourth-moment-three source of degree divisible by four. -/
theorem no_psu_two_large_socle_of_moment_three_spectrum
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (h4 : 4 ∣ Fintype.card ι)
    (B : MatUnit ι) {s : ℤ} (hs : s=1 ∨ s= -1)
    (hsB : (B:Mat ι).transpose = (s:ℂ) • (B:Mat ι))
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose = (B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) : False := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsC : (s:ℂ)=1 ∨ (s:ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  exact unitary_line_no_four_divisible_form_degree (by omega) h4
    (psu_two_form_fixed_trace_dimension hs hsB)
    (psu_two_moment_three_line_trace_eqs ρ hρ hd B hsC hsB hB hm A e hn hK)

/-- A symmetric source whose degree is an actual dihedral gauge degree
cannot realize the binary unitary socle at fourth moment three. -/
theorem no_psu_two_large_socle_of_moment_three_dihedral
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) {w : ℕ} (hw : 4 ≤ w)
    (hD : 3*(Fintype.card ι:ℤ) = (2:ℤ)^w-1 ∨
      3*(Fintype.card ι:ℤ) = (2:ℤ)^(w-1)+1)
    (B : MatUnit ι) (hS : (B:Mat ι).transpose = (B:Mat ι))
    (hB : ∀ g, (ρ g).val*(B:Mat ι)*(ρ g).val.transpose = (B:Mat ι))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8 ≤ n) (hK : LieModel K .PSU n 2 1) : False := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsB : (B:Mat ι).transpose = ((1:ℤ):ℂ) • (B:Mat ι) := by simpa using hS
  exact unitary_line_no_dihedral_symmetric_trace (by omega) hw hD
    (psu_two_form_fixed_trace_dimension (Or.inl rfl) hsB)
    (psu_two_moment_three_line_trace_eqs ρ hρ hd B (s := 1) (Or.inl rfl)
      (by simpa only [one_smul] using hS) hB hm A e hn hK)

/-- At sufficiently large actual degree divisible by four, the binary
unitary socle is excluded for either moment-three form sign. -/
theorem no_psu_two_socle_of_moment_three_large_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2^14 ≤ Fintype.card ι) (h4 : 4 ∣ Fintype.card ι)
    (B : Mat ι) (hB : B ≠ 0)
    (hpres : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 4 ≤ n) (hK : LieModel K .PSU n 2 1) : False := by
  by_cases h8 : 8 ≤ n
  · obtain ⟨hUnit,hform⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB hpres hm
    let U := hUnit.unit
    have hU : (U : Mat ι) = B := hUnit.unit_spec
    have hpres' : ∀ g, (ρ g).val * (U : Mat ι) * (ρ g).val.transpose = (U : Mat ι) := by
      simpa only [hU] using hpres
    rcases hform with hs | ha
    · exact no_psu_two_large_socle_of_moment_three_spectrum ρ hρ (by omega) h4 U
        (Or.inl rfl : (1:ℤ)=1 ∨ (1:ℤ)= -1) (by simpa [hU] using hs) hpres' hm A e h8 hK
    · exact no_psu_two_large_socle_of_moment_three_spectrum ρ hρ (by omega) h4 U
        (Or.inr rfl : (-1:ℤ)=1 ∨ (-1:ℤ)= -1) (by simpa [hU] using ha) hpres' hm A e h8 hK
  · exact no_small_psu_two_socle_of_small_fourth_moment ρ (by rw [hm]; norm_num)
      hd A e hn (by omega) hK

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
