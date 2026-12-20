import AdditiveDichotomyRebuild.NativeLocalFrameDescentPauli

/-! Signed commutation with the two actual unary generators at each
wire determines the ray of an ordinary physical Pauli. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics ProjectiveTower PauliNormalForm NativeLocalFrameDescent
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis
open NativeNormalClassTwoCliffordFrameNormalizer

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem project_commute_of_scalar_relation {n : ℕ}
    (u v : AmbientGroup n) {c : ℂ} (hc : c ≠ 0)
    (h : u.val * v.val = c • (v.val * u.val)) :
    project u * project v = project v * project u := by
  rw [← map_mul,← map_mul]
  refine (project_eq_iff _ _).mpr ⟨Units.mk0 c hc,Units.ext ?_⟩
  simpa only [Units.val_mul,scalarHom_val,Units.val_mk0,smul_mul_assoc,one_mul] using h

/-- The matrix units satisfying the stated local signs have standard
Pauli rays. The fourth-power equation identifies their actual phases. -/
theorem pauli_mem_of_signed_site_commutations {n : ℕ} (u : AmbientGroup n)
    (hfour : u ^ 4 = 1)
    (h : ∀ (i : Fin n) (z : Bool), ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      u.val * (sitePauli z i).val = c • ((sitePauli z i).val * u.val)) :
    u ∈ pauliSubgroup n := by
  classical
  let C := Subgroup.centralizer ({project u} : Set (ProjectiveMatrixGroup (Bits n)))
  have hsites (i : Fin n) (z : Bool) : project (sitePauli z i) ∈ C := by
    obtain ⟨c,hc,he⟩ := h i z
    have hc' : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    intro v hv
    have hv' : v = project u := hv
    rw [hv']
    exact project_commute_of_scalar_relation u (sitePauli z i) hc' he
  have hg : pauliSubgroup n ≤ C.comap project := by
    apply (Subgroup.closure_le _).mpr
    intro v hv
    change project v ∈ C
    rcases hv with hp | ⟨i,hx⟩ | ⟨i,hz⟩
    · have hv' : v = scalarHom (Units.mk0 Complex.I Complex.I_ne_zero) := Units.ext hp
      rw [hv',project_scalar]
      exact C.one_mem
    · rw [show v = xPauliUnit i from Units.ext hx]
      exact hsites i false
    · rw [show v = zPauliUnit i from Units.ext hz]
      exact hsites i true
  have hcomm (p : BinaryLabel n) :
      project ((standardSystem n).representative p) * project u =
        project u * project ((standardSystem n).representative p) := by
    have hm : (standardSystem n).representative p ∈ pauliSubgroup n :=
      normalUnit_mem 1 (by norm_num) p.1.bits p.2.bits
    exact (hg hm (project u) rfl).symm
  obtain ⟨p,hp⟩ := projective_centralizer_representative (standardSystem n) u hcomm
  apply (pauli_mem_iff_projective_fourth u).mpr
  refine ⟨?_,hfour⟩
  rw [hp]
  exact Subgroup.subset_closure ⟨p,rfl⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
