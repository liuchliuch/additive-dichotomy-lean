import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalModel

/-! A field-size bound excludes the actual odd-dimensional orthogonal
socle in the ordinary and form-preserving low fourth-moment cases. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis
open NativeFiniteFourthMomentOddOrthogonalWeights
open Module QuadraticMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private theorem oddOrthogonal_degree_contradicts_plane_index {a q f d : ℕ} (ha : 3≤a)
    (hq : 2≤q) (hBig : 128*f<q) (hd : 4≤d)
    (hD : (q-1)*q^(2*a-3)≤d)
    (hI : d*(d-1)-2 ≤ 2*((2*f)*(4*q^(4*a-5)))) : False := by
  have h₁ : q^(2*a-2) ≤ 2*d := by
    calc
      _ = q*q^(2*a-3) := by rw [show 2*a-2=2*a-3+1 by omega,pow_succ,mul_comm]
      _ ≤ (2*(q-1))*q^(2*a-3) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((q-1)*q^(2*a-3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  have h₂ : q^(4*a-4) ≤ 4*d^2 := by
    calc
      _ = q^(2*a-2)*q^(2*a-2) := by rw [←pow_add]; congr 1; omega
      _ ≤ (2*d)*(2*d) := Nat.mul_le_mul h₁ h₁
      _ = _ := by ring
  have hsub : 1≤d := by omega
  have hmul : 2≤d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 3≤d-1 by omega)
    omega
  have h₃ : d^2≤2*(d*(d-1)-2) := by
    zify [hsub,hmul]
    have hd' : (4:ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  have h₄ : q^(4*a-4)≤(128*f)*q^(4*a-5) :=
    calc
      _ ≤ 4*d^2 := h₂
      _ ≤ 4*(2*(d*(d-1)-2)) := Nat.mul_le_mul_left _ h₃
      _ ≤ 4*(2*(2*((2*f)*(4*q^(4*a-5))))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI)
      _ = _ := by ring
  rw [show 4*a-4=4*a-5+1 by omega,pow_succ,mul_comm (q^(4*a-5)) q] at h₄
  exact (not_le_of_gt hBig) (Nat.le_of_mul_le_mul_right h₄ (by positivity))

/-- Actual odd-dimensional orthogonal socles of any admissible rank
are excluded whenever the defining field order is greater than
(128f). The moment-three clause accepts either form sign. -/
theorem no_large_field_odd_orthogonal_socle_of_fourthMoment
    {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a p f : ℕ}
    (hfield : 128*f<p^f) (hd : 4≤Fintype.card ι)
    (hModel : LieModel A.simpleSubgroup .POmegaOdd a p f)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val)=2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose=T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val)=3) : False := by
  have ⟨hp,hf,ha,hp₂⟩ := hModel.admissible
  obtain ⟨K,_,_,_,hK,h2,hCop,⟨e⟩⟩ := exists_odd_orthogonal_actual_model A hModel (by omega)
  let Q := quadOdd a K
  have hQ : (polarBilin Q).Nondegenerate := nondegenerate_polarBilin_quadOdd a K h2
  let P₀ := oddPair K (⟨0,by omega⟩:Fin a)
  let P₁ := oddPair K (⟨1,by omega⟩:Fin a)
  let P₂ := oddPair K (⟨2,by omega⟩:Fin a)
  have h₁ : P₀.Orth P₁ := oddPair_orth (by simp [Fin.ext_iff])
  have h₂ : P₀.Orth P₂ := oddPair_orth (by simp [Fin.ext_iff])
  have h₁₂ : P₁.Orth P₂ := oddPair_orth (by simp [Fin.ext_iff])
  have hI := (oddOrthogonal_plane_moment_bounds hQ h₁ h₂ h₁₂ ρ hρ A e (by omega) hp hCop hm).1
  have hOuter := oddOrthogonal_actual_outer_index_bound A hModel
  have hPlanes := oddOrthogonal_singular_plane_count_le h2 ha
  rw [hK] at hPlanes
  have hUp := hI.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hOuter hPlanes))
  let π := e.toMonoidHom.comp (socleLiftProjection A)
  have hπ : Function.Surjective π := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : π.ker=(socleLiftProjection A).ker := by ext x; exact e.map_eq_one_iff
  have hCent : π.ker≤Subgroup.center (socleLift A) := hker.symm ▸ socleLiftProjection_ker_central A
  have hCop' : Nat.Coprime p (Nat.card π.ker) := hker.symm ▸ hCop
  let σ := (MultiplicityBellForms.representation ρ).comp (socleLift A).subtype
  have hσ : Function.Injective σ := by
    intro x y h
    apply Subtype.ext
    apply hρ
    apply Subtype.ext
    exact Matrix.toLin'.injective h
  have h1e : P₁.e ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₁.ee,h₁.fe⟩
  have h1f : P₁.f ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₁.ef,h₁.ff⟩
  have h2e : P₂.e ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₂.ee,h₂.fe⟩
  have h2f : P₂.f ∈ P₀.perp := HypPair.mem_perp.mpr ⟨h₂.ef,h₂.ff⟩
  have hLow := degree_ge_orthogonal_level_patch hQ P₀
    (h₁₂.restrict h1e h1f h2e h2f) π hπ hCent hp hCop' σ hσ
  rw [hK,Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,
    show a+(a+1)-4=2*a-3 by omega] at hLow
  rw [Module.finrank_fintype_fun_eq_card] at hLow
  exact oddOrthogonal_degree_contradicts_plane_index ha (by omega) hfield hd hLow hUp

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
