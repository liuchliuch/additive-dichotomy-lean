import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreAlternatives
import CFSG.ClassicalGroups.Unitary.Generation

/-! An actual level-transitive semilinear Hermitian label group
containing one physical transvection contains the whole natural SU. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module
open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {F V : Type} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
  [AddCommGroup V] [Module F V] [Module (ZMod 2) V] [IsScalarTower (ZMod 2) F V]

private theorem conj_transvection_apply
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F)
    (q t : V ≃ₗ[ZMod 2] V) (τ : F ≃+* F)
    (hsemi : ∀ c : F, ∀ x : V, q (c • x) = τ c • q x)
    (hcov : ∀ x y : V, B (q x) (q y) = τ (B x y))
    {v : V} (ht : ∀ x : V, t x = x + B v x • v) (x : V) :
    (q*t*q⁻¹) x = x + B (q v) x • q v := by
  change q (t (q.symm x)) = _
  rw [ht,map_add,q.apply_symm_apply,hsemi]
  have hc := hcov v (q.symm x)
  rw [q.apply_symm_apply] at hc
  rw [hc]

/-- In orthonormal coordinates, singular level transitivity supplies
all unitary transvections from a single literal group element. Axiom
Math's transvection generation then identifies the actual normal core. -/
theorem natural_unitary_core_of_actual_hermitian_transvection
    {d : ℕ} (hd : 4 ≤ d) (hF : Nat.card F = 4)
    (A : QuadraticForm (ZMod 2) V)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F)
    (hNorm : ∀ x : V, B x x = algebraMap (ZMod 2) F (A x))
    (e : V ≃ₗ[F] (Fin d → F))
    (hE : ∀ x y : V, B x y = herm (sigmaFour F) (e x) (e y))
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (hTrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ q : Q, q.val x = y)
    (hSemi : ∀ q : Q, ∃ τ : F ≃+* F,
      (∀ c : F, ∀ x : V, q.val (c • x) = τ c • q.val x) ∧
      ∀ x y : V, B (q.val x) (q.val y) = τ (B x y))
    (t : Q) (v : V) (hv : v ≠ 0) (hIv : B v v = 0)
    (ht : ∀ x : V, t.val x = x + B v x • v) :
    NaturalUnitaryCore F d Q := by
  classical
  let σ := sigmaFour F
  have hF' : Nat.card F = (2^1)^2 := hF
  have hσ : IsUnitaryInvolution σ := isUnitaryInvolution_unitaryInvolution hF'
  let A₂ := algebraMap (ZMod 2) F
  have hAv : A v = 0 := A₂.injective (by rw [← hNorm, hIv,map_zero])
  let a (z : naturalSU F d) : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    (Matrix.GeneralLinearGroup.toLin (z : GL (Fin d) F)).toLinearEquiv
  let π : naturalSU F d →* (V ≃ₗ[ZMod 2] V) :=
    { toFun := fun z => ((e.trans (a z)).trans e.symm).restrictScalars (ZMod 2)
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change e.symm ((1 : naturalSU F d) • e x) = x
        rw [one_smul,e.symm_apply_apply]
      map_mul' := fun x y => by
        apply LinearEquiv.ext
        intro z
        change e.symm ((x*y) • e z) = e.symm (x • e (e.symm (y • e z)))
        rw [mul_smul,e.apply_symm_apply] }
  have hπ (z : naturalSU F d) (x : V) : e (π z x) = z • e x := by
    change e (e.symm (z • e x)) = _
    rw [e.apply_symm_apply]
  have hInj : Function.Injective π := by
    intro x y h
    apply ext_smul σ
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [← hπ,← hπ,h]
  have htv {z : naturalSU F d} (hz : z ∈ tvSet σ d) :
      z = 1 ∨ ∃ w : V, w ≠ 0 ∧ B w w = 0 ∧ ∀ x, π z x = x + B w x • w := by
    obtain ⟨b,c,hb,hc,hz⟩ := hz
    have hc' : c=0 ∨ c=1 := by
      change c+c^2=0 at hc
      have h := mul_eq_zero.mp (show c*(c+1)=0 by linear_combination hc)
      exact h.imp_right (fun h => (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
    rcases hc' with rfl | rfl
    · exact Or.inl (ext_smul σ (fun x => by simpa using hz x))
    · by_cases hb0 : b=0
      · exact Or.inl (ext_smul σ (fun x => by simpa [hb0] using hz x))
      let w := e.symm b
      have hw : e w = b := e.apply_symm_apply b
      refine Or.inr ⟨w,fun hh => hb0 (hw.symm.trans (by rw [hh,map_zero])),
        by rw [hE,hw]; exact hb,fun x => ?_⟩
      apply e.injective
      rw [hπ,map_add,map_smul,hE,hw,hz,one_mul]
  have htTop : T σ d = ⊤ := T_eq_top hσ (by omega) (fun h => by omega)
  have hπQ : ∀ z, π z ∈ Q := by
    have hle : T σ d ≤ Q.comap π := (Subgroup.closure_le _).mpr fun z hz => by
      rcases htv hz with rfl | ⟨w,hw,hiso,hformula⟩
      · exact show π 1 ∈ Q by simp
      have hAw : A w=0 := A₂.injective (by rw [← hNorm,hiso,map_zero])
      obtain ⟨q,hq⟩ := hTrans v w hv hw (hAv.trans hAw.symm)
      obtain ⟨τ,hsemi,hcov⟩ := hSemi q
      have hEq : π z = q.val*t.val*q.val⁻¹ := by
        apply LinearEquiv.ext
        intro x
        rw [hformula,conj_transvection_apply B q.val t.val τ hsemi hcov ht,hq]
      change π z ∈ Q
      rw [hEq]
      exact Q.mul_mem (Q.mul_mem q.property t.property) (Q.inv_mem q.property)
    intro z
    exact hle (by rw [htTop]; exact Subgroup.mem_top z)
  let ι := π.codRestrict Q hπQ
  have hτ (q : Q) (z : naturalSU F d) :
      q*(ι z)*q⁻¹ ∈ ι.range := by
    let ψ : naturalSU F d →* Q := (MulAut.conj q).toMonoidHom.comp ι
    have hle : T σ d ≤ ι.range.comap ψ := (Subgroup.closure_le _).mpr fun z hz => by
      rcases htv hz with rfl | ⟨w,hw,hwIso,hformula⟩
      · exact show ψ 1 ∈ ι.range by simp
      obtain ⟨τ,hsemi,hcov⟩ := hSemi q
      let b := e (q.val w)
      have hb : herm σ b b=0 := by
        change herm σ (e (q.val w)) (e (q.val w))=0
        rw [← hE,hcov,hwIso,map_zero]
      have hc : (1 : F)+σ 1=0 := by
        rw [map_one]
        exact CharTwo.add_self_eq_zero (1:F)
      let y := tv hσ.invol hb hc
      have hY (x : V) : π y x = x + B (q.val w) x • q.val w := by
        apply e.injective
        rw [hπ,tv_smul,one_mul,map_add,map_smul,hE]
      refine ⟨y,Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
      change π y x = (q.val * (π z) * q.val⁻¹) x
      rw [hY,conj_transvection_apply B q.val (π z) τ hsemi hcov hformula]
    exact hle (by rw [htTop]; exact Subgroup.mem_top z)
  refine ⟨e.toAddEquiv,ι,fun x y h => hInj (congrArg Subtype.val h),⟨?_⟩,hπ⟩
  rintro _ ⟨z,rfl⟩ q
  exact hτ q z

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
