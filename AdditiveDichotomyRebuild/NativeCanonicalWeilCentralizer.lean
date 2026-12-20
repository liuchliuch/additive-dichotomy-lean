import AdditiveDichotomyRebuild.NativeCanonicalWeilTrace

/-! The canonical section on the centralizer of a fixed-point-free Pauli
label automorphism. The correction uses the actual projective Pauli
self-centralizer. It works without a splitting of the full normalizer. -/
namespace AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCanonicalWeilTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (s : System P ι)

theorem realizesAction_iff (U : MatUnit ι) (σ : MulAut P) :
    RealizesAction s U σ ↔
      ∀ p, MulAut.conj (project U) (labelProjective s p) = labelProjective s (σ p) := by
  simp only [RealizesAction, MulAut.conj_apply, labelProjective_apply, map_mul, map_inv]

private theorem conjugateLabel_mul {U V : MatUnit ι} {σ τ : MulAut P}
    (hU : RealizesAction s U σ) (hV : RealizesAction s V τ) (p : P) :
    MulAut.conj (project (U*V)) (labelProjective s p) = labelProjective s (σ (τ p)) := by
  rw [map_mul, map_mul, MulAut.mul_apply, (realizesAction_iff s V τ).1 hV,
    (realizesAction_iff s U σ).1 hU]

private def displacement (τ : MulAut P) : P →* P where
  toFun p := τ p * p⁻¹
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

omit [DecidableEq P] in
private theorem displacement_surjective (τ : MulAut P) (hfree : ∀ p, τ p = p → p = 1) :
    Function.Surjective (displacement τ) := by
  apply Finite.surjective_of_injective
  apply (injective_iff_map_eq_one (displacement τ)).mpr
  intro p hp
  exact hfree p (mul_inv_eq_one.mp hp)

private theorem quotient_fix_of_same_conjugation (A B : MatUnit ι)
    (h : ∀ p : P, ∃ q : P,
      MulAut.conj (project A) (labelProjective s q) = labelProjective s p ∧
      MulAut.conj (project B) (labelProjective s q) = labelProjective s p) (p : P) :
    MulAut.conj (project (A*B⁻¹)) (labelProjective s p) = labelProjective s p := by
  obtain ⟨q,hA,hB⟩ := h p
  have he : MulAut.conj (project (A*B⁻¹)) =
      MulAut.conj (project A) * (MulAut.conj (project B))⁻¹ := by
    simp only [map_mul, map_inv]
  calc
    _ = MulAut.conj (project A) (labelProjective s q) := by
      rw [he, MulAut.mul_apply, ← hB, MulAut.inv_apply_self]
    _ = _ := hA

private theorem quotient_eq_label_of_same_conjugation (A B : MatUnit ι)
    (h : ∀ p : P, ∃ q : P,
      MulAut.conj (project A) (labelProjective s q) = labelProjective s p ∧
      MulAut.conj (project B) (labelProjective s q) = labelProjective s p) :
    ∃ p : P, project (A*B⁻¹) = labelProjective s p := by
  apply projective_centralizer_representative
  intro p
  exact ((mul_inv_eq_iff_eq_mul).mp (quotient_fix_of_same_conjugation s A B h p)).symm

/-- One actual Pauli representative corrects a lift intertwining two
fixed label actions, with the resulting intertwining holding projectively. -/
theorem exists_intertwining_correction (U D E : MatUnit ι) (σ τ υ : MulAut P)
    (hU : RealizesAction s U σ) (hD : RealizesAction s D τ) (hE : RealizesAction s E υ)
    (hintertwines : ∀ p, σ (τ p) = υ (σ p)) (hfree : ∀ p, υ p = p → p = 1) :
    ∃ q : P, RealizesAction s (s.representative q * U) σ ∧
      project (s.representative q * U) * project D =
        project E * project (s.representative q * U) := by
  let L := labelProjective s
  let u := project U
  let d := project D
  let e := project E
  obtain ⟨p,hp⟩ := quotient_eq_label_of_same_conjugation s (U*D) (E*U) (fun p => by
    let q := σ.symm (υ.symm p)
    have hq : υ (σ q) = p := by simp [q]
    refine ⟨q, ?_, ?_⟩
    · rw [conjugateLabel_mul s hU hD, hintertwines q, hq]
    · rw [conjugateLabel_mul s hE hU, hq])
  obtain ⟨q,hq⟩ := displacement_surjective υ hfree p
  change υ q*q⁻¹ = p at hq
  have hp' : u*d*(e*u)⁻¹ = L (υ q*q⁻¹) := by
    simpa only [u, d, e, L, map_mul, map_inv, ← hq] using hp
  have hUD : u*d = L (υ q*q⁻¹) * (e*u) := (mul_inv_eq_iff_eq_mul).mp hp'
  have hqE : e*L q = L (υ q)*e :=
    (mul_inv_eq_iff_eq_mul).mp ((realizesAction_iff s E υ).1 hE q)
  have hlabels : q * (υ q * q⁻¹) = υ q := by rw [mul_left_comm, mul_inv_cancel, mul_one]
  refine ⟨q, (realizesAction_iff s _ σ).2 ?_, ?_⟩
  · intro p'
    rw [map_mul, map_mul, MulAut.mul_apply, (realizesAction_iff s U σ).1 hU]
    have hc := projective_representatives_commute s q (σ p')
    change project (s.representative q) * project (s.representative (σ p')) *
        (project (s.representative q))⁻¹ = project (s.representative (σ p'))
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
  · rw [map_mul]
    change L q*u*d = e*(L q*u)
    calc
      _ = L q*(u*d) := by rw [mul_assoc]
      _ = L q*(L (υ q*q⁻¹)*(e*u)) := by rw [hUD]
      _ = L (υ q)*(e*u) := by rw [← mul_assoc, ← map_mul, hlabels]
      _ = _ := by rw [← mul_assoc, ← hqE, mul_assoc]

/-- Every actual lift of a commuting label automorphism is corrected
by a Pauli representative with the same label action. -/
theorem exists_commuting_correction (U D : MatUnit ι) (σ τ : MulAut P)
    (hU : RealizesAction s U σ) (hD : RealizesAction s D τ)
    (hcomm : Function.Commute σ τ) (hfree : ∀ p, τ p = p → p = 1) :
    ∃ q : P, RealizesAction s (s.representative q * U) σ ∧
      Commute (project (s.representative q * U)) (project D) := by
  obtain ⟨q,hq,hEq⟩ := exists_intertwining_correction s U D D σ τ τ hU hD hD hcomm hfree
  exact ⟨q,hq,hEq⟩

/-- Two commuting lifts of the same label action have the same
projective representative. -/
theorem commuting_lift_unique (U V D : MatUnit ι) (σ τ : MulAut P)
    (hU : RealizesAction s U σ) (hV : RealizesAction s V σ) (hD : RealizesAction s D τ)
    (hUD : Commute (project U) (project D)) (hVD : Commute (project V) (project D))
    (hfree : ∀ p, τ p = p → p = 1) : project U = project V := by
  let W := U*V⁻¹
  obtain ⟨p,hp⟩ := quotient_eq_label_of_same_conjugation s U V (fun p => by
    let q := σ.symm p
    have hq : σ q = p := by simp [q]
    refine ⟨q, ?_, ?_⟩
    · rw [(realizesAction_iff s U σ).1 hU, hq]
    · rw [(realizesAction_iff s V σ).1 hV, hq])
  change project W = labelProjective s p at hp
  have hWD : Commute (project W) (project D) := by
    simp only [W, map_mul, map_inv]
    exact hUD.mul_left hVD.inv_left
  have hfix : τ p = p := by
    apply projective_representatives_injective s
    change labelProjective s (τ p) = labelProjective s p
    rw [← (realizesAction_iff s D τ).1 hD, ← hp, MulAut.conj_apply, ← hWD.eq,
      mul_assoc, mul_inv_cancel, mul_one]
  rw [hfree p hfix, map_one] at hp
  exact mul_inv_eq_one.mp (by simpa only [W, map_mul, map_inv] using hp)

/-- For a given actual unitary Clifford lift of a special unitary element,
the canonical correction supplies the exact trace magnitude with no
commuting-lift premise. -/
theorem exists_su_commuting_lift_trace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hF : Nat.card F = 4) (σ : F ≃+* F)
    (g : CFSG.LieType.Universal.Unitary.SU σ n)
    (S : System (Labels F n) ι) (U D : MatUnit ι) (ω : Fˣ) (hω : ω ≠ 1)
    (hU : FiniteFormExtension.IsUnitaryMatrix (U : Mat ι))
    (hD : Matrix.trace (D : Mat ι) ≠ 0)
    (hact : RealizesAction S U (linearLabelAction (naturalSUAction σ g)))
    (hscale : RealizesAction S D (linearLabelAction (scalarLinearAction (n:=n) ω))) :
    ∃ W : MatUnit ι, RealizesAction S W (linearLabelAction (naturalSUAction σ g)) ∧
      FiniteFormExtension.IsUnitaryMatrix (W : Mat ι) ∧ Commute W D ∧
      ‖Matrix.trace (W : Mat ι)‖^2 =
        (4 : ℝ)^Module.finrank F
          (((g.val : Matrix (Fin n) (Fin n) F).mulVecLin)-LinearMap.id).ker := by
  obtain ⟨p,hp,hcomm⟩ := exists_commuting_correction S U D _ _ hact hscale
    (linearLabel_commute_scalar (naturalSUAction σ g) ω) (scalarLabel_fixedFree ω hω)
  let W := S.representative p * U
  let R : Matrix.unitaryGroup ι ℂ := ⟨S.representative p, S.unitary p⟩
  let T : Matrix.unitaryGroup ι ℂ := ⟨U,hU⟩
  have hW : FiniteFormExtension.IsUnitaryMatrix (W : Mat ι) := (R*T).property
  exact ⟨W,hp,hW,commute_of_projective_commute W D hcomm hD,
    su_norm_trace_sq hF σ g S W D ω hω hW hD hp hscale hcomm⟩

end
end AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer
