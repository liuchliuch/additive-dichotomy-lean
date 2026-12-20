import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherMoment

/-! The normalizer of a subgroup with a nonscalar averaging operator
bounds an actual irreducible fourth-moment constituent by its index. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis PSUOddHigher Representation Module
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem finrank_le_index_of_root_average_fixed
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) [IsIrreducible σ]
    {v : V} (hv : v ≠ 0) (J : Subgroup G) (hJ : ∀ g ∈ J, σ g v = v) :
    finrank ℂ V ≤ J.index := by
  classical
  let E : G ⧸ J → V := Quotient.lift (fun g : G => σ g v) (fun g k hgk => by
    have h := hJ (g⁻¹*k) ((QuotientGroup.leftRel_apply).mp hgk)
    calc
      σ g v = σ g (σ (g⁻¹*k) v) := by rw [h]
      _ = σ (g*(g⁻¹*k)) v := by
        rw [map_mul σ g (g⁻¹*k),Module.End.mul_apply]
      _ = σ k v := by rw [mul_inv_cancel_left])
  have hE := span_eq_top_of_irreducible_orbit σ hv E (fun g => ⟨QuotientGroup.mk g,rfl⟩)
  letI : Fintype (G ⧸ J) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ E) := by
    rw [←LinearMap.range_eq_top,Fintype.range_linearCombination,hE]
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card] at h
  exact h

section Average

variable {G ι Z : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Group Z] [Fintype Z]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : Z →* G)

/-- A fixed vector and an actually moved vector certify that the
ordinary matrix average is nonscalar. -/
theorem representedRootAverage_nonscalar_of_fixed_and_moved
    (v : ι → ℂ) (hv : v ≠ 0) (hfix : ∀ z, (ρ (β z)).val *ᵥ v = v)
    (hmove : ∃ z : Z, ∃ w : ι → ℂ, (ρ (β z)).val *ᵥ w ≠ w) :
    ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1 := by
  classical
  have hCard : (Fintype.card Z : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : representedRootAverage ρ β *ᵥ v = v := by
    rw [representedRootAverage,Matrix.smul_mulVec,Matrix.sum_mulVec]
    simp only [hfix,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,inv_mul_cancel₀ hCard,one_smul]
  have hAbsorb (z : Z) : (ρ (β z)).val * representedRootAverage ρ β = representedRootAverage ρ β := by
    unfold representedRootAverage
    rw [Matrix.mul_smul,Matrix.mul_sum]
    have h (u : Z) : (ρ (β z)).val * (ρ (β u)).val = (ρ (β (z*u))).val := by
      rw [map_mul,map_mul]
      rfl
    simp only [h]
    exact congrArg ((Fintype.card Z : ℂ)⁻¹ • ·)
      ((Equiv.mulLeft z).bijective.sum_comp (fun u : Z => (ρ (β u)).val))
  intro c hc
  have h1 : c = 1 := by
    apply smul_left_injective ℂ hv
    rw [hc,Matrix.smul_mulVec,Matrix.one_mulVec] at hV
    simpa only [one_smul] using hV
  rw [h1,one_smul] at hc
  obtain ⟨z,w,hw⟩ := hmove
  have hz := hAbsorb z
  rw [hc,mul_one] at hz
  exact hw (by rw [hz,Matrix.one_mulVec])

end Average

section Moment

variable {G ι Z : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  [Group Z] [Fintype Z]

/-- In the ordinary branch the full trace-zero constituent has
degree exactly the square of the original degree minus one. -/
theorem ordinaryMoment_degree_sq_le_rootNormalizer_index
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 2 ≤ Fintype.card ι)
    (β : Z →* G) (J : Subgroup G)
    (hN : ∀ g ∈ J, ∃ e : Equiv.Perm Z, ∀ z, g*β z*g⁻¹ = β (e z))
    (hn : ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    Fintype.card ι^2-1 ≤ J.index := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let v := traceFree (representedRootAverage ρ β)
  have hv : v ≠ 0 := by
    intro h
    have he : v.val = 0 := congrArg Subtype.val h
    exact hn _ (sub_eq_zero.mp he)
  let τ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
  letI : IsIrreducible τ := traceZero_irreducible ρ hd hm
  have hF (g : G) (hg : g ∈ J) : τ g v = v := by
    obtain ⟨e,he⟩ := hN g hg
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g
      (traceFree (representedRootAverage ρ β)).val = v.val
    rw [traceFree_conjugation,representedRootAverage_conjugation ρ β β g e he]
  have h := finrank_le_index_of_root_average_fixed τ hv J hF
  change finrank ℂ (TraceZero ι) ≤ J.index at h
  rwa [finrank_traceZero] at h

/-- The actual ordinary or form-normalized fourth moment bounds the
dimension using any specified subgroup of the true average stabilizer. -/
theorem fourthMoment_degree_le_rootNormalizer_index
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hd : 3 ≤ Fintype.card ι)
    (β : Z →* G) (J : Subgroup G)
    (hN : ∀ g ∈ J, ∃ e : Equiv.Perm Z, ∀ z, g*β z*g⁻¹ = β (e z))
    (hn : ∀ c : ℂ, representedRootAverage ρ β ≠ c • 1)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2 ∨
      ∃ T : Mat ι, T ≠ 0 ∧ (∀ g, (ρ g).val*T*(ρ g).val.transpose = T) ∧
        FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    Fintype.card ι * (Fintype.card ι-1)-2 ≤ 2*J.index := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let T₀ := representedRootAverage ρ β
  let v := traceFree T₀
  have hv : v ≠ 0 := by
    intro h
    have he : v.val = 0 := congrArg Subtype.val h
    exact hn _ (sub_eq_zero.mp he)
  have hF (g : G) (hg : g ∈ J) :
      conjugationRepresentation (matrixUnitHom ρ) g v.val = v.val := by
    obtain ⟨e,he⟩ := hN g hg
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree T₀).val = _
    rw [traceFree_conjugation,representedRootAverage_conjugation ρ β β g e he]
  rcases hm with h2 | ⟨T,hT,hBT,h3⟩
  · let τ := (traceZeroSubrepresentation (matrixUnitHom ρ)).toRepresentation
    letI : IsIrreducible τ := traceZero_irreducible ρ (by omega) h2
    have h := finrank_le_index_of_root_average_fixed τ hv J (fun g hg => Subtype.ext (hF g hg))
    change finrank ℂ (TraceZero ι) ≤ J.index at h
    rw [finrank_traceZero] at h
    have hsq : Fintype.card ι ^ 2 = Fintype.card ι * (Fintype.card ι-1)+Fintype.card ι := by
      have he : Fintype.card ι-1+1 = Fintype.card ι := by omega
      calc
        Fintype.card ι^2=Fintype.card ι*Fintype.card ι := pow_two _
        _ = Fintype.card ι*(Fintype.card ι-1+1) := congrArg (Fintype.card ι*·) he.symm
        _ = Fintype.card ι*(Fintype.card ι-1)+Fintype.card ι := by
          rw [Nat.mul_add,Nat.mul_one]
    omega
  · obtain ⟨hU,hs⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) T hT hBT h3
    let B := hU.unit
    have hBval : (B : Mat ι)=T := hU.unit_spec
    have hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι) := by
      simpa only [hBval] using hBT
    obtain ⟨s,hs,hsB⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        (B : Mat ι).transpose = s • (B : Mat ι) := by
      rw [hBval]
      rcases hs with h | h
      · exact ⟨1,Or.inl rfl,by simpa only [one_smul] using h⟩
      · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_smul] using h⟩
    let W := formFixedTracelessSubrep (matrixUnitHom ρ) B hB
    letI : IsIrreducible W.toRepresentation :=
      formFixedTraceless_irreducible_of_moment_three ρ hd B hs hsB hB h3
    have hvW : v.val ∈ W.toSubmodule := by
      apply (mem_formFixedTraceless B _).mpr
      refine ⟨v.property,?_⟩
      change formAdjoint B (T₀ - (Matrix.trace T₀ / (Fintype.card ι : ℂ)) • 1) =
        T₀ - (Matrix.trace T₀ / (Fintype.card ι : ℂ)) • 1
      have hAvg : formAdjoint B T₀=T₀ := representedRootAverage_formAdjoint ρ β B hB
      rw [map_sub,map_smul,hAvg,formAdjoint_one]
    let x : W.toSubmodule := ⟨v.val,hvW⟩
    have hx : x ≠ 0 := by
      intro hx₀
      apply hv
      apply Subtype.ext
      have he : x.val=(0:Mat ι) := congrArg (fun y : W.toSubmodule => y.val) hx₀
      change v.val=0 at he
      simpa only [Submodule.coe_zero] using he
    have hW := finrank_le_index_of_root_average_fixed W.toRepresentation hx J
      (fun g hg => Subtype.ext (hF g hg))
    change finrank ℂ (formFixedTraceless B) ≤ J.index at hW
    have hs₂ : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h := finrank_formFixedTraceless B hs₂ hsB
    let d := Fintype.card ι
    have h1 : 1 ≤ d := by omega
    have h₂ : 2 ≤ d*(d-1) := by
      have h₃ : 3*2 ≤ d*(d-1) := Nat.mul_le_mul hd (by omega)
      omega
    have hRank (ε : ℕ) (hε : ε = d+1 ∨ ε = d-1)
        (hsε : (ε : ℂ) = (d:ℂ)+s) :
        2 * finrank ℂ (formFixedTraceless B) = d*ε-2 := by
      have he : 2 ≤ d*ε := by
        rcases hε with rfl | rfl
        · exact h₂.trans (Nat.mul_le_mul_left _ (by omega))
        · exact h₂
      apply Nat.cast_injective (R := ℂ)
      push_cast [Nat.cast_sub he]
      rw [hsε,h]
      ring
    have hLow : d*(d-1)-2 ≤ 2*finrank ℂ (formFixedTraceless B) := by
      rcases hs with rfl | rfl
      · rw [hRank (d+1) (Or.inl rfl) (by push_cast <;> ring)]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) _
      · rw [hRank (d-1) (Or.inr rfl) (by push_cast [Nat.cast_sub h1] <;> ring)]
    exact hLow.trans (Nat.mul_le_mul_left 2 hW)

end Moment
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
