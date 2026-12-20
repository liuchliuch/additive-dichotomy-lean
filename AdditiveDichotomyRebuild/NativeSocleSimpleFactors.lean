import AdditiveDichotomyRebuild.NativeSocleSimpleFactorsOrbit

/-! The actual projective minimal normal subgroup in the finite-design
residual alternative is internally decomposed into mutually isomorphic
nonabelian simple normal factors. -/
namespace AdditiveDichotomyRebuild.NativeSocleSimpleFactors
open GateSemantics NativeCentralFittingResidual NativeCentralFittingResidualSocle
open NativeSocleSimpleFactorsBasic NativeSocleSimpleFactorsProduct NativeSocleSimpleFactorsOrbit
noncomputable section
set_option maxHeartbeats 1500000

/-- Every factor is an actual subgroup of the given group, and the
external direct-product equivalence is a genuine group equivalence. -/
def Factorization (H : Type*) [Group H] : Prop :=
  Nonempty (Factor H) ∧
  (∀ i : Factor H, i.val.Normal ∧ IsSimpleGroup i.val ∧ ¬ IsMulCommutative i.val) ∧
  (∀ i j : Factor H, Nonempty (i.val ≃* j.val)) ∧
  Nonempty (((i : Factor H) → i.val) ≃* H)

/-- Finite centerless characteristic simplicity yields the complete
homogeneous finite simple-factor decomposition. -/
theorem factorization {H : Type*} [Group H] [Finite H] [Nontrivial H]
    (hchar : ∀ K : Subgroup H, K.Characteristic → K = ⊥ ∨ K = ⊤)
    (hz : Subgroup.center H = ⊥) : Factorization H := by
  obtain ⟨hs,he⟩ := characteristically_simple_factors hchar hz
  exact ⟨inferInstance,hs,factors_isomorphic hchar hz,he⟩

variable {G : Type*} [Group G] [Fintype G]

/-- All structural inputs to the generic factorization theorem are
proved for every actual projective minimal normal subgroup of the source
residual group. No simple-factor premise is supplied by the caller. -/
theorem residual_minimal_normal_factorization (h : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N) : Factorization N := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.2.1
  apply factorization
  · intro K hK
    have := hK
    exact minimal_normal_characteristic_simple N hN K
  · exact minimal_normal_center_eq_bot h.2.2.2.1 N hN

/-- The residual structure together with its internally selected actual
projective minimal normal subgroup and its proved simple-factor product. -/
def SimpleFactorResidual : Prop :=
  SocleResidual (G := G) ∧
    ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ Factorization N

theorem simpleFactorResidual_of_socleResidual (h : SocleResidual (G := G)) :
    SimpleFactorResidual (G := G) := by
  obtain ⟨N,hN,hn,hmin,_hp,_hnonab⟩ := h.1.2.2.2.2
  have hminimal : MinimalNormal N := ⟨hN,hn,hmin⟩
  exact ⟨h,N,hminimal,residual_minimal_normal_factorization h.1 N hminimal⟩

/-- Original faithful moment-two source: a common physical Clifford frame
or a projective residual group with a fully constructed finite simple-factor
product, including the isomorphisms between its factors. -/
theorem moment_two_simple_factors_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    SimpleFactorResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_two_socle_residual_or_clifford ρ hf hd hm).imp simpleFactorResidual_of_socleResidual id

/-- The form/moment-three source gives the same complete elementary
simple-factor reduction. -/
theorem moment_three_simple_factors_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    SimpleFactorResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_three_socle_residual_or_clifford ρ hf hd B hBn hB hm).imp
    simpleFactorResidual_of_socleResidual id

end
end AdditiveDichotomyRebuild.NativeSocleSimpleFactors
