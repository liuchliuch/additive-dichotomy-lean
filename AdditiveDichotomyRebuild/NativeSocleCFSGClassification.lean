import AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
import AdditiveDichotomyRebuild.NativeAxiomFiniteGroupInputs

/-! Actual CFSG classification of the simple factors constructed from the
source residual group. The external theorem and TauCeti's existing universe-transfer theorem
are applied to an actual factor, then transported to the full homogeneous
direct product. No classification
certificate or oracle is supplied by the caller. -/
namespace AdditiveDichotomyRebuild.NativeSocleCFSGClassification
open GateSemantics NativeCentralFittingResidual NativeCentralFittingResidualSocle
open NativeSocleSimpleFactors NativeSocleSimpleFactorsProduct NativeSocleCFSGUniverse
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Universe-polymorphic use of Axiom Math's actual classification theorem.
The finite source group itself is isomorphic to a group on the CFSG list. -/
theorem finite_simple_classified (H : Type*) [Group H] [Finite H] [IsSimpleGroup H] :
    ∃ c : TauCeti.CFSGIndex, Nonempty (H ≃* c.Group) := by
  exact NativeAxiomFiniteGroupInputs.finite_simple_classified H

/-- The actual elementary factorization, together with one common CFSG
catalogue group for every factor and an actual direct-power equivalence. -/
def CataloguedFactorization (H : Type*) [Group H] : Prop :=
  Factorization H ∧ ∃ c : TauCeti.CFSGIndex,
    IsSimpleGroup c.Group ∧ ¬ IsMulCommutative c.Group ∧
    (∀ i : Factor H, Nonempty (i.val ≃* c.Group)) ∧
      Nonempty ((Factor H → c.Group) ≃* H)

/-- Apply CFSG once to an actual simple factor, transport across the
internally proved factor isomorphisms, and assemble the actual power. -/
theorem cataloguedFactorization_of_factorization {H : Type*} [Group H] [Finite H]
    (h : Factorization H) : CataloguedFactorization H := by
  have hParts := h
  obtain ⟨hne,hs,hi,_⟩ := hParts
  obtain ⟨i₀⟩ := hne
  letI : IsSimpleGroup i₀.val := (hs i₀).2.1
  obtain ⟨c,⟨e₀⟩⟩ := finite_simple_classified i₀.val
  have hclass (i : Factor H) : Nonempty (i.val ≃* c.Group) :=
    (hi i i₀).map (fun e => e.trans e₀)
  exact ⟨h,c,e₀.symm.isSimpleGroup,nonabelian_of_mulEquiv e₀ (hs i₀).2.2,
    hclass,common_factor_power h hclass⟩

variable {G : Type*} [Group G] [Fintype G]

/-- CFSG is applied to the actual minimal normal subgroup of the actual
projective residual source, with every simple-factor premise proved by
the existing source factorization theorem. -/
theorem residual_minimal_normal_cfsg_factorization (h : ResidualStructure (G := G))
    (N : Subgroup (G ⧸ Subgroup.center G)) (hN : MinimalNormal N) :
    CataloguedFactorization N :=
  cataloguedFactorization_of_factorization (residual_minimal_normal_factorization h N hN)

/-- The projective residual source with its internally selected minimal
normal subgroup now explicitly classified by actual CFSG catalogue groups. -/
def CFSGResidual : Prop :=
  SocleResidual (G := G) ∧
    ∃ N : Subgroup (G ⧸ Subgroup.center G), MinimalNormal N ∧ CataloguedFactorization N

/-- Preserve the actual residual subgroup while adding the CFSG conclusion. -/
theorem cfsgResidual_of_simpleFactorResidual (h : SimpleFactorResidual (G := G)) :
    CFSGResidual (G := G) := by
  obtain ⟨hR,N,hN,hF⟩ := h
  exact ⟨hR,N,hN,cataloguedFactorization_of_factorization hF⟩

/-- The original faithful unitary moment-two source reaches actual CFSG
catalogue factors or one common physical Clifford frame. -/
theorem moment_two_cfsg_factors_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card (Bits n))
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2) :
    CFSGResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_two_simple_factors_or_clifford ρ hf hd hm).imp cfsgResidual_of_simpleFactorResidual id

/-- The original form/moment-three source reaches the same actual CFSG
catalogue decomposition, without requiring a factor classification input. -/
theorem moment_three_cfsg_factors_or_clifford {n : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Bits n) ℂ) (hf : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card (Bits n)) (B : QubitMatrix n) (hBn : B ≠ 0)
    (hB : ∀ g, (ρ g).val * B * (ρ g).val.transpose = B)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 3) :
    CFSGResidual (G := G) ∨
      ∃ W : Matrix.unitaryGroup (Bits n) ℂ,
        ∀ g : G, IsCliffordUnitary (W.val.conjTranspose * (ρ g).val * W.val) :=
  (moment_three_simple_factors_or_clifford ρ hf hd B hBn hB hm).imp
    cfsgResidual_of_simpleFactorResidual id

end
end AdditiveDichotomyRebuild.NativeSocleCFSGClassification
