import AdditiveDichotomyRebuild.Reconstruction.NormalSumEquivariance

/-!
# The summation isomorphism for a direct sum of translates

Given an `OrbitDirectChain`, addition identifies the product of the initial
subspace `Q` and the translates of `P` with their sum. If `H` is normal
and both `P` and `Q` are `H`-invariant, this isomorphism intertwines the
coordinatewise restricted action of `H` with the ambient action.
-/
namespace AdditiveDichotomyRebuild.NormalInvariantTransport

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

theorem orbitDirectChain_external_equiv_sum
    (ρ : G →* (V ≃ₗ[K] V)) (P Q R : Submodule K V) (gs : List G)
    (hc : OrbitDirectChain ρ P Q gs R) :
    ∃ e : (Q × OrbitFactors ρ P gs) ≃ₗ[K] R,
      ∀ q x, (e (q, x) : V) = (q : V) + orbitFactorSum ρ P gs x := by
  induction hc with
  | nil Q =>
    refine ⟨prodBottomEquiv Q, ?_⟩
    intro q x
    change (q : V) = (q : V) + x.val
    have hx : x.val = 0 := x.property
    rw [hx, add_zero]
  | @cons Q R g gs hdis hrest ih =>
    obtain ⟨e, he⟩ := ih
    let f : (Q × OrbitFactors ρ P (g :: gs)) ≃ₗ[K] R :=
      (LinearEquiv.prodAssoc K Q (translate ρ g P)
        (OrbitFactors ρ P gs)).symm.trans
          ((LinearEquiv.prodCongr (binarySumEquiv Q (translate ρ g P) hdis)
            (LinearEquiv.refl K (OrbitFactors ρ P gs))).trans e)
    refine ⟨f, ?_⟩
    intro q x
    change (e (binarySumEquiv Q (translate ρ g P) hdis (q, x.1), x.2) : V) = _
    rw [he, binarySumEquiv_apply]
    simp only [orbitFactorSum]
    exact add_assoc _ _ _

theorem orbitDirectChain_external_equiv_equivariant
    (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
    (hnormal : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)
    (P Q R : Submodule K V) (hP : IsInvariant ρ H P)
    (hQ : IsInvariant ρ H Q) (gs : List G)
    (hc : OrbitDirectChain ρ P Q gs R) :
    ∃ e : (Q × OrbitFactors ρ P gs) ≃ₗ[K] R,
      ∀ (h : H) (q : Q) (x : OrbitFactors ρ P gs),
        (e (restrictedAction ρ H Q hQ h q,
          orbitFactorAction ρ H hnormal P hP h gs x) : V) =
            ρ h.val (e (q, x) : V) := by
  obtain ⟨e, he⟩ := orbitDirectChain_external_equiv_sum ρ P Q R gs hc
  refine ⟨e, ?_⟩
  intro h q x
  rw [he, he]
  exact initialAndOrbitSum_equivariant ρ H hnormal P Q hP hQ h gs q x

end AdditiveDichotomyRebuild.NormalInvariantTransport
