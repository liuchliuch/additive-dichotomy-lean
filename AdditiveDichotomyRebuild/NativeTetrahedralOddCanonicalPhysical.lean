import AdditiveDichotomyRebuild.NativeTetrahedralCubicOrientation
import AdditiveDichotomyRebuild.NativeTetrahedralOddCanonicalCharges
import AdditiveDichotomyRebuild.NativeTetrahedralPlacedWeilCore
import AdditiveDichotomyRebuild.NativeCyclicWeilUnitarize

/-! Reassemble the ordinary charge matches and the two physical gauge
rows to compare the actual odd width with the canonical placed core. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation Matrix Module
open NativeWeilFusionCapacity NativeDihedralSocleExtraction
open NativeCanonicalWeilCenter NativeCanonicalWeilTypes NativeCyclicChargeNormalizer
open NativeParityTranspositionTrace NativeTetrahedral.BlockAlignment FiniteMomentCommutant
open NativePhysicalV4Sector (oddLogicalUnitary)
open CFSG.LieType.Universal.Unitary
open OneSitePauliAlgebra (pauliX pauliY pauliZ)
open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private theorem charge_fourier_equivariance {Γ : Type*} {V : Type} [Group Γ]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Γ V)
    (D : Module.End ℂ V) (hD : D^3=1) (hσ : ∀ g, Commute D (σ g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3) (g : Γ) (x : V) (i : Fin 3) :
    cubicChargeFourierEquiv D hD w hw (σ g x) i =
      (eigenspaceSubrepresentation σ D hσ (w^i.val)).toRepresentation g
        (cubicChargeFourierEquiv D hD w hw x i) := by
  apply Subtype.ext
  exact congrArg (fun T : Module.End ℂ V => T x)
    (commute_cubic_projection (hσ g).symm (w^i.val)).eq.symm

/-- Fourier assembly for distinct source and target coordinate spaces. -/
theorem equiv_of_three_cubic_eigenspaces {Γ : Type*} {V W : Type} [Group Γ]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ Γ V) (ρ : Representation ℂ Γ W)
    (D : Module.End ℂ V) (A : Module.End ℂ W) (hD : D^3=1) (hA : A^3=1)
    (hσ : ∀ g, Commute D (σ g)) (hρ : ∀ g, Commute A (ρ g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      (eigenspaceSubrepresentation σ D hσ (w^i.val)).toRepresentation
      (eigenspaceSubrepresentation ρ A hρ (w^i.val)).toRepresentation)) :
    Nonempty (Representation.Equiv σ ρ) := by
  classical
  let E (i : Fin 3) := (h i).some
  let X := cubicChargeFourierEquiv D hD w hw
  let Y := cubicChargeFourierEquiv A hA w hw
  let L := (X.trans (LinearEquiv.piCongrRight (fun i => (E i).toLinearEquiv))).trans Y.symm
  have hL (x : V) (i : Fin 3) : Y (L x) i = E i (X x i) := by
    let Z := LinearEquiv.piCongrRight (fun i => (E i).toLinearEquiv)
    change Y (Y.symm (Z (X x))) i = _
    calc
      _ = Z (X x) i := congrFun (Y.apply_symm_apply (Z (X x))) i
      _ = _ := rfl
  refine ⟨Representation.Equiv.mk L (fun g => ?_)⟩
  apply LinearMap.ext
  intro x
  apply Y.injective
  funext i
  change Y (L (σ g x)) i = Y (ρ g (L x)) i
  let P := (eigenspaceSubrepresentation σ D hσ (w^i.val)).toRepresentation
  let Q := (eigenspaceSubrepresentation ρ A hρ (w^i.val)).toRepresentation
  calc
    _ = E i (X (σ g x) i) := hL _ _
    _ = E i (P g (X x i)) := congrArg (fun y => E i y)
      (charge_fourier_equivariance σ D hD hσ w hw g x i)
    _ = Q g (E i (X x i)) := IntertwiningMap.isIntertwining P Q (E i).toIntertwiningMap g _
    _ = Q g (Y (L x) i) := congrArg (Q g) (hL x i).symm
    _ = _ := (charge_fourier_equivariance ρ A hA hρ w hw g (L x) i).symm

private def oddGaugeProduct {n : ℕ} (hn : Odd n) :
    State n ≃ₗ[ℂ] (parityLabels n 0→ℂ) × (parityLabels n 0→ℂ) where
  toFun x := (oddGaugeRead hn 0 x,oddGaugeRead hn 1 x)
  invFun y := oddGaugeWrite hn 0 y.1+oddGaugeWrite hn 1 y.2
  left_inv x := by
    apply sub_eq_zero.mp
    apply oddGaugeRead_all_zero hn
    intro a
    simp only [map_sub,map_add,oddGaugeRead_write]
    fin_cases a <;> simp
  right_inv y := by
    apply Prod.ext <;> simp [oddGaugeRead_write]
  map_add' x y := by apply Prod.ext <;> exact (oddGaugeRead hn _).map_add x y
  map_smul' c x := by apply Prod.ext <;> exact (oddGaugeRead hn _).map_smul c x

private def oddGaugeProductEquiv (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) :
    Representation.Equiv (matrixRepresentation (widthGroup G n).subtype)
      ((oddLogicalEuclideanAction G n hG).prod (oddLogicalEuclideanAction G n hG)) :=
  let E : EuclideanSpace ℂ (parityLabels n 0) ≃ₗ[ℂ] (parityLabels n 0→ℂ) :=
    WithLp.linearEquiv 2 ℂ _
  Representation.Equiv.mk ((oddGaugeProduct hn).trans (LinearEquiv.prodCongr E.symm E.symm)) (fun g => by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · apply E.injective
      exact oddGaugeRead_width_action G hn hG g 0 x
    · apply E.injective
      exact oddGaugeRead_width_action G hn hG g 1 x)

/-- Match the entire actual odd physical core to the conjugated
placed canonical core, after the shared charge reparameterization. -/
theorem oddCanonicalPhysical_equiv_of_charges
    {Γ : Type} [Group Γ] (G : GateLibrary) {m : ℕ} (hn : Odd (m+1))
    (hG : ∀ g, Fixed (G.matrix g)) (u : Γ →* widthGroup G (m+1))
    (ρ : Γ →* AmbientGroup m) (W : AmbientGroup (m+1))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      ((oddChargeRepresentation G hn hG (w^i.val)).comp u)
      (actualCubicChargeAction ρ hρ (w^i.val)))) :
    Nonempty (Representation.Equiv
      (matrixRepresentation ((widthGroup G (m+1)).subtype.comp u))
      (matrixRepresentation (conjugatedPlacedCore ρ W))) := by
  classical
  let σ := (oddLogicalEuclideanAction G (m+1) hG).comp u
  let D := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let C := collectiveOperator canonicalCubicUnary m
  have hσ (g : Γ) : Commute D (σ g) := by
    have he := congrArg (fun B : OddLogicalMatrix (m+1) => B.toEuclideanLin)
      (oddLogicalWidth_commutes_cubic G hn hG (u g)).eq
    let A : OddLogicalMatrix (m+1) :=
      (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) (m+1) (u g)).val
    change D.comp A.toEuclideanLin = A.toEuclideanLin.comp D
    simpa only [D,A,Matrix.toEuclideanLin,Matrix.toLpLin_mul_same] using he
  have hC : C^3=1 := by
    rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  have hρ' (g : Γ) : Commute C (matrixRepresentation ρ g) := by
    exact (hρ g).map ((Matrix.toLinAlgEquiv').toMonoidHom.comp (Units.coeHom _))
  have hmatch (i : Fin 3) : Nonempty (Representation.Equiv
      (eigenspaceSubrepresentation σ D hσ (w^i.val)).toRepresentation
      (eigenspaceSubrepresentation (matrixRepresentation ρ) C hρ' (w^i.val)).toRepresentation) := by
    let b := (oddLogicalChargeCoordinateEquiv G hn hG (w^i.val)).symm
    let e : Representation.Equiv
        (eigenspaceSubrepresentation σ D hσ (w^i.val)).toRepresentation
        ((oddChargeRepresentation G hn hG (w^i.val)).comp u) :=
      Representation.Equiv.mk b.toLinearEquiv (fun g => b.toIntertwiningMap.isIntertwining' (u g))
    exact ⟨e.trans (h i).some⟩
  obtain ⟨E⟩ := equiv_of_three_cubic_eigenspaces σ (matrixRepresentation ρ) D C
    (oddLogicalCubic_euclidean_cube hn) hC hσ hρ' w hw hmatch
  let e₀ := oddGaugeProductEquiv G hn hG
  let e₁ : Representation.Equiv
      (matrixRepresentation ((widthGroup G (m+1)).subtype.comp u)) (Representation.prod σ σ) :=
    Representation.Equiv.mk e₀.toLinearEquiv (fun g => e₀.toIntertwiningMap.isIntertwining' (u g))
  let e₂ : Representation.Equiv (Representation.prod σ σ)
      ((matrixRepresentation ρ).prod (matrixRepresentation ρ)) :=
    Representation.Equiv.mk (LinearEquiv.prodCongr E.toLinearEquiv E.toLinearEquiv) (fun g => by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · exact LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) x.1
      · exact LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) x.2)
  exact ⟨(e₁.trans e₂).trans (conjugatedPlacedCore_equiv_doubled ρ W).symm⟩

/-- Comparison of the ordinary physical matrix groups can be chosen
unitary. Each original core matrix is matched on the same parameters. -/
theorem exists_unitary_oddCanonicalPhysical_match {Γ : Type} [Group Γ]
    (G : GateLibrary) {m : ℕ} (hn : Odd (m+1))
    (hG : ∀ g, Fixed (G.matrix g)) (u : Γ →* widthGroup G (m+1))
    (ρ : Γ →* AmbientGroup m) (W : AmbientGroup (m+1))
    (hρ : ∀ g, Commute (cubicChargeUnit m) (ρ g))
    (hQ : ∀ g, GateSemantics.IsUnitary ((conjugatedPlacedCore ρ W) g).val)
    (w : ℂ) (hw : IsPrimitiveRoot w 3)
    (h : ∀ i : Fin 3, Nonempty (Representation.Equiv
      ((oddChargeRepresentation G hn hG (w^i.val)).comp u)
      (actualCubicChargeAction ρ hρ (w^i.val)))) :
    ∃ C : AmbientGroup (m+1), GateSemantics.IsUnitary C.val ∧
      ∀ g, conjugationHom C (u g).val = conjugatedPlacedCore ρ W g := by
  obtain ⟨E⟩ := oddCanonicalPhysical_equiv_of_charges G hn hG u ρ W hρ w hw h
  let A : AmbientGroup (m+1) := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv E.toLinearEquiv)
  have hAL : Matrix.toLinAlgEquiv' A.val = E.toLinearEquiv.toLinearMap :=
    congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv E.toLinearEquiv))
  let U (g : Γ) := (u g).val
  let V := conjugatedPlacedCore ρ W
  have hA (g : Γ) : A * U g = V g * A := by
    apply Units.ext
    apply Matrix.toLinAlgEquiv'.injective
    simp only [Units.val_mul,map_mul]
    rw [hAL]
    change E.toLinearEquiv.toLinearMap.comp (matrixRepresentation ((widthGroup G (m+1)).subtype.comp u) g)
      = (matrixRepresentation V g).comp E.toLinearEquiv.toLinearMap
    exact E.toIntertwiningMap.isIntertwining' g
  obtain ⟨C,hC,hInter⟩ := exists_unitary_intertwiner U V
    (fun g => widthGroup_isUnitary (u g).property) hQ A hA
  refine ⟨C,hC,fun g => ?_⟩
  change C*U g*C⁻¹=V g
  rw [hInter,mul_inv_cancel_right]

end
end AdditiveDichotomyRebuild.NativeTetrahedral
