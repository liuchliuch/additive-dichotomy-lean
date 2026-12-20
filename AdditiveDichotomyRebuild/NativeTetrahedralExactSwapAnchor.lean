import AdditiveDichotomyRebuild.NativeTetrahedralOddSwapTrace
import AdditiveDichotomyRebuild.NativeTetrahedralPermutationProjection
import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeScalars
import AdditiveDichotomyRebuild.NativeTetrahedralAlignedBlockCores
import AdditiveDichotomyRebuild.NativePhysicalV4ActualJointRepresentation

/-! Once two original conjugation actions agree on the canonical
ordinary core, their physical swaps agree without sector phases. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Module FiniteMomentCommutant NativeWeilFusionCapacity
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParityTranspositionTrace NativePhysicalV4Sector NativeTetrahedral
open NativeDihedralSocleExtraction (WidthResidual)
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def oddLogicalRestrictionLin (n : ℕ) : QubitMatrix n →ₗ[ℂ] OddLogicalMatrix n where
  toFun := tensorZParityRestriction 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oddLogicalRestrictionEnd (n : ℕ) :
    QubitMatrix n →ₗ[ℂ] Module.End ℂ (EuclideanSpace ℂ (parityLabels n 0)) :=
  Matrix.toEuclideanLin.toLinearMap.comp (oddLogicalRestrictionLin n)

private theorem pow_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (ζ : ℂ) {x : V} (hx : x ∈ D.eigenspace ζ) (m : ℕ) :
    (D^m) x = ζ^m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,Module.End.mem_eigenspace_iff.mp hx,
      smul_smul,pow_succ]

/-- The actual physical gauge span compresses to scalars on every
literal odd logical cubic charge. -/
theorem gaugeSpan_scalar_on_oddLogicalCharge {n : ℕ} (hn : Odd n) (ζ : ℂ)
    (A : QubitMatrix n) (hA : A ∈ gaugeSpan n) :
    ∃ z : ℂ, ∀ x ∈ Module.End.eigenspace (oddLogicalCubic hn).toEuclideanLin ζ,
      (tensorZParityRestriction 0 A).toEuclideanLin x=z • x := by
  let C : Module.End ℂ (EuclideanSpace ℂ (parityLabels n 0)) :=
    (oddLogicalCubic hn).toEuclideanLin
  let f := oddLogicalRestrictionEnd n
  change ∃ z : ℂ, ∀ x ∈ C.eigenspace ζ, f A x=z • x
  change A ∈ Submodule.span ℂ (Set.range (collectiveTetrahedral n)) at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨u,rfl⟩ := hA
    obtain ⟨P,j,hP⟩ := oddGauge_collectiveTetrahedral_power hn u
    refine ⟨P 0 0*ζ^j,fun x hx => ?_⟩
    change (tensorZParityRestriction 0 (collectiveTetrahedral n u)).toEuclideanLin x=_
    rw [parityRestriction_of_gauge_kronecker hn _ _ _ hP,map_smul,LinearMap.smul_apply,
      Matrix.toEuclideanLin,Matrix.toLpLin_pow,pow_eigenspace C ζ hx,smul_smul]
  | zero =>
    exact ⟨0,by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨z,hz⟩ := hA
    obtain ⟨w,hw⟩ := hB
    refine ⟨z+w,fun x hx => ?_⟩
    rw [map_add,LinearMap.add_apply,hz x hx,hw x hx,add_smul]
  | smul c A _ hA =>
    obtain ⟨z,hz⟩ := hA
    refine ⟨c*z,fun x hx => ?_⟩
    rw [map_smul,LinearMap.smul_apply,hz x hx,smul_smul]

private theorem fixed_units_mul {n : ℕ} (A B : AmbientGroup n)
    (hA : Fixed A.val) (hB : Fixed B.val) : Fixed (A*B).val :=
  ⟨hA.1.mul_right hB.1,hA.2.1.mul_right hB.2.1,hA.2.2.mul_right hB.2.2⟩

private theorem fixed_units_inv {n : ℕ} (A : AmbientGroup n)
    (hA : Fixed A.val) : Fixed (A⁻¹).val :=
  ⟨hA.1.units_inv_right,hA.2.1.units_inv_right,hA.2.2.units_inv_right⟩

private theorem oddLogicalUnitHom_injective {n : ℕ} (hn : Odd n) :
    Function.Injective (oddLogicalUnitHom hn) := by
  intro x y hxy
  apply Units.ext
  have h := congrArg (fun z : AmbientGroup n => tensorZParityRestriction 0 z.val) hxy
  change tensorZParityRestriction 0 (oddLogicalLift hn x.val) =
    tensorZParityRestriction 0 (oddLogicalLift hn y.val) at h
  simpa only [oddLogicalLift_restriction] using h

private theorem exists_oddLogicalUnit_of_fixed {n : ℕ} (hn : Odd n) (u : AmbientGroup n)
    (hu : Fixed u.val) :
    ∃ x : MatUnit (parityLabels n 0), oddLogicalUnitHom hn x = u ∧
      Commute (oddLogicalCubic hn) x.val := by
  obtain ⟨A,hA,hComm⟩ := (fixed_iff_oddLogicalLift_cubic_commutant hn u.val).mp hu
  obtain ⟨B,hB,_⟩ := (fixed_iff_oddLogicalLift_cubic_commutant hn (u⁻¹).val).mp
    (fixed_units_inv u hu)
  have he (L M : OddLogicalMatrix n) (h : oddLogicalLift hn L=oddLogicalLift hn M) : L=M := by
    simpa only [oddLogicalLift_restriction] using congrArg (tensorZParityRestriction 0) h
  have hAB : A*B=1 := by
    apply he
    rw [oddLogicalLift_mul,oddLogicalLift_one,←hA,←hB]
    exact u.val_inv
  have hBA : B*A=1 := by
    apply he
    rw [oddLogicalLift_mul,oddLogicalLift_one,←hA,←hB]
    exact u.inv_val
  exact ⟨⟨A,B,hAB,hBA⟩,Units.ext hA.symm,hComm⟩

/-- A gauge-compatible ambient conjugacy cannot change an actual
physical transposition whose canonical core conjugation it preserves. -/
theorem commute_physical_swap_of_exact_core_action {J : Type*} [Group J] {n : ℕ}
    (hn : Odd n) (hn₄ : 4≤n) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (ρ : J →* AmbientGroup n) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hDim : Module.finrank ℂ (commutant (matrixRepresentation ρ))=12)
    (C : AmbientGroup n) (hC : Fixed C.val) {a b : Fin n} (hab : a ≠ b)
    (hCompare : ∀ g,
      conjugationHom (conjugationHom C (physicalPermutationHom n (Equiv.swap a b))) (ρ g) =
      conjugationHom (physicalPermutationHom n (Equiv.swap a b)) (ρ g)) :
    Commute C (physicalPermutationHom n (Equiv.swap a b)) := by
  let U := physicalPermutationHom n (Equiv.swap a b)
  let X := U⁻¹ * (conjugationHom C U)
  have hU : Fixed U.val := fixed_physicalPermutation _
  have hX : Fixed X.val := fixed_units_mul U⁻¹ (conjugationHom C U) (fixed_units_inv U hU)
    (fixed_units_mul (C*U) C⁻¹ (fixed_units_mul C U hC hU) (fixed_units_inv C hC))
  have hXGauge : X.val ∈ gaugeSpan n := by
    have he := coreCommutant_eq_gaugeSpan ρ hρ
      (hDim.trans (gaugeSpan_finrank_eq_twelve_of_core hn₄ ρ hρ hDim).symm)
    rw [←he]
    apply (mem_coreCommutant_iff _ _).mpr
    intro g
    have hx : X*ρ g*X⁻¹=ρ g := calc
      _ = U⁻¹ * (conjugationHom (conjugationHom C U) (ρ g)) * U := by
        change (U⁻¹*(C*U*C⁻¹))*ρ g*(U⁻¹*(C*U*C⁻¹))⁻¹ =
          U⁻¹*((C*U*C⁻¹)*ρ g*(C*U*C⁻¹)⁻¹)*U
        group
      _ = U⁻¹ * (conjugationHom U (ρ g)) * U := by rw [hCompare]
      _ = _ := by
        change U⁻¹*(U*ρ g*U⁻¹)*U=ρ g
        group
    exact congrArg Units.val ((mul_inv_eq_iff_eq_mul.mp hx).symm)
  obtain ⟨L,hL,hLC⟩ := exists_oddLogicalUnit_of_fixed hn C hC
  obtain ⟨Y,hY,_⟩ := exists_oddLogicalUnit_of_fixed hn X hX
  obtain ⟨P,hP,_⟩ := exists_oddLogicalUnit_of_fixed hn U hU
  have hPv : P.val=oddLogicalSwap a b := by
    have h := congrArg (fun x : AmbientGroup n => tensorZParityRestriction 0 x.val) hP
    change tensorZParityRestriction 0 (oddLogicalLift hn P.val) = _ at h
    simpa only [oddLogicalLift_restriction, U, physicalPermutationHom_val, oddLogicalSwap] using h
  have hYv : Y.val=tensorZParityRestriction 0 X.val := by
    have h := congrArg (fun x : AmbientGroup n => tensorZParityRestriction 0 x.val) hY
    change tensorZParityRestriction 0 (oddLogicalLift hn Y.val) = _ at h
    simpa only [oddLogicalLift_restriction] using h
  have hRel : C*U=U*X*C := by
    change C*U=U*(U⁻¹*(C*U*C⁻¹))*C
    group
  have hLRel : L*P=P*Y*L := by
    apply oddLogicalUnitHom_injective hn
    rw [map_mul,map_mul,map_mul,hL,hP,hY]
    exact hRel
  let W := EuclideanSpace ℂ (parityLabels n 0)
  let e : OddLogicalMatrix n ≃ₐ[ℂ] Module.End ℂ W := Matrix.toLpLinAlgEquiv 2
  let «λ» := LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map e.toMonoidHom L)
  have hCom : Commute (oddLogicalCubic hn).toEuclideanLin «λ».toLinearMap := hLC.map e
  have hPhase (j : Fin 3) : ∃ z : ℂ, ∀ x ∈
      Module.End.eigenspace (oddLogicalCubic hn).toEuclideanLin (ζ^j.val),
      «λ» ((oddLogicalSwap a b).toEuclideanLin x) =
        z • (oddLogicalSwap a b).toEuclideanLin («λ» x) := by
    obtain ⟨z,hz⟩ := gaugeSpan_scalar_on_oddLogicalCharge hn (ζ^j.val) X.val hXGauge
    refine ⟨z,fun x hx => ?_⟩
    have hx' : «λ» x ∈ Module.End.eigenspace (oddLogicalCubic hn).toEuclideanLin (ζ^j.val) := by
      apply Module.End.mem_eigenspace_iff.mpr
      have he := congrArg (fun A : Module.End ℂ W => A x) hCom.eq
      change (oddLogicalCubic hn).toEuclideanLin («λ» x)=«λ» ((oddLogicalCubic hn).toEuclideanLin x) at he
      rw [he,Module.End.mem_eigenspace_iff.mp hx,map_smul]
    have hh := congrArg (fun A : MatUnit (parityLabels n 0) => e A.val) hLRel
    change e (L.val*P.val)=e (P.val*Y.val*L.val) at hh
    rw [map_mul,map_mul,map_mul,hPv,hYv] at hh
    have h := congrArg (fun A : Module.End ℂ W => A x) hh
    change «λ» ((oddLogicalSwap a b).toEuclideanLin x) =
      (oddLogicalSwap a b).toEuclideanLin ((tensorZParityRestriction 0 X.val).toEuclideanLin («λ» x)) at h
    rwa [hz _ hx',map_smul] at h
  have hComm := oddLogicalSwap_commutes_of_charge_scalars hn hn₄ hab ζ hζ «λ» hCom hPhase
  have hLP : Commute L P := by
    change L*P=P*L
    apply Units.ext
    change L.val*P.val=P.val*L.val
    apply e.injective
    rw [map_mul, map_mul, hPv]
    change Commute «λ».toLinearMap (oddLogicalSwap a b).toEuclideanLin
    exact hComm
  have hP' := hLP.map (oddLogicalUnitHom hn)
  rwa [hL,hP] at hP'


/-- Adjacent transpositions suffice to fix the whole original physical
permutation group. -/
theorem commute_physical_permutations_of_exact_core_action {J : Type*} [Group J] {r : ℕ}
    (hn : Odd (r+1)) (hn₄ : 4≤r+1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (ρ : J →* AmbientGroup (r+1)) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hDim : Module.finrank ℂ (commutant (matrixRepresentation ρ))=12)
    (C : AmbientGroup (r+1)) (hC : Fixed C.val)
    (hCompare : ∀ (i : Fin r) g,
      conjugationHom (conjugationHom C (physicalPermutationHom (r+1) (Equiv.swap i.castSucc i.succ))) (ρ g) =
      conjugationHom (physicalPermutationHom (r+1) (Equiv.swap i.castSucc i.succ)) (ρ g)) :
    ∀ p : Equiv.Perm (Fin (r+1)), Commute C (physicalPermutationHom (r+1) p) := by
  intro p
  have hm : p ∈ Submonoid.closure (Set.range fun i : Fin r => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hm using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    have hi : (i.castSucc : Fin (r+1))≠i.succ := fun h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_succ] at hv
      omega
    exact commute_physical_swap_of_exact_core_action hn hn₄ ζ hζ ρ hρ hDim C hC hi (hCompare i)
  | one => rw [map_one]; exact Commute.one_right C
  | mul p q _ _ hp hq =>
    rw [map_mul]
    exact hp.mul_right hq


private theorem conjugationHom_eq_of_project_eq {n : ℕ} (U V : AmbientGroup n)
    (h : project U = project V) (A : AmbientGroup n) :
    conjugationHom U A = conjugationHom V A := by
  obtain ⟨c,rfl⟩ := (project_eq_iff U V).mp h
  change (scalarHom c*V)*A*(scalarHom c*V)⁻¹=V*A*V⁻¹
  calc
    _ = scalarHom c*(V*A*V⁻¹)*(scalarHom c)⁻¹ := by group
    _ = _ := by
      rw [show scalarHom c*(V*A*V⁻¹) = (V*A*V⁻¹)*scalarHom c from
        FormConventionBridge.scalarMatrixUnit_commute c (V*A*V⁻¹),mul_inv_cancel_right]

/-- The original centerless projection and its canonical projective
permutation model supply the exact ordinary permutation anchor. -/
theorem commute_physical_permutations_of_projected_core_model
    {J : Type*} [Group J] {r : ℕ} (G : GateLibrary)
    (hn : Odd (r+1)) (hn₄ : 4≤r+1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3)
    (ρ : J →* AmbientGroup (r+1)) (hρ : ∀ g, Fixed (matrixValue ρ g))
    (hDim : Module.finrank ℂ (commutant (matrixRepresentation ρ))=12)
    (C : AmbientGroup (r+1)) (hC : Fixed C.val)
    (e : J ≃* WidthResidual (widthGroup G (r+1)))
    (hComp : ∀ g, conjugationHom C (e g).val.val = ρ g)
    (π : widthGroup G (r+1) →* WidthResidual (widthGroup G (r+1)))
    (hπ : ∀ (x : widthGroup G (r+1)) (b : WidthResidual (widthGroup G (r+1))),
      x*b.val*x⁻¹ = (π x).val*b.val*((π x).val)⁻¹)
    (hCanonical : ∀ i : Fin r,
      project (ρ (e.symm (π (physicalWidthPermutation G (r+1) (Equiv.swap i.castSucc i.succ))))) =
        project (physicalPermutationHom (r+1) (Equiv.swap i.castSucc i.succ))) :
    ∀ p : Equiv.Perm (Fin (r+1)), Commute C (physicalPermutationHom (r+1) p) := by
  apply commute_physical_permutations_of_exact_core_action hn hn₄ ζ hζ ρ hρ hDim C hC
  intro i g
  let u := physicalWidthPermutation G (r+1) (Equiv.swap i.castSucc i.succ)
  let U := physicalPermutationHom (r+1) (Equiv.swap i.castSucc i.succ)
  let t := e.symm (π u)
  have ht : e t = π u := e.apply_symm_apply _
  have hh := congrArg (fun a : widthGroup G (r+1) => conjugationHom C a.val) (hπ u (e g))
  change conjugationHom C (U*(e g).val.val*U⁻¹) =
    conjugationHom C ((π u).val.val*(e g).val.val*((π u).val.val)⁻¹) at hh
  rw [← ht] at hh
  have hA : conjugationHom (conjugationHom C U) (ρ g) = conjugationHom (ρ t) (ρ g) := by
    change (conjugationHom C U)*ρ g*(conjugationHom C U)⁻¹ = ρ t*ρ g*(ρ t)⁻¹
    simpa only [map_mul,map_inv,hComp] using hh
  exact hA.trans (conjugationHom_eq_of_project_eq _ _ (hCanonical i) _)

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
