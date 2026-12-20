import AdditiveDichotomyRebuild.NativeCanonicalWeilMatchedRoots
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUPairJordan

/-! The literal nonreal charge-sector roots have the required degree,
three Gram entries, and the nonorthogonal Jordan relation. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower Module NativeCanonicalWeilCenter
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeFiniteFourthMomentAlmostSimple NativeFlowPlacementFamily NativeTetrahedral
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open NativeCanonicalPauliFrame CFSG.LinearGroups CFSG.LieType.Universal.Unitary
open NativeCanonicalWeilTypes NativePauliNormalizerTrace CFSG.LieType.BorelTits
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable

private def referenceOperatorUnit {n : ℕ} (p : Placement 4 n) (j : Fin 3) : MatUnit (Bits n) :=
  scalarHom (if j=0 then Units.mk0 (-1:ℂ) (by norm_num) else 1) *
    placementUnitHom p (physicalPermutationHom 4 (weilReferencePermutation j))

private theorem referenceOperatorUnit_val {n : ℕ} (p : Placement 4 n) (j : Fin 3) :
    (referenceOperatorUnit p j:QubitMatrix n)=canonicalReferenceOperator p j := by
  by_cases hj : j=0 <;> simp [referenceOperatorUnit,canonicalReferenceOperator,hj,
    Units.val_mul,scalarHom_val,Matrix.smul_mul]

private theorem referenceOperator_adjacent_cube {n : ℕ} (p : Placement 4 n) :
    (referenceOperatorUnit p (1:Fin 3))^3=1 := by
  have h : (weilReferencePermutation (1:Fin 3))^3=1 := by decide +kernel
  simp only [referenceOperatorUnit,if_neg (by decide : (1:Fin 3)≠0),map_one,one_mul,
    ←map_pow,h]

/-- The Fourier formula for the dimension of each actual cubic charge. -/
theorem cubic_sector_degree_charge_sum (n : ℕ) (ζ : ℂ) (hζ : ζ^3=1) :
    3*(finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace ζ):ℂ)=
      (2:ℂ)^n+(ζ^2+ζ)*(-1)^n := by
  have hD : collectiveOperator canonicalCubicUnary n ^ 3=1 := by
    rw [collectiveOperator_pow,canonicalCubicUnary_cube,collectiveOperator,tensorPower_one,map_one]
  have ht₂ : (canonicalCubicUnary^2).trace=(-1:ℂ) := by
    have h : canonicalCubicUnary^2=canonicalCubicUnaryᴴ := by
      calc
        _ = (canonicalCubicUnary^2*canonicalCubicUnary)*canonicalCubicUnaryᴴ := by
          rw [Matrix.mul_assoc,canonicalCubicUnary_unitary.2,Matrix.mul_one]
        _ = _ := by rw [←pow_succ,canonicalCubicUnary_cube,Matrix.one_mul]
    rw [h,Matrix.trace_conjTranspose,canonicalCubicUnary_trace]
    simp
  have ht := finrank_eigenspace_cubic (collectiveOperator canonicalCubicUnary n) ζ hD hζ
  rw [collectiveOperator_pow,collectiveOperator_trace,collectiveOperator_trace,
      canonicalCubicUnary_trace,ht₂,Module.finrank_fintype_fun_eq_card] at ht
  have hc : Fintype.card (Bits n)=2^n := by simp [Bits,Bit]
  rw [hc] at ht
  push_cast at ht
  linear_combination 3*ht

/-- The dimension of either nonreal sector, including odd unitary rank. -/
theorem nonreal_cubic_sector_degree (n : ℕ) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) :
    3*(finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace ζ):ℤ)=
      (2:ℤ)^n-(-1)^n := by
  have hz := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
    (sub_ne_zero.mpr hζ₀)
  have h : ζ^2+ζ= -1 := by linear_combination hz
  have he := cubic_sector_degree_charge_sum n ζ hζ
  rw [h,neg_one_mul,←sub_eq_add_neg] at he
  exact_mod_cast he

/-- The actual identity-charge degree for either form sign. -/
theorem identity_cubic_sector_degree (n : ℕ) :
    3*(finrank ℂ ((collectiveOperator canonicalCubicUnary n).eigenspace 1):ℤ)=
      (2:ℤ)^n+2*(-1:ℤ)^n := by
  have h := cubic_sector_degree_charge_sum n 1 (by norm_num)
  norm_num only [one_pow,one_add_one_eq_two] at h
  exact_mod_cast h

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "n" => (2*r+ε)
local notation "X" => UnitaryLines h r ε

/-- The canonical family on an actual cubic charge block. Its pair
traces are computed directly from the physical reference operators. -/
theorem canonical_charge_root_family (hn : 8≤n) (hF : Nat.card F=4)
    (w : Fˣ) (hw : w≠1) (p : Placement 4 n) (ζ : ℂ) (hζ : ζ^3=1) :
    let E := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
    let d := finrank ℂ E
    let a := (2:ℂ)^(n-2)
    let s := (-1:ℂ)^n
    let c := s*(ζ^2+ζ)
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (V : X→MatUnit (Bits n))
      (hVC : ∀ L, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (V L))
      (R : X→Matrix (Fin d) (Fin d) ℂ),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, project (U g)=«Π» g ∧ Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (U g) ∧
        RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ L, project (V L)=«Π» (hypUnitaryLineTransvection h (by omega) L)) ∧
      (∀ L, R L=LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
        (commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
          (Matrix.toLinAlgEquiv' ((V L):QubitMatrix n)) ζ
          ((hVC L).map ((Matrix.toLinAlgEquiv' (R := ℂ) («n» := Bits n)).toMonoidHom.comp
            (Units.coeHom (QubitMatrix n)))))) ∧
      (∀ L, R L*R L=1 ∧ (R L).trace=(-2*a+c)/3) ∧
      (∀ L M, L≠M → (R L*R M).trace=if LineOrth h L M then (a+c)/3 else (a-2*c)/3) ∧
      (∀ L M, R L*R M*R L=R (hypUnitaryLineTransvection h (by omega) L • M)) ∧
      (∀ L M, ¬LineOrth h L M →
        R L*R M+R M*R L=-(1:Matrix (Fin d) (Fin d) ℂ)-R L-R M-R L*R M*R L) ∧
      ∀ L, (V L:QubitMatrix n)∈Matrix.unitaryGroup (Bits n) ℂ ∧
        (V L:QubitMatrix n).trace= -(2:ℂ)^(n-1) := by
  classical
  obtain ⟨J,«Π»,U,V,hJsurj,hJs,hUd,hV,hAct,hRef,hPair,hPhys⟩ := canonical_unitary_root_units h hn hF w hw p
  let D := collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary
  have hU (g : hypSU h r ε) : project (U g)=«Π» g ∧ Commute D (U g) := ⟨(hUd g).1,(hUd g).2.1⟩
  let L := Matrix.toLinAlgEquiv' (R := ℂ) («n» := Bits n)
  let f := L.toMonoidHom.comp (Units.coeHom (QubitMatrix n))
  let D₀ := collectiveOperator canonicalCubicUnary n
  let E := D₀.eigenspace ζ
  let d := finrank ℂ E
  let Θ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
  let a := (2:ℂ)^(n-2)
  let s := (-1:ℂ)^n
  let c := s*(ζ^2+ζ)
  have hDmat : (D:QubitMatrix n)^3=1 := by
    change (tensorPower canonicalCubicUnary n)^3=1
    rw [←show tensorPower (canonicalCubicUnary^3) n=(tensorPower canonicalCubicUnary n)^3 by
      simp [pow_succ,TensorFrameReflection.tensorPower_mul],canonicalCubicUnary_cube,tensorPower_one]
  let C := Subgroup.centralizer ({D}:Set (MatUnit (Bits n)))
  have hCmem (A : MatUnit (Bits n)) (hA : Commute D A) : A∈C := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hA.eq
  let Q : C→*Module.End ℂ E :=
    { toFun := fun A => commutingEigenspaceRestriction D₀ (f A.val) ζ
        ((show Commute D A.val from A.property D (Set.mem_singleton _)).map f)
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change f (1 : MatUnit (Bits n)) x.val = x.val
        exact congrArg (fun A : Module.End ℂ (Bits n → ℂ) => A x.val) f.map_one
      map_mul' A B := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change f (A.val*B.val) x.val = f A.val (f B.val x.val)
        rw [map_mul]
        rfl }
  let T (M : X) : C := ⟨V M,hCmem _ (hV M).2.2⟩
  let R (M : X) := Θ (Q (T M))
  have hΘtr (A : Module.End ℂ E) : (Θ A).trace=LinearMap.trace ℂ E A := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ E)]
    rfl
  have hR₂ (M : X) : R M*R M=1 := by
    have he : (T M)^2=1 := Subtype.ext (hV M).2.1
    rw [←pow_two,show R M=Θ (Q (T M)) from rfl,←map_pow,←map_pow,he,map_one,map_one]
  have traceReference (A : C) (j : Fin 3) (g : hypSU h r ε)
      (hA : (A.val:QubitMatrix n)=(↑(U g):QubitMatrix n)*canonicalReferenceOperator p j*(↑(U g)⁻¹:QubitMatrix n)) :
      (Θ (Q A)).trace=(![(-2*a+c)/3,(a-2*c)/3,(a+c)/3]:Fin 3→ℂ) j := by
    let W := referenceOperatorUnit p j
    have he : A.val=U g*W*(U g)⁻¹ := by
      apply Units.ext
      simpa only [W,Units.val_mul,referenceOperatorUnit_val] using hA
    have hW : Commute D W := by
      have hc : Commute D A.val := A.property D (Set.mem_singleton _)
      have hEq : W=(U g)⁻¹*A.val*U g := by rw [he]; group
      rw [hEq]
      exact (((hU g).2.inv_right).mul_right hc).mul_right (hU g).2
    let Ac : C := ⟨U g*W*(U g)⁻¹,
      hCmem _ (((hU g).2.mul_right hW).mul_right (hU g).2.inv_right)⟩
    have hAc : A = Ac := Subtype.ext he
    rw [hAc,hΘtr]
    change LinearMap.trace ℂ E (commutingEigenspaceRestriction D₀ (f (U g*W*(U g)⁻¹)) ζ
      ((((hU g).2.mul_right hW).mul_right (hU g).2.inv_right).map f)) = _
    have hconj :
        LinearMap.trace ℂ E (commutingEigenspaceRestriction D₀ (f (U g*W*(U g)⁻¹)) ζ
          ((((hU g).2.mul_right hW).mul_right (hU g).2.inv_right).map f)) =
        LinearMap.trace ℂ E (commutingEigenspaceRestriction D₀ (f W) ζ (hW.map f)) :=
      canonical_charge_trace_conjugate ζ hζ D W (U g) hDmat hW (hU g).2
    refine hconj.trans ?_
    have hWlin := hW.map f
    change Commute D₀ (Matrix.toLinAlgEquiv' (W : QubitMatrix n)) at hWlin
    change LinearMap.trace ℂ E (commutingEigenspaceRestriction D₀
      (Matrix.toLinAlgEquiv' (W : QubitMatrix n)) ζ hWlin) = _
    have hWref : Commute D₀ (Matrix.toLinAlgEquiv' (canonicalReferenceOperator p j)) := by
      simpa only [W,referenceOperatorUnit_val] using hWlin
    simpa only [W,referenceOperatorUnit_val,a,c,s,mul_assoc] using
      canonical_reference_charge_trace (by omega) p ζ hζ j hWref
  have hRtr (M : X) : (R M).trace=(-2*a+c)/3 := by
    obtain ⟨g,hg⟩ := hRef M
    exact traceReference (T M) 0 g hg
  have hPairTr (M N : X) (hne : M≠N) :
      (R M*R N).trace=if LineOrth h M N then (a+c)/3 else (a-2*c)/3 := by
    obtain ⟨g,hg⟩ := hPair M N hne
    change (Θ (Q (T M))*Θ (Q (T N))).trace=_
    rw [←map_mul,←map_mul]
    by_cases h : LineOrth h M N
    · rw [if_pos h] at hg ⊢
      exact traceReference (T M*T N) 2 g hg
    · rw [if_neg h] at hg ⊢
      exact traceReference (T M*T N) 1 g hg
  have hDgr' : 3*(d:ℂ)=4*a+c := by
    have h := cubic_sector_degree_charge_sum n ζ hζ
    have ha : (2:ℂ)^n=4*a := by
      conv_lhs => rw [show n=2+(n-2) by omega,pow_add]
      norm_num [a]
    rw [ha] at h
    simpa only [c,s,mul_comm (ζ^2+ζ)] using h
  have hthird (M N : X) : V M*V N*V M=V (hypUnitaryLineTransvection h (by omega) M • N) := by
    let t := hypUnitaryLineTransvection h (by omega : 3≤n) M
    have he : project (U t)=project (V M) := (hU t).1.trans (hV M).1.symm
    obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp he
    have hVinv : (V M)⁻¹=V M := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using (hV M).2.1)
    rw [hAct t N,hc,_root_.mul_inv_rev,hVinv]
    simp only [←mul_assoc]
    have hh := FormConventionBridge.scalarMatrixUnit_commute c (V M*V N*V M)
    change Commute (scalarHom c) (V M*V N*V M) at hh
    rw [show scalarHom c*V M*V N*V M=scalarHom c*(V M*V N*V M) by group,hh.eq,mul_inv_cancel_right]
  have hThird (M N : X) : R M*R N*R M=R (hypUnitaryLineTransvection h (by omega) M • N) := by
    change Θ (Q (T M))*Θ (Q (T N))*Θ (Q (T M))=Θ (Q (T _))
    have he : T M*T N*T M=T (hypUnitaryLineTransvection h (by omega) M • N) := Subtype.ext (hthird M N)
    rw [←map_mul,←map_mul,←map_mul,←map_mul,he]
  refine ⟨J,«Π»,U,V,fun L => (hV L).2.2,R,hJsurj,hJs,hUd,fun L => (hV L).1,fun _ => rfl,
    fun M => ⟨hR₂ M,hRtr M⟩,hPairTr,hThird,?_,hPhys⟩
  intro M N hMN
  have hne : M≠N := fun e => hMN (e ▸ lineOrth_self h M)
  obtain ⟨g,hg⟩ := hPair M N hne
  rw [if_neg hMN] at hg
  have hprod : (V M*V N : MatUnit (Bits n))=U g*referenceOperatorUnit p 1*(U g)⁻¹ := by
    apply Units.ext
    simpa only [Units.val_mul,referenceOperatorUnit_val] using hg
  have hcube : (R M*R N)^3=1 := by
    have hc : ((T M*T N):C)^3=1 := by
      apply Subtype.ext
      change (V M*V N)^3=1
      rw [hprod]
      change (MulAut.conj (U g) (referenceOperatorUnit p 1))^3=1
      rw [←map_pow,referenceOperator_adjacent_cube,map_one]
    change (Θ (Q (T M))*Θ (Q (T N)))^3=1
    rw [←map_mul,←map_mul,←map_pow,←map_pow,hc,map_one,map_one]
  have htr (L : X) : (R L).trace=(d:ℂ)-2*a := by rw [hRtr]; linear_combination -(1/3:ℂ)*hDgr'
  have ht : (R M*R N).trace=3*a-2*(d:ℂ) := by
    rw [hPairTr M N hne,if_neg hMN]
    linear_combination (2/3:ℂ)*hDgr'
  have hj := unitary_pair_jordan_of_traces (R M) (R N) (hR₂ M) (hR₂ N) hcube a
    (by simpa [d] using htr M) (by simpa [d] using htr N)
    (by simpa [d] using ht)
  exact hj

/-- The canonical family in the actual nonreal charge block. Its pair
traces are computed directly from the physical reference operators. -/
theorem canonical_nonreal_charge_root_family (hn : 8≤n) (hF : Nat.card F=4)
    (w : Fˣ) (hw : w≠1) (p : Placement 4 n) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1) :
    let E := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
    let d := finrank ℂ E
    let a := (2:ℂ)^(n-2)
    let s := (-1:ℂ)^n
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      («Π» : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (V : X→MatUnit (Bits n))
      (hVC : ∀ L : X, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (V L))
      (R : X→Matrix (Fin d) (Fin d) ℂ),
      Function.Surjective J ∧
      (∀ z : hypSU h r ε, z ∈ hypScalars h r ε → ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g : hypSU h r ε, project (U g)=«Π» g ∧ Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (U g) ∧
        RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ L : X, project (V L)=«Π» (hypUnitaryLineTransvection h (by omega) L)) ∧
      (∀ L : X, R L=LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
        (commutingEigenspaceRestriction (collectiveOperator canonicalCubicUnary n)
          (Matrix.toLinAlgEquiv' ((V L):QubitMatrix n)) ζ
          ((hVC L).map
            ((Matrix.toLinAlgEquiv' (R := ℂ) («n» := Bits n)).toMonoidHom.comp
              (Units.coeHom (QubitMatrix n)))))) ∧
      (∀ L : X, R L*R L=1 ∧ (R L).trace=(-2*a-s)/3) ∧
      (∀ L M : X, L≠M → (R L*R M).trace=if LineOrth h L M then (a-s)/3 else (a+2*s)/3) ∧
      ∀ L M : X, ¬LineOrth h L M →
        R L*R M*R L=R (hypUnitaryLineTransvection h (by omega) L • M) ∧
        R L*R M+R M*R L=-(1:Matrix (Fin d) (Fin d) ℂ)-R L-R M-R L*R M*R L := by
  have hz := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ)).resolve_left
    (sub_ne_zero.mpr hζ₀)
  have hzsum : ζ^2+ζ= -1 := by linear_combination hz
  obtain ⟨J,«Π»,U,V,hVC,R,hJ,hJs,hUd,hVproj,hVmat,hRT,hRT₂,hConj,hRJ,_⟩ :=
    canonical_charge_root_family h hn hF w hw p ζ hζ
  refine ⟨J,«Π»,U,V,hVC,R,hJ,hJs,hUd,hVproj,hVmat,?_,?_,fun L M ho => ⟨hConj L M,hRJ L M ho⟩⟩
  · intro L
    exact ⟨(hRT L).1,by simpa [hzsum,sub_eq_add_neg] using (hRT L).2⟩
  · intro L M hne
    by_cases hO : LineOrth h L M
    · simpa [hzsum,sub_eq_add_neg,hO] using hRT₂ L M hne
    · rw [if_neg hO]
      have he := hRT₂ L M hne
      rw [if_neg hO,hzsum] at he
      rw [he]
      ring

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
