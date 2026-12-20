import AdditiveDichotomyRebuild.NativeCanonicalWeilReferenceAxes
import AdditiveDichotomyRebuild.NativeFlowPlacementFamilyTransport
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherStabilizerIndex

/-! Actual normalized root lifts and their rank-three reference products
in the canonical cubic projective model. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics Matrix ProjectiveTower Module CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open NativeFiniteFourthMomentAlmostSimple NativeExtraspecialOperatorBasis
open NativeExtraspecialPauliFrameProjective NativeTetrahedral NativeCanonicalWeilCenter
open NativeCanonicalWeilTypes NativePauliNormalizerTrace NativeCanonicalPauliFrame
open NativeCanonicalWeilTrace NativeCanonicalWeilCentralizer
open NativeFlowPlacementFamily NativeFrameTowerTransport
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Classical.propDecidable

private theorem extend_swap {k n : ℕ} (p : Placement k n) {i j : Fin k}
    (hij : i ≠ j) : (Equiv.swap i j).viaFintypeEmbedding p=Equiv.swap (p i) (p j) := by
  classical
  ext x
  by_cases hi : x=p i
  · rw [hi,Equiv.Perm.viaFintypeEmbedding_apply_image,Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases hj : x=p j
  · rw [hj,Equiv.Perm.viaFintypeEmbedding_apply_image,Equiv.swap_apply_right,Equiv.swap_apply_right]
  by_cases hx : x∈Set.range p
  · obtain ⟨l,rfl⟩ := hx
    have hil : l≠i := fun h => hi (congrArg p h)
    have hjl : l≠j := fun h => hj (congrArg p h)
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image,Equiv.swap_apply_of_ne_of_ne hil hjl,
      Equiv.swap_apply_of_ne_of_ne hi hj]
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx,Equiv.swap_apply_of_ne_of_ne hi hj]

private def twoWirePlacement {n : ℕ} (i j : Fin n) (hij : i≠j) : Placement 2 n where
  toFun := ![i,j]
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

/-- The chosen representative of a root is the negative physical swap. -/
def signedPhysicalSwap {n : ℕ} (i j : Fin n) : MatUnit (Bits n) :=
  scalarHom (Units.mk0 (-1:ℂ) (by norm_num)) * physicalPermutationHom n (Equiv.swap i j)

@[simp] theorem signedPhysicalSwap_val {n : ℕ} (i j : Fin n) :
    (signedPhysicalSwap i j:QubitMatrix n)= -physicalPermutation (Equiv.swap i j) := by
  simp [signedPhysicalSwap,Units.val_mul,scalarHom_val,Matrix.smul_mul]

private theorem trace_signedPhysicalSwap {n : ℕ} {i j : Fin n} (hij : i≠j) :
    (signedPhysicalSwap i j:QubitMatrix n).trace= -(2:ℂ)^(n-1) := by
  let p := twoWirePlacement i j hij
  have hp : place p pairSwapMatrix=physicalPermutation (Equiv.swap i j) := by
    rw [pairSwapMatrix,place_physicalPermutation,extend_swap p (by decide : (0:Fin 2)≠1)]
    rfl
  rw [signedPhysicalSwap_val,←hp,Matrix.trace_neg,trace_place,trace_pairSwapMatrix]
  have hn : 2≤n := by simpa using Fintype.card_le_of_injective p p.injective
  rw [show n-1=(n-2)+1 by omega,pow_succ]

private theorem signedPhysicalSwap_unitary {n : ℕ} (i j : Fin n) :
    (signedPhysicalSwap i j:QubitMatrix n)∈Matrix.unitaryGroup (Bits n) ℂ := by
  let σ := Equiv.swap i j
  let P := physicalPermutationHom n σ
  have hP : (↑P⁻¹:QubitMatrix n)=physicalPermutation σ⁻¹ := by
    change (↑(physicalPermutationHom n σ)⁻¹:QubitMatrix n)=(↑(physicalPermutationHom n σ⁻¹):QubitMatrix n)
    rw [map_inv]
  rw [signedPhysicalSwap_val]
  apply Unitary.mem_iff.mpr
  change (-physicalPermutation σ)ᴴ*(-physicalPermutation σ)=1 ∧
    (-physicalPermutation σ)*(-physicalPermutation σ)ᴴ=1
  rw [Matrix.conjTranspose_neg,neg_mul_neg,neg_mul_neg,physicalPermutation_adjoint,←hP]
  exact ⟨P.inv_val,P.val_inv⟩

private theorem signedPhysicalSwap_sq {n : ℕ} (i j : Fin n) : (signedPhysicalSwap i j)^2=1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,signedPhysicalSwap_val,neg_pow_two,pow_two,
    ←permutation_mul,Equiv.swap_mul_self,permutation_one,Units.val_one]

private theorem signedPhysicalSwap_commutes {n : ℕ} (i j : Fin n) :
    Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (signedPhysicalSwap i j) := by
  apply Units.ext
  change Commute (tensorPower canonicalCubicUnary n) (signedPhysicalSwap i j:QubitMatrix n)
  rw [signedPhysicalSwap_val]
  change tensorPower canonicalCubicUnary n * (-physicalPermutation (Equiv.swap i j)) =
    (-physicalPermutation (Equiv.swap i j)) * tensorPower canonicalCubicUnary n
  simpa only [mul_neg,neg_mul] using
    congrArg Neg.neg (tensorPower_commutes_physicalPermutation canonicalCubicUnary (Equiv.swap i j))

private theorem placed_swap_product {n : ℕ} (p : Placement 4 n) (j : Fin 3) (hj : j≠0) :
    (signedPhysicalSwap (p 0) (p 1) *
      (if j=1 then signedPhysicalSwap (p 1) (p 2) else signedPhysicalSwap (p 2) (p 3)) : QubitMatrix n)=
        canonicalReferenceOperator p j := by
  have hswap (i k : Fin 4) (hik : i≠k) :
      physicalPermutation (Equiv.swap (p i) (p k))=place p (physicalPermutation (Equiv.swap i k)) := by
    rw [place_physicalPermutation,extend_swap p hik]
  fin_cases j
  · exact (hj rfl).elim
  · change
      ((signedPhysicalSwap (p 0) (p 1) * signedPhysicalSwap (p 1) (p 2) :
        MatUnit (Bits n)) : QubitMatrix n) =
        (1 : ℂ) • place p (physicalPermutation
          (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2))
    rw [Units.val_mul,signedPhysicalSwap_val,signedPhysicalSwap_val,neg_mul_neg,
      one_smul,hswap 0 1 (by decide),hswap 1 2 (by decide),←place_mul,←permutation_mul]
  · change
      ((signedPhysicalSwap (p 0) (p 1) * signedPhysicalSwap (p 2) (p 3) :
        MatUnit (Bits n)) : QubitMatrix n) =
        (1 : ℂ) • place p (physicalPermutation
          (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3))
    rw [Units.val_mul,signedPhysicalSwap_val,signedPhysicalSwap_val,neg_mul_neg,
      one_smul,hswap 0 1 (by decide),hswap 2 3 (by decide),←place_mul,←permutation_mul]

variable {F : Type} [Field F] [Finite F] [CharP F 2] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
local notation "n" => (2*r+ε)
local notation "X" => UnitaryLines h r ε
local notation "D" => collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary

/-- The actual canonical family. Every distinct pair is conjugate, with
its literal negative-transposition normalization retained, to the
appropriate adjacent or disjoint reference product. -/
theorem canonical_unitary_root_units (hn : 8≤n) (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (p : Placement 4 n) :
    ∃ (J : hypSU h r ε→*SUid (unitaryInvolution F 2 1) n)
      (P : hypSU h r ε→*ProjectiveMatrixGroup (Bits n))
      (U : hypSU h r ε→MatUnit (Bits n)) (R : X→MatUnit (Bits n)),
      Function.Surjective J ∧
      (∀ z ∈ hypScalars h r ε, ∃ c : Fˣ, (J z).val.val=(c:F)•1) ∧
      (∀ g, project (U g)=P g ∧ Commute D (U g) ∧
        RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val)) ∧
      (∀ L, project (R L)=P (hypUnitaryLineTransvection h (by omega) L) ∧
        (R L)^2=1 ∧ Commute D (R L)) ∧
      (∀ g L, R (g • L)=U g*R L*(U g)⁻¹) ∧
      (∀ L, ∃ g, (R L:QubitMatrix n)=
        (↑(U g):QubitMatrix n)*canonicalReferenceOperator p 0*(↑(U g)⁻¹:QubitMatrix n)) ∧
      (∀ L M, L≠M → ∃ g, ((R L*R M : MatUnit (Bits n)):QubitMatrix n)=
        (↑(U g):QubitMatrix n)*canonicalReferenceOperator p (if LineOrth h L M then 2 else 1)*
          (↑(U g)⁻¹:QubitMatrix n)) ∧
      ∀ L, (R L:QubitMatrix n)∈Matrix.unitaryGroup (Bits n) ℂ ∧
        (R L:QubitMatrix n).trace= -(2:ℂ)^(n-1) := by
  classical
  obtain ⟨e,J,hJsurj,hJs,he,hJ⟩ := exists_hyp_orthonormal_coordinates h
  obtain ⟨P₀,U₀,hP₀,hreal,hU₀,hperm⟩ := exists_orthonormal_projective_Weil_action («n» := n) hF w hw
  let P := P₀.comp J
  let U (g : hypSU h r ε) : MatUnit (Bits n) := Unitary.toUnits (U₀ (J g))
  let L₀ := coordinatePairLine h e he (p.injective.ne (by decide : (0:Fin 4)≠1))
  let L₁ := coordinatePairLine h e he (p.injective.ne (by decide : (1:Fin 4)≠2))
  let L₂ := coordinatePairLine h e he (p.injective.ne (by decide : (2:Fin 4)≠3))
  let V₀ := signedPhysicalSwap (p 0) (p 1)
  let V₁ := signedPhysicalSwap (p 1) (p 2)
  let V₂ := signedPhysicalSwap (p 2) (p 3)
  let t (L : X) := hypUnitaryLineTransvection h (by omega : 3≤n) L
  let q (L : X) := P (t L)
  let τ := -(2:ℂ)^(n-1)
  have hU (g : hypSU h r ε) : project (U g)=P g := (hP₀ (J g)).symm
  have hUC (g : hypSU h r ε) : Commute D (U g) := hU₀ (J g)
  have hRef {i j : Fin n} (hij : i≠j) : project (signedPhysicalSwap i j)=q (coordinatePairLine h e he hij) := by
    simpa [signedPhysicalSwap,q,P,t] using
      (hperm (J (t (coordinatePairLine h e he hij))) (Equiv.swap i j)
        (coordinatePairLine_transvection_matrix h (by omega) e he J hJ hij)).symm
  have hO₁ : ¬LineOrth h L₀ L₁ := by
    rw [coordinatePairLine_orth_iff h]
    simp [L₀,L₁,p.injective.eq_iff]
  have hO₂ : LineOrth h L₀ L₂ := by
    rw [coordinatePairLine_orth_iff h]
    simp [L₀,L₂,p.injective.eq_iff]
  have hN₁ : L₀≠L₁ := fun hd => hO₁ (hd ▸ lineOrth_self h L₀)
  have hN₂ : L₀≠L₂ := by
    intro hh
    have hSub := congrArg (fun L : X => (L:Submodule F (HypIndex r ε→F))) hh
    change F ∙ (e (p 0)+e (p 1)) = F ∙ (e (p 2)+e (p 3)) at hSub
    have hm : e (p 0)+e (p 1) ∈ F ∙ (e (p 2)+e (p 3)) := by
      rw [←hSub]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have heq := congrArg (hypForm h r ε (e (p 0))) hc
    simp [map_smul,map_add,he,p.injective.eq_iff] at heq
  have hTrans (L : X) : ∃ g : hypSU h r ε, g • L₀=L := by
    obtain ⟨g,hg⟩ := hypSU_exists_smul_eq h
      (lineOrth_self h L₀) (lineOrth_self h L)
      ((mem_hypIsotropicLines.mp L₀.property).1.trans
        (mem_hypIsotropicLines.mp L.property).1.symm)
    exact ⟨g,Subtype.ext hg⟩
  have hq (g : hypSU h r ε) (L : X) : q (g • L)=project (U g)*q L*(project (U g))⁻¹ := by
    rw [hU]
    change P (t (g • L))=P g*P (t L)*(P g)⁻¹
    rw [show t (g • L)=g*t L*g⁻¹ from (hypUnitaryLineTransvection_inner h (by omega) g L).symm,
      map_mul,map_mul,map_inv]
  obtain ⟨R,hR,hAct⟩ := exists_trace_normalized_root_family U q D hUC L₀ V₀
    (hRef _) (signedPhysicalSwap_sq ..) (signedPhysicalSwap_commutes ..) τ
    (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (trace_signedPhysicalSwap (p.injective.ne (by decide))) hTrans hq
  have hExact {i j : Fin n} (hij : i≠j) : R (coordinatePairLine h e he hij)=signedPhysicalSwap i j := by
    apply matrixUnit_eq_of_project_trace
    · exact (hR _).1.trans (hRef hij).symm
    · exact (hR _).2.2.2.trans (trace_signedPhysicalSwap hij).symm
    · rw [trace_signedPhysicalSwap hij]; exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hR₀ : (R L₀:QubitMatrix n)=canonicalReferenceOperator p 0 := by
    rw [show R L₀=V₀ from hExact _,signedPhysicalSwap_val]
    change -physicalPermutation (Equiv.swap (p 0) (p 1)) =
      (-1 : ℂ) • place p (physicalPermutation (Equiv.swap (0 : Fin 4) 1))
    rw [neg_one_smul,place_physicalPermutation,extend_swap p (by decide : (0:Fin 4)≠1)]
  have hp₁ : ((R L₀*R L₁ : MatUnit (Bits n)):QubitMatrix n)=canonicalReferenceOperator p 1 := by
    rw [show R L₀=V₀ from hExact _,show R L₁=V₁ from hExact _]
    exact placed_swap_product p 1 (by decide)
  have hp₂ : ((R L₀*R L₂ : MatUnit (Bits n)):QubitMatrix n)=canonicalReferenceOperator p 2 := by
    rw [show R L₀=V₀ from hExact _,show R L₂=V₂ from hExact _]
    exact placed_swap_product p 2 (by decide)
  refine ⟨J,P,U,R,hJsurj,hJs,fun g => ⟨hU g,hUC g,hreal (J g)⟩,fun L => ⟨(hR L).1,(hR L).2.1,(hR L).2.2.1⟩,hAct,?_,?_,?_⟩
  · intro L
    obtain ⟨g,hg⟩ := hTrans L
    refine ⟨g,?_⟩
    rw [←hg,hAct,Units.val_mul,Units.val_mul,hR₀]
  · intro L M hne
    have aux (L' : X) (hN : L₀≠L') (j : Fin 3) (hj : LineOrth h L₀ L' ↔ LineOrth h L M)
        (hp : ((R L₀*R L' : MatUnit (Bits n)):QubitMatrix n)=canonicalReferenceOperator p j) :
        ∃ g, ((R L*R M : MatUnit (Bits n)):QubitMatrix n)=(↑(U g):QubitMatrix n)*
          canonicalReferenceOperator p j*(↑(U g)⁻¹:QubitMatrix n) := by
      obtain ⟨g,hg,hg'⟩ := (hyp_pair_orbits h hN hne).mpr hj
      refine ⟨g,?_⟩
      rw [←hg,←hg',hAct,hAct,show (U g*R L₀*(U g)⁻¹)*(U g*R L'*(U g)⁻¹)=
        U g*(R L₀*R L')*(U g)⁻¹ by group,Units.val_mul,Units.val_mul,hp]
    by_cases hLM : LineOrth h L M
    · rw [if_pos hLM]
      exact aux L₂ hN₂ 2 (iff_of_true hO₂ hLM) hp₂
    · rw [if_neg hLM]
      exact aux L₁ hN₁ 1 (iff_of_false hO₁ hLM) hp₁
  · intro L
    refine ⟨?_,(hR L).2.2.2⟩
    obtain ⟨g,hg⟩ := hTrans L
    let Q : Matrix.unitaryGroup (Bits n) ℂ :=
      ⟨(V₀:QubitMatrix n),signedPhysicalSwap_unitary (p 0) (p 1)⟩
    let W := U₀ (J g)
    have hQ : Unitary.toUnits Q=V₀ := Units.ext rfl
    have he : R L=Unitary.toUnits (W*Q*W⁻¹) := by
      change R L=Unitary.toUnits (W*Q*W⁻¹)
      rw [←hg,hAct,show R L₀=V₀ from hExact _,map_mul,map_mul,map_inv,hQ]
    rw [he]
    exact (W*Q*W⁻¹).property

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
