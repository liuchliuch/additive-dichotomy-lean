import AdditiveDichotomyRebuild.NativeCanonicalWeilFieldTrace
import AdditiveDichotomyRebuild.NativeCyclicWeilCanonicalPlacement

/-! The ordinary trace obstruction uses the literal projective images of
a diagonal multiplier and its field involute, in standard SU coordinates. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics Module ProjectiveTower NativeCanonicalWeilCenter NativeTetrahedral
open NativeCanonicalWeilOrbits NativeCanonicalWeilTypes NativeCanonicalWeilTrace
open NativeCanonicalPauliFrame NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace NativeCanonicalWeilCentralizer NativeFlowPlacementFamily
open NativeFiniteTowerCliffordAssemblyLocalAlgebras FiniteLocalPauliCircuitSemantics
open NativeClassTwoOperatorSystemRepresentatives CFSG.LieType.BorelTits
open CFSG.LieType.Universal.Unitary CFSG.LinearGroups
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open PauliSamplingCoordinates MonomialCircuitEstimator TensorMonomialReflection
open scoped BigOperators Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private theorem unit_cube (hF : Nat.card F=4) (w : Fˣ) : (w:F)^3=1 := by
  letI : Fintype F := Fintype.ofFinite _
  have h := FiniteField.pow_card_sub_one_eq_one (w:F) w.ne_zero
  simpa [←Nat.card_eq_fintype_card,hF] using h

private def fieldTestDiagonal (S : Finset (Fin n)) (w : Fˣ) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal fun i => if i∈S then (w:F) else 1

private theorem fieldTestDiagonal_mul (S : Finset (Fin n)) (w v : Fˣ) :
    fieldTestDiagonal S w*fieldTestDiagonal S v=fieldTestDiagonal S (w*v) := by
  classical
  rw [fieldTestDiagonal,fieldTestDiagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i∈S <;> simp [hi]

private theorem fieldTestDiagonal_one (S : Finset (Fin n)) :
    fieldTestDiagonal S (1:Fˣ)=1 := by simp [fieldTestDiagonal]

/-- A literal diagonal SU element, equal to w on three selected axes. -/
def fieldTestSU (hF : Nat.card F=4) (S : Finset (Fin n)) (hS : S.card=3) (w : Fˣ) :
    SUid (unitaryInvolution F 2 1) n :=
  ⟨⟨fieldTestDiagonal S w,fieldTestDiagonal S w⁻¹,by simp [fieldTestDiagonal_mul,fieldTestDiagonal_one],
      by simp [fieldTestDiagonal_mul,fieldTestDiagonal_one]⟩,by
    classical
    change (fieldTestDiagonal S w).det=1 ∧
      conjTr (unitaryInvolution F 2 1) (fieldTestDiagonal S w)*fieldTestDiagonal S w=1
    constructor
    · rw [fieldTestDiagonal,Matrix.det_diagonal,Fintype.prod_ite_mem]
      simp [hS,unit_cube hF w]
    · have hFrob : conjTr (unitaryInvolution F 2 1) (fieldTestDiagonal S w)=
          fieldTestDiagonal S (w^2) := by
        ext i j
        by_cases hij : i=j
        · subst j
          by_cases hi : i∈S <;>
            simp [conjTr,fieldTestDiagonal,hi,unitaryInvolution_apply,_root_.frobenius_def]
        · simp [conjTr,fieldTestDiagonal,hij,Ne.symm hij]
      have hz : w^2*w=1 := Units.ext (by change (w:F)^2*(w:F)=1; rw [←pow_succ,unit_cube hF w])
      rw [hFrob,fieldTestDiagonal_mul,hz,fieldTestDiagonal_one]⟩

theorem fieldTestSU_cube (hF : Nat.card F=4) (S : Finset (Fin n)) (hS : S.card=3) (w : Fˣ) :
    (fieldTestSU hF S hS w)^3=1 := by
  apply Subtype.ext
  apply Units.ext
  change fieldTestDiagonal S w^3=1
  rw [pow_succ,pow_succ,pow_one,fieldTestDiagonal_mul,fieldTestDiagonal_mul]
  have h : w*w*w=1 := Units.ext (by change (w:F)*(w:F)*(w:F)=1; simpa [pow_succ] using unit_cube hF w)
  rw [h,fieldTestDiagonal_one]

theorem fieldTestSU_frobenius (hF : Nat.card F=4) (S : Finset (Fin n)) (hS : S.card=3) (w : Fˣ) :
    ((fieldTestSU hF S hS w).val.val).map (unitaryInvolution F 2 1)=
      ((fieldTestSU hF S hS w)^2).val.val := by
  change (fieldTestDiagonal S w).map (unitaryInvolution F 2 1)=fieldTestDiagonal S w^2
  rw [pow_two,fieldTestDiagonal_mul]
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i∈S <;>
      simp [fieldTestDiagonal,hi,unitaryInvolution_apply,_root_.frobenius_def,pow_two]
  · simp [fieldTestDiagonal,hij]

private def restrictFieldTestBinary {k : ℕ} (p : Placement k n) (b : BinaryLabel n) : BinaryLabel k :=
  (⟨b.1.bits ∘ p⟩,⟨b.2.bits ∘ p⟩)

private def fieldTestMask {k : ℕ} (b : BinaryLabel k) : Label k := maskLabel b.1.bits b.2.bits

/-- The placed cubic realizes the literal diagonal multiplier in the
physical Pauli coordinates. -/
theorem threeCoordinateCubic_realizes_diagonal (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (p : Placement 3 n) (S : Finset (Fin n)) (hS : S.card=3) (hp : Set.range p=(S:Set (Fin n))) :
    RealizesAction (standardSystem n) (threeCoordinateCubic p)
      (generalLinearWeilBinaryAction hF w hw n (fieldTestSU hF S hS w).val) := by
  classical
  let A := cubicChargeUnit 3
  let W := threeCoordinateCubic p
  let α := generalLinearWeilBinaryAction hF w hw n (fieldTestSU hF S hS w).val
  let β := canonicalCubicBinaryAction hF w hw 3
  apply (realizesAction_iff (standardSystem n) _ _).mpr
  intro b
  let b' := restrictFieldTestBinary p b
  have hα (i : Fin n) : binaryFieldValue (w:F) ((α b).1.bits i) ((α b).2.bits i)=
      (if i∈S then (w:F) else 1)*binaryFieldValue (w:F) (b.1.bits i) (b.2.bits i) := by
    have h := congrFun (generalLinearWeilBinaryAction_field_apply hF w hw
      (fieldTestSU hF S hS w).val b) i
    change _=(fieldTestDiagonal S w*ᵥ(_:_→F)) i at h
    rw [fieldTestDiagonal,Matrix.mulVec_diagonal] at h
    exact h
  have hβ (i : Fin 3) : binaryFieldValue (w:F) ((β b').1.bits i) ((β b').2.bits i)=
      (w:F)*binaryFieldValue (w:F) (b.1.bits (p i)) (b.2.bits (p i)) := by
    have he := canonicalCubicBinaryAction_bits hF w hw b' i
    change ((β b').1.bits i,(β b').2.bits i)=_ at he
    have he₁ : (β b').1.bits i = b'.2.bits i := congrArg Prod.fst he
    have he₂ : (β b').2.bits i = PauliNormalForm.xorBit (b'.1.bits i) (b'.2.bits i) :=
      congrArg Prod.snd he
    rw [he₁,he₂]
    exact (binaryFieldValue_mul_scalar hF w hw (b.1.bits (p i)) (b.2.bits (p i))).symm
  have hcoord (a b c d : Bit)
      (he : binaryFieldValue (w:F) a b=binaryFieldValue (w:F) c d) : (a,b)=(c,d) :=
    binaryFieldValue_injective (w:F) w.ne_zero (fun h => hw (Units.ext h)) he
  have hOn : restrictLabel p (fieldTestMask (α b))=fieldTestMask (β b') := by
    funext i
    have hpi : p i∈S := by change p i ∈ (S:Set (Fin n)); rw [←hp]; exact ⟨i,rfl⟩
    have he : binaryFieldValue (w:F) ((α b).1.bits (p i)) ((α b).2.bits (p i)) =
        binaryFieldValue (w:F) ((β b').1.bits i) ((β b').2.bits i) := by
      rw [hα (p i),if_pos hpi,hβ i]
    exact congrArg (fun q : Bit×Bit => maskLabel (fun _ : Fin 1 => q.1) (fun _ => q.2) 0)
      (hcoord _ _ _ _ he)
  have hOff : offPauli p (fieldTestMask (α b))=offPauli p (fieldTestMask b) := by
    ext y x
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.val ∉ S := fun hi => i.property ((Set.ext_iff.mp hp i.val).mpr hi)
    have he := hα i.val
    rw [if_neg hi,one_mul] at he
    have hm := congrArg (fun q : Bit×Bit => maskLabel (fun _ : Fin 1 => q.1) (fun _ => q.2) 0)
      (hcoord _ _ _ _ he)
    change unaryPauli (fieldTestMask (α b) i.val) (y i) (x i)=_
    rw [show fieldTestMask (α b) i.val=fieldTestMask b i.val from hm]
  have hLocal := (realizesAction_iff (standardSystem 3) _ _).mp
    (canonicalCubicBinaryAction_realized hF w hw) b'
  rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,
    ←map_mul,←map_inv,←map_mul] at hLocal
  obtain ⟨c,hc⟩ := (project_eq_iff _ _).mp hLocal
  have hA : A⁻¹.val=A.val.conjTranspose := rfl
  have hW : W⁻¹.val=W.val.conjTranspose := by
    change (placementUnitHom p A)⁻¹.val=(placementUnitHom p A).val.conjTranspose
    rw [←map_inv,placementUnitHom_val,hA,placementUnitHom_val,place_conjTranspose]
  have hMatrix : conjugate A.val (pauli (fieldTestMask b'))=(c:ℂ)•pauli (fieldTestMask (β b')) := by
    have h := congrArg Units.val hc
    change (A*pauliUnit (fieldTestMask b')*A⁻¹).val=(scalarHom c*pauliUnit (fieldTestMask (β b'))).val at h
    simp only [Units.val_mul,scalarHom_val,hA,smul_mul_assoc,Matrix.one_mul] at h
    exact h
  rw [MulAut.conj_apply,labelProjective_eq_maskPauli,labelProjective_eq_maskPauli,←map_mul,←map_inv,←map_mul]
  apply (project_eq_iff _ _).mpr
  refine ⟨c,Units.ext ?_⟩
  change W.val*pauli (fieldTestMask b)*W⁻¹.val=(scalarHom c*pauliUnit (fieldTestMask (α b))).val
  rw [hW,show W.val=place p A.val from placementUnitHom_val p A,Units.val_mul,scalarHom_val,smul_mul_assoc,Matrix.one_mul]
  change conjugate (place p A.val) (pauli (fieldTestMask b))=(c:ℂ)•pauli (fieldTestMask (α b))
  rw [place_conjugate_pauli,pauli_placement_blocks p (fieldTestMask (α b)),hOn,hOff]
  change TensorMonomialReflection.reindex (placementBitsEquiv p) (placementBitsEquiv p)
      (blockMatrix (conjugate A.val (pauli (fieldTestMask b'))) (offPauli p (fieldTestMask b)))=_
  rw [hMatrix]
  ext y x
  simp only [TensorMonomialReflection.reindex,blockMatrix,Matrix.smul_apply,smul_eq_mul]
  ring

/-- A semilinear conjugation with nontrivial field part cannot be
implemented by projective conjugation on the nonreal charge. -/
theorem canonical_nonreal_charge_excludes_field_action {H : Type*} [Group H]
    (hn : 8≤n) (ζ : ℂ) (hζ : ζ^3=1) (hζ₀ : ζ≠1)
    (hF : Nat.card F=4) (w : Fˣ) (hw : w≠1)
    (J : H→*SUid (unitaryInvolution F 2 1) n) (hJ : Function.Surjective J)
    («Π» : H→*ProjectiveMatrixGroup (Bits n)) (U : H→MatUnit (Bits n))
    (hU : ∀ g, project (U g)=«Π» g) (hC : ∀ g, Commute (cubicChargeUnit n) (U g))
    (hA : ∀ g, RealizesAction (standardSystem n) (U g) (generalLinearWeilBinaryAction hF w hw n (J g).val))
    (B : GL (Fin n) F) (hB : conjTr (unitaryInvolution F 2 1) B.val*B.val=1)
    (β : H→H) (hβ : ∀ g, (J (β g)).val=B*glAut (unitaryInvolution F 2 1) (J g).val*B⁻¹)
    (C : MatUnit (cubicChargeIndex n ζ)) :
    let σ := cubicChargeProjectiveAction ζ «Π» U hU hC
    ¬ ∀ g, MulAut.conj (project C) (σ g)=σ (β g) := by
  dsimp only
  classical
  let p : Placement 3 n := Fin.castLEEmb (by omega)
  let S : Finset (Fin n) := Finset.univ.map p
  have hS : S.card=3 := by simp [S]
  have hp : Set.range p=(S:Set (Fin n)) := by ext i; simp [S]
  let q := fieldTestSU hF S hS w
  let W := threeCoordinateCubic p
  let τ := canonicalCubicBinaryAction hF w hw n
  let a := generalLinearWeilBinaryAction hF w hw n
  have hfree (x : BinaryLabel n) (hx : τ x=x) : x=1 := by
    let e := binaryFieldLabelEquiv hF w hw n
    apply e.injective
    rw [map_one]
    apply scalarLabel_fixedFree w hw
    have he := congrArg e hx
    change e (e.symm (linearLabelAction (scalarLinearAction w) (e x)))=e x at he
    rwa [e.apply_symm_apply] at he
  obtain ⟨g,hg⟩ := hJ q
  have hq₂ : glAut (unitaryInvolution F 2 1) q.val=(q^2).val := by
    apply Units.ext
    exact fieldTestSU_frobenius hF S hS w
  have hg₂ : (J (β g)).val=B*(q^2).val*B⁻¹ := by rw [hβ,hg,hq₂]
  obtain ⟨V,hVC,hVA⟩ := exists_cubic_charge_lift_of_unitary_natural hF w hw B hB
  have hW : RealizesAction (standardSystem n) W (a q.val) := threeCoordinateCubic_realizes_diagonal hF w hw p S hS hp
  have hW₂ : RealizesAction (standardSystem n) (W^2) (a (q^2).val) := by
    have he : a (q^2).val=a q.val*a q.val := by simp [pow_two,Subgroup.coe_mul,map_mul]
    rw [he,pow_two]
    exact realizes_mul (standardSystem n) hW hW
  have hWβ : RealizesAction (standardSystem n) (V*W^2*V⁻¹) (a (J (β g)).val) := by
    rw [hg₂,map_mul,map_mul,map_inv]
    exact realizes_mul _ (realizes_mul _ hVA hW₂) (realizes_inv _ hVA)
  have hWβC : Commute (cubicChargeUnit n) (V*W^2*V⁻¹) :=
    (hVC.mul_right (threeCoordinateCubic_commute p 2)).mul_right hVC.inv_right
  have hEq (k : H) (X : MatUnit (Bits n)) (hX : Commute (cubicChargeUnit n) X)
      (hXA : RealizesAction (standardSystem n) X (a (J k).val)) : project X=«Π» k := by
    rw [←hU]
    exact commuting_lift_unique (standardSystem n) _ _ (cubicChargeUnit n) _ τ hXA (hA k)
      (canonicalCubicBinaryAction_realized hF w hw)
      (hX.symm.map project) ((hC k).symm.map project) hfree
  have hEq₁ : project (W^1)=«Π» g := hEq g _ (threeCoordinateCubic_commute p 1) (by rw [hg,pow_one]; exact hW)
  have hEq₂ : project (V*W^2*V⁻¹)=«Π» (β g) := hEq (β g) _ hWβC hWβ
  let f := cubicChargeRestrictionUnit n ζ
  let R (j : ℕ) := f (cubicChargeCentralizingUnit (W^j) (threeCoordinateCubic_commute p j))
  let H := f (cubicChargeCentralizingUnit V hVC)
  have hEqC : f (cubicChargeCentralizingUnit (V*W^2*V⁻¹) hWβC)=H*R 2*H⁻¹ := by
    have hr : cubicChargeCentralizingUnit (V*W^2*V⁻¹) hWβC=
        cubicChargeCentralizingUnit V hVC*cubicChargeCentralizingUnit (W^2) (threeCoordinateCubic_commute p 2)*
          (cubicChargeCentralizingUnit V hVC)⁻¹ := Subtype.ext rfl
    rw [hr,map_mul,map_mul,map_inv]
  intro he
  have hh := he g
  rw [cubicChargeProjectiveAction_eq ζ «Π» U hU hC g (W^1) (threeCoordinateCubic_commute p 1) hEq₁,
    cubicChargeProjectiveAction_eq ζ «Π» U hU hC (β g) (V*W^2*V⁻¹) hWβC hEq₂,hEqC,
    MulAut.conj_apply,←map_inv,←map_mul,←map_mul] at hh
  change project (C*R 1*C⁻¹)=project (H*R 2*H⁻¹) at hh
  have hh' : project ((H⁻¹*C)*R 1*(H⁻¹*C)⁻¹)=project (R 2) := by
    calc
      _ = project (H⁻¹*(C*R 1*C⁻¹)*H) := by congr 1; group
      _ = project (H⁻¹*(H*R 2*H⁻¹)*H) := by simp only [map_mul,hh]
      _ = _ := by congr 1; group
  exact canonical_three_coordinate_charge_not_projectively_conjugate hn p ζ hζ hζ₀ (H⁻¹*C) hh'

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
