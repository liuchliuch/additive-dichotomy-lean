import AdditiveDichotomyRebuild.NativeTetrahedralActualBlockSupport
import AdditiveDichotomyRebuild.NativeTetrahedralOddHermitianFrame
import AdditiveDichotomyRebuild.NativeTetrahedralCanonicalOddCore

/-! A natural isometry with tetrahedral block support restricts to
the literal chosen subset, with the same determinant. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open scoped BigOperators Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

abbrev OutsideWires (S : Finset I) := {i : I // i ∉ S}

def splitWires (S : Finset I) :
    (I → F) ≃ₗ[F] ((S → F) × (OutsideWires S → F)) where
  toFun x := (fun i => x i.val,fun i => x i.val)
  invFun y i := if hi : i ∈ S then y.1 ⟨i,hi⟩ else y.2 ⟨i,hi⟩
  left_inv x := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv y := by
    apply Prod.ext
    · funext i
      simp only [dif_pos i.property]
    · funext i
      simp only [dif_neg i.property]
  map_add' x y := rfl
  map_smul' a x := rfl

private def restrictBlockOperator (S : Finset I) (A : Module.End F (I → F)) :
    Module.End F (S → F) where
  toFun x i := A ((splitWires S).symm (x,0)) i.val
  map_add' x y := by
    have he : ((x+y,0) : (S → F) × (OutsideWires S → F)) = (x,0)+(y,0) := by simp
    funext i
    simp only [he,map_add,Pi.add_apply]
  map_smul' a x := by
    have he : ((a • x,0) : (S → F) × (OutsideWires S → F)) = a • (x,0) := by simp
    funext i
    simp only [he,map_smul,Pi.smul_apply,RingHom.id_apply]

private theorem splitWires_block_diagonal (S : Finset I) (A : Module.End F (I → F))
    (hOff : ∀ x i, i ∉ S → A x i = x i)
    (hOut : ∀ x : I → F, (∀ i ∈ S, x i = 0) → A x = x) :
    (splitWires S).toLinearMap.comp (A.comp (splitWires S).symm.toLinearMap) =
      (restrictBlockOperator S A).prodMap (1 : Module.End F (OutsideWires S → F)) := by
  let E := splitWires (F := F) S
  apply LinearMap.ext
  rintro ⟨y,z⟩
  have hz : A (E.symm (0,z)) = E.symm (0,z) := by
    apply hOut
    intro i hi
    change (if p : i ∈ S then (0 : S → F) ⟨i,p⟩ else z ⟨i,p⟩) = 0
    rw [dif_pos hi]
    rfl
  have he : E.symm (y,z) = E.symm (y,0)+E.symm (0,z) := by
    rw [← map_add]
    congr 1
    simp
  apply Prod.ext <;> funext i
  · change A (E.symm (y,z)) i.val = A (E.symm (y,0)) i.val
    rw [he,map_add,hz]
    change A (E.symm (y,0)) i.val + E.symm (0,z) i.val = _
    simp [E,splitWires,i.property]
  · change A (E.symm (y,z)) i.val = z i
    rw [hOff _ _ i.property]
    simp [E,splitWires,i.property]

theorem det_restrictBlockOperator (S : Finset I) (A : Module.End F (I → F))
    (hOff : ∀ x i, i ∉ S → A x i = x i)
    (hOut : ∀ x : I → F, (∀ i ∈ S, x i = 0) → A x = x) :
    (restrictBlockOperator S A).det = A.det := by
  have he := congrArg LinearMap.det (splitWires_block_diagonal S A hOff hOut)
  rw [LinearMap.det_conj,LinearMap.det_prodMap,
    Module.End.one_eq_id,LinearMap.det_id,mul_one] at he
  exact he.symm

private theorem hermitianDot_block_restrict (bar : F ≃+* F) (S : Finset I)
    (x y : I → F) (hy : ∀ i ∉ S, y i = 0) :
    hermitianDot bar (fun i : S => x i.val) (fun i : S => y i.val) = hermitianDot bar x y := by
  change (∑ i : S, bar (x i.val) * y i.val) = ∑ i : I, bar (x i) * y i
  exact (Finset.sum_coe_sort S (fun i : I => bar (x i) * y i)).trans
    (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hy i hi,mul_zero]))

/-- Compress an ambient isometry to the actual subset of wires,
retaining its unitary form and determinant. -/
theorem exists_unitary_restricted_wire_action (bar : F ≃+* F) (S : Finset I)
    (A : (I → F) ≃ₗ[F] (I → F))
    (hPair : ∀ x y, hermitianDot bar (A x) (A y) = hermitianDot bar x y)
    (hOff : ∀ x i, i ∉ S → A x i = x i)
    (hFix : ∀ x : I → F, (∀ i ∈ S, ∀ j ∈ S, x i = x j) → A x = x) :
    ∃ B : (S → F) ≃ₗ[F] (S → F),
      (∀ x y, hermitianDot bar (B x) (B y) = hermitianDot bar x y) ∧
      B (fun _ : S => 1) = (fun _ : S => 1) ∧ B.toLinearMap.det = A.toLinearMap.det ∧
      ∀ x, splitWires S (A x) = (B ((splitWires S x).1),(splitWires S x).2) := by
  let E := splitWires (F := F) S
  let B₀ := restrictBlockOperator S A.toLinearMap
  have hOut (x : I → F) (hx : ∀ i ∈ S, x i = 0) : A x = x :=
    hFix x (fun i hi j hj => (hx i hi).trans (hx j hj).symm)
  have hB (x : I → F) : E (A x) = (B₀ (E x).1,(E x).2) := by
    have h := congrArg (fun f : Module.End F ((S → F) × (OutsideWires S → F)) => f (E x))
      (splitWires_block_diagonal S A.toLinearMap hOff hOut)
    change E (A (E.symm (E x))) = (B₀ (E x).1,(E x).2) at h
    simpa only [E.symm_apply_apply] using h
  have hInj : Function.Injective B₀ := by
    intro x y h
    have hx := hB (E.symm (x,0))
    have hy := hB (E.symm (y,0))
    rw [E.apply_symm_apply] at hx hy
    have hxy : E (A (E.symm (x,0))) = E (A (E.symm (y,0))) :=
      hx.trans ((congrArg (fun u : S → F => (u,(0 : OutsideWires S → F))) h).trans hy.symm)
    exact congrArg Prod.fst (E.symm.injective (A.injective (E.injective hxy)))
  let B := LinearEquiv.ofBijective B₀
    ⟨hInj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj⟩
  refine ⟨B,?_,?_,det_restrictBlockOperator S A.toLinearMap hOff hOut,hB⟩
  · intro x y
    let x' := E.symm (x,0)
    let y' := E.symm (y,0)
    have hy (i : I) (hi : i ∉ S) : y' i = 0 := by simp [y',E,splitWires,hi]
    have hAy (i : I) (hi : i ∉ S) : A y' i = 0 := (hOff y' i hi).trans (hy i hi)
    have hxEq : (E (A x')).1 = B x := by
      have h := hB x'
      rw [show E x' = (x,0) from E.apply_symm_apply _] at h
      exact congrArg Prod.fst h
    have hyEq : (E (A y')).1 = B y := by
      have h := hB y'
      rw [show E y' = (y,0) from E.apply_symm_apply _] at h
      exact congrArg Prod.fst h
    calc
      _ = hermitianDot bar (E (A x')).1 (E (A y')).1 := by rw [hxEq,hyEq]
      _ = hermitianDot bar (A x') (A y') := hermitianDot_block_restrict bar S _ _ hAy
      _ = hermitianDot bar x' y' := hPair x' y'
      _ = hermitianDot bar (E x').1 (E y').1 := (hermitianDot_block_restrict bar S _ _ hy).symm
      _ = _ := by rw [show E x' = (x,0) from E.apply_symm_apply _,
          show E y' = (y,0) from E.apply_symm_apply _]
  · let v := E.symm ((fun _ : S => (1:F)),0)
    have hv : A v = v := by
      apply hFix
      intro i hi j hj
      simp [v,E,splitWires,hi,hj]
    have h := hB v
    rw [hv,show E v = ((fun _ : S => (1:F)),0) from E.apply_symm_apply _] at h
    exact (congrArg Prod.fst h).symm

/-- The literal matrix of a unitary natural isometry of determinant
one belongs to the pinned Axiom special unitary matrix group. -/
theorem exists_SUid_of_natural_isometry {m : ℕ} [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) (B : (Fin m → F) ≃ₗ[F] (Fin m → F))
    (hB : ∀ x y, hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) (B x) (B y) =
      hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) x y)
    (hDet : B.toLinearMap.det = 1) :
    ∃ A : CFSG.LieType.Universal.Unitary.SUid (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) m,
      (Matrix.GeneralLinearGroup.toLin A.val).toLinearEquiv = B := by
  let bar := CFSG.LieType.BorelTits.unitaryInvolution F 2 1
  let E := LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin m → F)
  let M : GL (Fin m) F := Matrix.GeneralLinearGroup.toLin.symm (E.symm B)
  have hE : (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv = B := by
    change E (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm _)) = B
    rw [MulEquiv.apply_symm_apply,E.apply_symm_apply]
  have hM : Matrix.toLin' M.val = B.toLinearMap :=
    congrArg LinearEquiv.toLinearMap hE
  have hGram := (CFSG.ClassicalGroups.UnitaryFlag.gramForm_isometry_iff
    (NativeCanonicalWeilOrbits.fourField hF) (1 : Matrix (Fin m) (Fin m) F) M.val).mp (by
    intro x y
    have hx := congrArg (fun T : Module.End F (Fin m → F) => T x) hM
    have hy := congrArg (fun T : Module.End F (Fin m → F) => T y) hM
    change M.val *ᵥ x = B x at hx
    change M.val *ᵥ y = B y at hy
    rw [hx,hy]
    simpa only [CFSG.ClassicalGroups.UnitaryFlag.gramForm_apply,Matrix.one_mulVec,
      dotProduct,hermitianDot,CFSG.LieType.BorelTits.unitaryInvolution_apply,
      (NativeCanonicalWeilOrbits.fourField hF).bar_apply,pow_one] using hB x y)
  have hbar : M.val.map (NativeCanonicalWeilOrbits.fourField hF).bar = M.val.map bar := by
    ext i j
    simp [bar,(NativeCanonicalWeilOrbits.fourField hF).bar_apply,
      CFSG.LieType.BorelTits.unitaryInvolution_apply,frobenius_def]
  refine ⟨⟨M,CFSG.LieType.Universal.Unitary.mem_SUid.mpr ⟨?_,?_⟩⟩,hE⟩
  · rw [← LinearMap.det_toLin',hM,hDet]
  · simpa only [hbar,CFSG.LieType.Universal.Unitary.conjTr,Matrix.mul_one] using hGram

private def lastWireCoordinates (m : ℕ) :
    (Fin (m+1) → F) ≃ₗ[F] ((Fin m → F) × F) where
  toFun x := (Fin.init x,x (Fin.last m))
  invFun p := Fin.snoc (α := fun _ => F) p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by
    change (Fin.init (Fin.snoc (α := fun _ => F) p.1 p.2),
      Fin.snoc (α := fun _ => F) p.1 p.2 (Fin.last m)) = p
    simp only [Fin.init_snoc,Fin.snoc_last,Prod.mk.eta]
  map_add' x y := rfl
  map_smul' a x := rfl

/-- A special unitary matrix fixing the last norm-one line pointwise
is the identity there and special unitary on the prefix. -/
theorem exists_special_unitary_prefix {m : ℕ} [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) (A : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hA : ∀ x y, hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) (A x) (A y) =
      hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) x y)
    (hAe : A (Pi.single (Fin.last m) 1) = Pi.single (Fin.last m) 1)
    (hdet : A.toLinearMap.det = 1) :
    ∃ V : CFSG.LieType.Universal.Unitary.SUid (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) m,
      A = extendNatural (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv := by
  classical
  let bar := CFSG.LieType.BorelTits.unitaryInvolution F 2 1
  let e : Fin (m+1) → F := Pi.single (Fin.last m) 1
  let T := lastWireCoordinates (F := F) m
  let U := Fin m → F
  let C : Module.End F (U × F) := T.toLinearMap.comp (A.toLinearMap.comp T.symm.toLinearMap)
  let B : Module.End F U := (LinearMap.fst F U F).comp (C.comp (LinearMap.inl F U F))
  have hLast (x : Fin (m+1) → F) : A x (Fin.last m) = x (Fin.last m) := by
    have he := hA e x
    rw [show A e = e from hAe] at he
    simpa [e,hermitianDot,Pi.single_apply,apply_ite,Finset.sum_ite_eq'] using he
  have he (c : F) : T.symm (0,c) = c • e := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [T,lastWireCoordinates,e,Fin.castSucc_ne_last,Pi.single_apply]
  have hC : C = B.prodMap (1 : Module.End F F) := by
    apply LinearMap.ext
    rintro ⟨x,c⟩
    have hsum : (x,c) = (x,0)+(0,c) := by simp
    have h1 : C (x,0) = (B x,0) := by
      apply Prod.ext
      · rfl
      · change A (T.symm (x,0)) (Fin.last m) = 0
        rw [hLast]
        change Fin.snoc (α := fun _ => F) x (0 : F) (Fin.last m) = 0
        simp only [Fin.snoc_last]
    have h2 : C (0,c) = (0,c) := by
      change T (A (T.symm (0,c))) = (0,c)
      rw [he,map_smul,show A e = e from hAe,← he,T.apply_symm_apply]
    change C (x,c) = (B x,c)
    rw [hsum,map_add,h1,h2]
    simp
  have hBInj : Function.Injective B := by
    intro x y h
    have he : C (x,0) = C (y,0) := by rw [hC]; exact Prod.ext h rfl
    exact congrArg Prod.fst (T.symm.injective (A.injective (T.injective he)))
  let W := LinearEquiv.ofBijective B
    ⟨hBInj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hBInj⟩
  have hBdet : B.det = 1 := by
    have hz := congrArg LinearMap.det hC
    rw [show C.det = A.toLinearMap.det by
      apply LinearMap.det_conj,LinearMap.det_prodMap,Module.End.one_eq_id,LinearMap.det_id,mul_one,hdet] at hz
    exact hz.symm
  have hAM : A = extendNatural W := by
    apply LinearEquiv.ext
    intro x
    apply T.injective
    have he := congrArg (fun f : Module.End F (U × F) => f (T x)) hC
    change T (A (T.symm (T x))) = (B (T x).1,(T x).2) at he
    rw [T.symm_apply_apply] at he
    exact he.trans (by
      change (B (Fin.init x),x (Fin.last m)) =
        (Fin.init (Fin.snoc (α := fun _ => F) (W (Fin.init x)) (x (Fin.last m))),
          Fin.snoc (α := fun _ => F) (W (Fin.init x)) (x (Fin.last m)) (Fin.last m))
      rw [Fin.init_snoc,Fin.snoc_last]
      rfl)
  have hW (x y : U) : hermitianDot bar (W x) (W y) = hermitianDot bar x y := by
    have he := hA (Fin.snoc (α := fun _ => F) x 0) (Fin.snoc (α := fun _ => F) y 0)
    rw [hAM] at he
    change hermitianDot bar
      (Fin.snoc (α := fun _ => F) (W (Fin.init (Fin.snoc (α := fun _ => F) x 0)))
        ((Fin.snoc (α := fun _ => F) x 0) (Fin.last m)))
      (Fin.snoc (α := fun _ => F) (W (Fin.init (Fin.snoc (α := fun _ => F) y 0)))
        ((Fin.snoc (α := fun _ => F) y 0) (Fin.last m))) = _ at he
    simp only [Fin.init_snoc,Fin.snoc_last] at he
    unfold hermitianDot at he ⊢
    simpa only [Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,mul_zero,add_zero] using he
  obtain ⟨V,hWV⟩ := exists_SUid_of_natural_isometry hF W hW hBdet
  exact ⟨V,hAM.trans (congrArg extendNatural hWV.symm)⟩

/-- The ambient restriction is exactly the odd canonical natural action
on the enumerated block and the identity on the other wires. -/
theorem exists_canonical_odd_block_operator {m : ℕ} [Finite F] [CharP F 2]
    (hF : Nat.card F = 4) (S : Finset I) (e : S ≃ Fin (m+1))
    (A : (I → F) ≃ₗ[F] (I → F))
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQe : Q (Pi.single (Fin.last m) 1) = (fun _ => 1))
    (hQ : ∀ x y, hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) x y)
    (hA : ∀ x y, hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) (A x) (A y) =
      hermitianDot (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) x y)
    (hOff : ∀ x i, i ∉ S → A x i = x i)
    (hFix : ∀ x : I → F, (∀ i ∈ S, ∀ j ∈ S, x i = x j) → A x = x)
    (hDet : A.toLinearMap.det = 1) :
    let E := LinearEquiv.funCongrLeft F F e
    ∃ (V : CFSG.LieType.Universal.Unitary.SUid (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) m)
      (L : CFSG.LieType.Universal.Unitary.SUid (CFSG.LieType.BorelTits.unitaryInvolution F 2 1) (m+1)),
      (Matrix.GeneralLinearGroup.toLin L.val).toLinearEquiv =
        oddNaturalAction Q (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv ∧
      ∀ x, splitWires S (A x) =
        (E (oddNaturalAction Q (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv
          (E.symm ((splitWires S x).1))),(splitWires S x).2) := by
  intro E
  let bar := CFSG.LieType.BorelTits.unitaryInvolution F 2 1
  obtain ⟨B,hB,hB₁,hDetB,hAB⟩ := exists_unitary_restricted_wire_action bar S A hA hOff hFix
  have hE (x y : Fin (m+1) → F) : hermitianDot bar (E x) (E y) = hermitianDot bar x y := by
    change (∑ i : S, bar (x (e i)) * y (e i)) = ∑ i, bar (x i) * y i
    exact Equiv.sum_comp e (fun i => bar (x i) * y i)
  let P := Q.trans E
  have hP (x y : Fin (m+1) → F) : hermitianDot bar (P x) (P y) = hermitianDot bar x y := by
    change hermitianDot bar (E (Q x)) (E (Q y)) = _
    rw [hE,hQ]
  let T := P.trans (B.trans P.symm)
  have hT (x y : Fin (m+1) → F) : hermitianDot bar (T x) (T y) = hermitianDot bar x y := by
    rw [← hP (T x) (T y)]
    change hermitianDot bar (P (P.symm (B (P x)))) (P (P.symm (B (P y)))) = _
    rw [P.apply_symm_apply,P.apply_symm_apply,hB,hP]
  have hT₁ : T (Pi.single (Fin.last m) 1) = Pi.single (Fin.last m) 1 := by
    have hp : P (Pi.single (Fin.last m) 1) = fun _ => 1 := by
      change E (Q (Pi.single (Fin.last m) 1)) = _
      rw [hQe]
      rfl
    change P.symm (B (P (Pi.single (Fin.last m) 1))) = _
    rw [hp,hB₁,← hp,P.symm_apply_apply]
  have hDetT : T.toLinearMap.det = 1 := by
    change (P.symm.toLinearMap.comp (B.toLinearMap.comp P.toLinearMap)).det = 1
    calc
      _ = B.toLinearMap.det := by
        simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj B.toLinearMap P.symm
      _ = 1 := hDetB.trans hDet
  obtain ⟨V,hV⟩ := exists_special_unitary_prefix hF T hT hT₁ hDetT
  let B₁ := E.trans (B.trans E.symm)
  have hB₁p (x y : Fin (m+1) → F) : hermitianDot bar (B₁ x) (B₁ y) = hermitianDot bar x y := by
    rw [← hE (B₁ x) (B₁ y)]
    change hermitianDot bar (E (E.symm (B (E x)))) (E (E.symm (B (E y)))) = _
    rw [E.apply_symm_apply,E.apply_symm_apply,hB,hE]
  have hB₁d : B₁.toLinearMap.det = 1 := by
    change (E.symm.toLinearMap.comp (B.toLinearMap.comp E.toLinearMap)).det = 1
    calc
      _ = B.toLinearMap.det := by
        simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj B.toLinearMap E.symm
      _ = 1 := hDetB.trans hDet
  have hB₁V : B₁ = oddNaturalAction Q (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv := by
    apply LinearEquiv.ext
    intro x
    have he := congrArg (fun L : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F) =>
      Q (L (Q.symm x))) hV
    change Q (Q.symm (E.symm (B (E (Q (Q.symm x)))))) = _ at he
    rw [Q.apply_symm_apply,Q.apply_symm_apply] at he
    exact he
  obtain ⟨L,hL⟩ := exists_SUid_of_natural_isometry hF B₁ hB₁p hB₁d
  refine ⟨V,L,hL.trans hB₁V,fun x => ?_⟩
  rw [hAB]
  congr 1
  let y := E.symm (splitWires S x).1
  have h := congrArg (fun L : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F) => E (Q (L (Q.symm y)))) hV
  change E (Q (Q.symm (E.symm (B (E (Q (Q.symm y))))))) =
    E (oddNaturalAction Q (Matrix.GeneralLinearGroup.toLin V.val).toLinearEquiv y) at h
  rw [Q.apply_symm_apply,Q.apply_symm_apply,E.apply_symm_apply,E.apply_symm_apply] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
