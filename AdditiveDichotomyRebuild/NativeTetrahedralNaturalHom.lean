import AdditiveDichotomyRebuild.NativeTetrahedralNaturalPlacementMatch

/-! The ordinary canonical prefix group acts by a genuine special
unitary homomorphism on the full odd natural module. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open NativeCanonicalWeilOrbits CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [Finite F] [CharP F 2] {m : ℕ}

private def prefixLast (m : ℕ) :
    (Fin (m+1) → F) ≃ₗ[F] ((Fin m → F) × F) where
  toFun x := (Fin.init x,x (Fin.last m))
  invFun p := Fin.snoc (α := fun _ => F) p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by
    change (Fin.init (Fin.snoc (α := fun _ => F) p.1 p.2),
      Fin.snoc (α := fun _ => F) p.1 p.2 (Fin.last m)) = p
    simp only [Fin.init_snoc,Fin.snoc_last,Prod.mk.eta]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem det_extendNatural (L : (Fin m → F) ≃ₗ[F] (Fin m → F)) :
    (extendNatural L).toLinearMap.det = L.toLinearMap.det := by
  let E := prefixLast (F := F) m
  have he : E.toLinearMap.comp ((extendNatural L).toLinearMap.comp E.symm.toLinearMap) =
      L.toLinearMap.prodMap (1 : Module.End F F) := by
    apply LinearMap.ext
    rintro ⟨x,c⟩
    change (Fin.init (Fin.snoc (α := fun _ => F) (L (Fin.init (Fin.snoc (α := fun _ => F) x c))) ((Fin.snoc (α := fun _ => F) x c) (Fin.last m))),
      Fin.snoc (α := fun _ => F) (L (Fin.init (Fin.snoc (α := fun _ => F) x c))) ((Fin.snoc (α := fun _ => F) x c) (Fin.last m)) (Fin.last m)) =
        (L x,c)
    simp only [Fin.init_snoc,Fin.snoc_last]
  have hu := congrArg LinearMap.det he
  rwa [LinearMap.det_conj,LinearMap.det_prodMap,Module.End.one_eq_id,
    LinearMap.det_id,mul_one] at hu

private def extendNaturalHom :
    ((Fin m → F) ≃ₗ[F] (Fin m → F)) →* ((Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F)) where
  toFun := extendNatural
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact Fin.snoc_init_self x
  map_mul' L V := by
    apply LinearEquiv.ext
    intro x
    change Fin.snoc (α := fun _ => F) (L (V (Fin.init x))) (x (Fin.last m)) =
      Fin.snoc (α := fun _ => F) (L (Fin.init (Fin.snoc (α := fun _ => F) (V (Fin.init x)) (x (Fin.last m)))))
        ((Fin.snoc (α := fun _ => F) (V (Fin.init x)) (x (Fin.last m))) (Fin.last m))
    rw [Fin.init_snoc,Fin.snoc_last]

def standardNaturalLinear (n : ℕ) :
    SUid (unitaryInvolution F 2 1) n →* ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n → F)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (SUid (unitaryInvolution F 2 1) n).subtype)

theorem standardNaturalLinear_injective (n : ℕ) :
    Function.Injective (standardNaturalLinear (F := F) n) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin n → F)).injective.comp
    (Matrix.GeneralLinearGroup.toLin.injective.comp Subtype.val_injective)

private theorem exists_suid_oddNatural (hF : Nat.card F = 4)
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQ : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (unitaryInvolution F 2 1) x y)
    (a : SUid (unitaryInvolution F 2 1) m) :
    ∃ A : SUid (unitaryInvolution F 2 1) (m+1),
      standardNaturalLinear (m+1) A = oddNaturalAction Q (standardNaturalLinear m a) := by
  let B := standardNaturalLinear m a
  let bar := unitaryInvolution F 2 1
  have hB (x y : Fin m → F) : hermitianDot bar (B x) (B y) = hermitianDot bar x y :=
    suid_natural_preserves_wire_hermitian hF a x y
  have hExt (x y : Fin (m+1) → F) :
      hermitianDot bar (extendNatural B x) (extendNatural B y) = hermitianDot bar x y := by
    change hermitianDot bar (Fin.snoc (α := fun _ => F) (B (Fin.init x)) (x (Fin.last m)))
      (Fin.snoc (α := fun _ => F) (B (Fin.init y)) (y (Fin.last m))) = hermitianDot bar x y
    simp only [hermitianDot,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
    exact congrArg (· + bar (x (Fin.last m)) * y (Fin.last m)) (hB (Fin.init x) (Fin.init y))
  have hDet : B.toLinearMap.det = 1 := by
    change (Matrix.toLin' a.val.val).det = 1
    rw [LinearMap.det_toLin']
    exact (mem_SUid.mp a.property).1
  apply exists_SUid_of_natural_isometry hF (oddNaturalAction Q B)
  · intro x y
    change hermitianDot bar (Q (extendNatural B (Q.symm x))) (Q (extendNatural B (Q.symm y))) = _
    rw [hQ,hExt,← hQ (Q.symm x) (Q.symm y),Q.apply_symm_apply,Q.apply_symm_apply]
  · change (Q.toLinearMap.comp ((extendNatural B).toLinearMap.comp Q.symm.toLinearMap)).det = 1
    rw [LinearMap.det_conj,det_extendNatural,hDet]

/-- Canonical ordinary action on the full odd natural register,
including the actual fixed line. -/
def oddNaturalSUidHom (hF : Nat.card F = 4)
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQ : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (unitaryInvolution F 2 1) x y) :
    SUid (unitaryInvolution F 2 1) m →* SUid (unitaryInvolution F 2 1) (m+1) := by
  let d (a : SUid (unitaryInvolution F 2 1) m) := (exists_suid_oddNatural hF Q hQ a).choose
  have hd (a : SUid (unitaryInvolution F 2 1) m) :
      standardNaturalLinear (m+1) (d a) =
        ((MulAut.conj Q).toMonoidHom.comp (extendNaturalHom.comp (standardNaturalLinear m))) a :=
    (exists_suid_oddNatural hF Q hQ a).choose_spec
  refine { toFun := d, map_one' := ?_, map_mul' := ?_ }
  · apply standardNaturalLinear_injective (m+1)
    rw [hd,map_one,map_one]
  · intro a b
    apply standardNaturalLinear_injective (m+1)
    rw [hd,map_mul,map_mul,hd,hd]

theorem oddNaturalSUidHom_action (hF : Nat.card F = 4)
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQ : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (unitaryInvolution F 2 1) x y)
    (g : SUid (unitaryInvolution F 2 1) m) :
    standardNaturalLinear (m+1) (oddNaturalSUidHom hF Q hQ g) =
      oddNaturalAction Q (standardNaturalLinear m g) :=
  (exists_suid_oddNatural hF Q hQ g).choose_spec

theorem oddNaturalSUidHom_injective (hF : Nat.card F = 4)
    (Q : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F))
    (hQ : ∀ x y, hermitianDot (unitaryInvolution F 2 1) (Q x) (Q y) =
      hermitianDot (unitaryInvolution F 2 1) x y) :
    Function.Injective (oddNaturalSUidHom hF Q hQ) := by
  intro a b h
  apply standardNaturalLinear_injective m
  apply LinearEquiv.ext
  intro x
  have he := congrArg (standardNaturalLinear (m+1)) h
  rw [oddNaturalSUidHom_action,oddNaturalSUidHom_action] at he
  have hv := congrArg (fun L : (Fin (m+1) → F) ≃ₗ[F] (Fin (m+1) → F) =>
    Fin.init (Q.symm (L (Q (Fin.snoc (α := fun _ => F) x 0))))) he
  change Fin.init (Q.symm (Q (extendNatural (standardNaturalLinear m a)
    (Q.symm (Q (Fin.snoc (α := fun _ => F) x 0)))))) =
    Fin.init (Q.symm (Q (extendNatural (standardNaturalLinear m b)
      (Q.symm (Q (Fin.snoc (α := fun _ => F) x 0)))))) at hv
  have hinit (L : (Fin m → F) ≃ₗ[F] (Fin m → F)) (z : Fin (m+1) → F) :
      Fin.init (extendNatural L z) = L (Fin.init z) := by
    change Fin.init (Fin.snoc (α := fun _ => F) (L (Fin.init z)) (z (Fin.last m))) = _
    rw [Fin.init_snoc]
  simpa only [Q.symm_apply_apply,hinit,Fin.init_snoc] using hv

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
