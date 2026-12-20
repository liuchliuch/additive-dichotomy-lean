import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUCentralizer
import Mathlib.FieldTheory.Finite.GaloisField

/-! Conjugating the scalar commuting algebra of natural SU gives the
field-automorphism homomorphism of its binary normalizer. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.ClassicalGroups.Unitary

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

abbrev BinaryAutomorphism (K : Type) [Field K] (n : ℕ) :=
  Multiplicative (AddAut (Fin n → K))

abbrev naturalSUAction (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :
    naturalSU K n →* BinaryAutomorphism K n :=
  DistribMulAction.toAddAut (naturalSU K n) (Fin n → K)

abbrev suImage (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :
    Subgroup (BinaryAutomorphism K n) := (naturalSUAction K n).range

abbrev suNormalizer (K : Type) [Field K] [Finite K] [CharP K 2] (n : ℕ) :
    Subgroup (BinaryAutomorphism K n) := Subgroup.normalizer (suImage K n)

omit [DecidableEq K] in
@[simp] theorem naturalSUAction_apply (g : naturalSU K n) (x : Fin n → K) :
    (naturalSUAction K n g).toAdd x = g • x := rfl

omit [DecidableEq K] in
theorem naturalSUAction_injective : Function.Injective (naturalSUAction K n) := by
  intro g h he
  exact ext_smul _ fun x => congrArg (fun f : BinaryAutomorphism K n => f.toAdd x) he

omit [Fintype K] [DecidableEq K] [CharP K 2] in
@[simp] theorem binaryAutomorphism_mul_apply (f g : BinaryAutomorphism K n) (x : Fin n → K) :
    (f * g).toAdd x = f.toAdd (g.toAdd x) := rfl

omit [Fintype K] [DecidableEq K] [CharP K 2] in
@[simp] theorem binaryAutomorphism_one_apply (x : Fin n → K) :
    (1 : BinaryAutomorphism K n).toAdd x = x := rfl

omit [Fintype K] [DecidableEq K] [CharP K 2] in
@[simp] theorem binaryAutomorphism_inv_apply (f : BinaryAutomorphism K n) (x : Fin n → K) :
    f⁻¹.toAdd x = f.toAdd.symm x := rfl

omit [DecidableEq K] in
/-- A normalizing automorphism transports every natural SU action
through itself in both directions. -/
theorem exists_unitary_pull (f : suNormalizer K n) (g : naturalSU K n) :
    ∃ h : naturalSU K n, ∀ x, f.val.toAdd (h • x) = g • f.val.toAdd x := by
  have hg : naturalSUAction K n g ∈ suImage K n := ⟨g,rfl⟩
  obtain ⟨h,hh⟩ := (Subgroup.mem_normalizer_iff''.mp f.property (naturalSUAction K n g)).mp hg
  refine ⟨h,fun x => ?_⟩
  have hx := congrArg (fun e : BinaryAutomorphism K n => e.toAdd x) hh
  simp only [naturalSUAction_apply,binaryAutomorphism_mul_apply,binaryAutomorphism_inv_apply] at hx
  rw [hx,AddEquiv.apply_symm_apply]

private def base (hn : 0 < n) : Fin n → K := Pi.single ⟨0,hn⟩ 1

omit [Fintype K] [DecidableEq K] [CharP K 2] in
private theorem scalar_ext (hn : 0 < n) {a b : K} (h : ∀ x : Fin n → K, a • x = b • x) :
    a = b := by
  simpa [base] using congrFun (h (base hn)) (⟨0,hn⟩ : Fin n)

private def scalarConjugate (f : BinaryAutomorphism K n) (a : K) :
    (Fin n → K) →+ (Fin n → K) :=
  f.toAdd.toAddMonoidHom.comp ((DistribSMul.toAddMonoidHom (Fin n → K) a).comp
    f.toAdd.symm.toAddMonoidHom)

private theorem scalarConjugate_commutes (f : suNormalizer K n) (a : K)
    (g : naturalSU K n) (x : Fin n → K) :
    scalarConjugate f.val a (g • x) = g • scalarConjugate f.val a x := by
  obtain ⟨h,hh⟩ := exists_unitary_pull f g
  have hx : f.val.toAdd.symm (g • x) = h • f.val.toAdd.symm x := by
    apply f.val.toAdd.injective
    rw [AddEquiv.apply_symm_apply,hh,AddEquiv.apply_symm_apply]
  change f.val.toAdd (a • f.val.toAdd.symm (g • x)) = g • f.val.toAdd (a • f.val.toAdd.symm x)
  rw [hx,smul_comm a,hh]

private def scalarCoefficient (hn : 0 < n) (f : BinaryAutomorphism K n) (a : K) : K :=
  scalarConjugate f a (base hn) ⟨0,hn⟩

private theorem scalarSemilinear (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) (a : K) (x : Fin n → K) :
    f.val.toAdd (a • x) = scalarCoefficient (by omega) f.val a • f.val.toAdd x := by
  obtain ⟨c,hc⟩ := naturalSU_commuting_addMonoidHom_eq_scalar hK hn
    (scalarConjugate f.val a) (scalarConjugate_commutes f a)
  have hcoef : scalarCoefficient (by omega) f.val a = c := by
    unfold scalarCoefficient
    rw [hc]
    simp [base]
  rw [hcoef]
  have h := hc (f.val.toAdd x)
  change f.val.toAdd (a • f.val.toAdd.symm (f.val.toAdd x)) = c • f.val.toAdd x at h
  rwa [AddEquiv.symm_apply_apply] at h

private def normalizerAutomorphism (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) : RingAut K where
  toFun := scalarCoefficient (by omega) f.val
  invFun := scalarCoefficient (by omega) f⁻¹.val
  left_inv a := by
    apply scalar_ext (by omega : 0 < n)
    intro x
    have h := scalarSemilinear hK hn f⁻¹ (scalarCoefficient (by omega) f.val a) (f.val.toAdd x)
    change f.val.toAdd.symm _ = _ at h
    rw [← scalarSemilinear hK hn f a x] at h
    simpa only [Subgroup.coe_inv,binaryAutomorphism_inv_apply,AddEquiv.symm_apply_apply] using h.symm
  right_inv a := by
    apply scalar_ext (by omega : 0 < n)
    intro x
    have h := scalarSemilinear hK hn f (scalarCoefficient (by omega) f⁻¹.val a) (f.val.toAdd.symm x)
    have h' := scalarSemilinear hK hn f⁻¹ a x
    simp only [Subgroup.coe_inv,binaryAutomorphism_inv_apply] at h h'
    rw [← h',AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply] at h
    exact h.symm
  map_add' a b := by
    apply scalar_ext (by omega : 0 < n)
    intro x
    obtain ⟨y,rfl⟩ := f.val.toAdd.surjective x
    rw [← scalarSemilinear hK hn f, add_smul, map_add, add_smul,
      scalarSemilinear hK hn f a y, scalarSemilinear hK hn f b y]
  map_mul' a b := by
    apply scalar_ext (by omega : 0 < n)
    intro x
    obtain ⟨y,rfl⟩ := f.val.toAdd.surjective x
    rw [← scalarSemilinear hK hn f, mul_smul, scalarSemilinear hK hn f a (b • y),
      scalarSemilinear hK hn f b y, mul_smul]

/-- The actual field automorphism component of binary normalization. -/
def normalizerFieldHom (hK : Fintype.card K = 4) (hn : 4 ≤ n) : suNormalizer K n →* RingAut K where
  toFun := normalizerAutomorphism hK hn
  map_one' := by
    ext a
    apply scalar_ext (by omega : 0 < n)
    intro x
    exact (scalarSemilinear hK hn (1 : suNormalizer K n) a x).symm
  map_mul' f g := by
    ext a
    apply scalar_ext (by omega : 0 < n)
    intro x
    obtain ⟨y,rfl⟩ := (f*g).val.toAdd.surjective x
    change scalarCoefficient (by omega) (f*g).val a • f.val.toAdd (g.val.toAdd y) =
      scalarCoefficient (by omega) f.val (scalarCoefficient (by omega) g.val a) •
        f.val.toAdd (g.val.toAdd y)
    rw [show scalarCoefficient (by omega) (f*g).val a • f.val.toAdd (g.val.toAdd y) =
      f.val.toAdd (g.val.toAdd (a • y)) from (scalarSemilinear hK hn (f*g) a y).symm]
    rw [scalarSemilinear hK hn g a y,scalarSemilinear hK hn f]

theorem normalizerFieldHom_smul (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) (a : K) (x : Fin n → K) :
    f.val.toAdd (a • x) = normalizerFieldHom hK hn f a • f.val.toAdd x :=
  scalarSemilinear hK hn f a x

theorem normalizerFieldHom_eq_one_iff (hK : Fintype.card K = 4) (hn : 4 ≤ n)
    (f : suNormalizer K n) : normalizerFieldHom hK hn f = 1 ↔
      ∀ (a : K) x, f.val.toAdd (a • x) = a • f.val.toAdd x := by
  constructor
  · intro hf a x
    rw [normalizerFieldHom_smul hK hn,hf,RingAut.one_apply]
  · intro h
    ext a
    apply scalar_ext (by omega : 0 < n)
    intro x
    obtain ⟨y,rfl⟩ := f.val.toAdd.surjective x
    exact (normalizerFieldHom_smul hK hn f a y).symm.trans (h a y)

omit [DecidableEq K] in
theorem ringAut_four_card (hK : Fintype.card K = 4) : Nat.card (RingAut K) = 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let _ : FiniteDimensional (ZMod 2) K := Module.Finite.of_finite
  let e : RingAut K ≃ (K ≃ₐ[ZMod 2] K) :=
    { toFun := fun σ =>
        AlgEquiv.ofRingEquiv (f := σ) (by
          intro x
          obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
          simp)
      invFun := AlgEquiv.toRingEquiv
      left_inv := fun σ => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  have hdim : Module.finrank (ZMod 2) K = 2 :=
    Nat.pow_right_injective (by decide : 1 < (2:ℕ))
      ((FiniteField.pow_finrank_eq_card 2 K).trans (show Fintype.card K = 2^2 from hK))
  exact (Nat.card_congr e).trans ((IsGalois.card_aut_eq_finrank (ZMod 2) K).trans hdim)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
