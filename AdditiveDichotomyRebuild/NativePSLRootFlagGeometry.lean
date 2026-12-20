import CFSG.LargeExtraspecial.A2ModSL
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherSubspaceIndex

/-! The root subgroups of the actual special linear group are indexed
by incident point-hyperplane flags. All projective automorphisms carry
one such root to another, with a permutation of the field parameter. -/
namespace AdditiveDichotomyRebuild.NativePSLRootFlagGeometry

open Matrix Module CFSG.LargeExtraspecial.A2Mod
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {K : Type} [Field K] {n : ℕ}

structure RootPair (K : Type) [Field K] (n : ℕ) where
  point : Fin n → K
  dual : Fin n → K
  point_ne_zero : point ≠ 0
  dual_ne_zero : dual ≠ 0
  incident : dual ⬝ᵥ point = 0

namespace RootPair

variable (X : RootPair K n)

def root (t : K) : SL(n,K) := tv X.point (t • X.dual)

theorem root_dot (t : K) : (t • X.dual) ⬝ᵥ X.point = 0 := by
  rw [smul_dotProduct,X.incident,smul_zero]

@[simp] theorem root_zero : X.root 0 = 1 := by simp [root]

theorem root_add (s t : K) : X.root (s+t) = X.root s * X.root t := by
  simp only [root]
  rw [add_smul,tv_mul_tv_left (X.root_dot s) (X.root_dot t)]

def rootHom : Multiplicative K →* SL(n,K) where
  toFun t := X.root t.toAdd
  map_one' := X.root_zero
  map_mul' s t := X.root_add _ _

theorem root_pow_prime {p : ℕ} [CharP K p] (t : K) : X.root t ^ p = 1 := by
  change X.rootHom (Multiplicative.ofAdd t)^p = 1
  rw [← map_pow]
  have h : (Multiplicative.ofAdd t)^p = (1 : Multiplicative K) := by
    apply Multiplicative.toAdd.injective
    change p • t = 0
    rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul]
  rw [h,map_one]

@[simp] theorem root_inv (t : K) : (X.root t)⁻¹ = X.root (-t) := by
  change (X.rootHom (Multiplicative.ofAdd t))⁻¹ =
    X.rootHom ((Multiplicative.ofAdd t)⁻¹)
  rw [map_inv]

def swap : RootPair K n :=
  ⟨X.dual,X.point,X.dual_ne_zero,X.point_ne_zero,by rw [dotProduct_comm,X.incident]⟩

theorem dualAut_root (t : K) :
    dualAut n K (proj n K (X.root t)) = proj n K (X.swap.root (-t)) := by
  rw [dualAut_proj,root_inv]
  congr 1
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_transpose]
  simp only [root]
  rw [coe_tv (X.root_dot (-t)),
    coe_tv (X.swap.root_dot (-t)),Matrix.transpose_add,Matrix.transpose_one,
    Matrix.transpose_vecMulVec,smul_vecMulVec,vecMulVec_smul]
  rfl

def field (σ : K ≃+* K) : RootPair K n where
  point i := σ (X.point i)
  dual i := σ (X.dual i)
  point_ne_zero := by
    intro h
    apply X.point_ne_zero
    funext i
    exact σ.injective ((congrFun h i).trans σ.map_zero.symm)
  dual_ne_zero := by
    intro h
    apply X.dual_ne_zero
    funext i
    exact σ.injective ((congrFun h i).trans σ.map_zero.symm)
  incident := by
    have h := congrArg σ X.incident
    simpa [dotProduct,map_sum,map_mul] using h

theorem fieldAut_root (σ : K ≃+* K) (t : K) :
    fieldAut n K σ (proj n K (X.root t)) = proj n K ((X.field σ).root (σ t)) := by
  rw [fieldAut_proj]
  congr 1
  apply Subtype.ext
  change ((X.root t : SL(n,K)) : Matrix (Fin n) (Fin n) K).map σ =
    (((X.field σ).root (σ t) : SL(n,K)) : Matrix (Fin n) (Fin n) K)
  simp only [root]
  rw [coe_tv (X.root_dot t),coe_tv ((X.field σ).root_dot (σ t))]
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,field]
  congr 1
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

private theorem gl_mul_inv (A : GL (Fin n) K) :
    (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← GeneralLinearGroup.coe_mul,mul_inv_cancel,GeneralLinearGroup.coe_one]

private theorem gl_inv_mul (A : GL (Fin n) K) :
    ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← GeneralLinearGroup.coe_mul,inv_mul_cancel,GeneralLinearGroup.coe_one]

def linear (A : GL (Fin n) K) : RootPair K n where
  point := (A : Matrix (Fin n) (Fin n) K) *ᵥ X.point
  dual := X.dual ᵥ* ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  point_ne_zero := by
    intro h
    apply X.point_ne_zero
    have he := congrArg (fun v => ((A⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) h
    rwa [Matrix.mulVec_mulVec,gl_inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] at he
  dual_ne_zero := by
    intro h
    apply X.dual_ne_zero
    have he := congrArg (fun v => v ᵥ* (A : Matrix (Fin n) (Fin n) K)) h
    rwa [Matrix.vecMul_vecMul,gl_inv_mul,Matrix.vecMul_one,Matrix.zero_vecMul] at he
  incident := by
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,gl_inv_mul,Matrix.one_mulVec,X.incident]

theorem conjAut_root (A : GL (Fin n) K) (t : K) :
    conjAut n K A (proj n K (X.root t)) = proj n K ((X.linear A).root t) := by
  rw [conjAut_proj]
  congr 1
  apply Subtype.ext
  rw [coe_slConjugation]
  simp only [root]
  rw [coe_tv (X.root_dot t),coe_tv ((X.linear A).root_dot t),
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,gl_mul_inv,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.smul_vecMul]
  rfl

end RootPair

/-- The field parameter can be permuted when the automorphism sends the
literal rank-one root associated with an incident flag to another. -/
theorem automorphism_transports_root [Finite K] (hn : 3 ≤ n)
    (α : MulAut (projectiveSL n K)) (X : RootPair K n) :
    ∃ (Y : RootPair K n) (π : Equiv.Perm K), ∀ t,
      α (proj n K (X.root t)) = proj n K (Y.root (π t)) := by
  obtain ⟨A,σ,ε,hε,rfl⟩ := (automorphism_generation hn).2 α
  rcases (show ε=0 ∨ ε=1 by omega) with rfl | rfl
  · refine ⟨(X.field σ).linear A,σ.toEquiv,fun t => ?_⟩
    rw [pow_zero,mul_one,MulAut.mul_apply,X.fieldAut_root,RootPair.conjAut_root]
    rfl
  · refine ⟨(X.swap.field σ).linear A,(Equiv.neg K).trans σ.toEquiv,fun t => ?_⟩
    rw [pow_one,MulAut.mul_apply,MulAut.mul_apply,X.dualAut_root,
      RootPair.fieldAut_root,RootPair.conjAut_root]
    rfl


abbrev OneLine (K : Type) (V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {L : Submodule K V // finrank K L = 1}

/-- A line and a line of functionals annihilating it are an incident
projective point and hyperplane. -/
abbrev IncidentFlag (K : Type) [Field K] (n : ℕ) :=
  Σ L : OneLine K (Fin n → K), OneLine K (dotOrth L.val)

private def oneLineEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) : OneLine K V ≃ OneLine K W where
  toFun L := ⟨L.val.map e.toLinearMap,(e.finrank_map_eq L.val).trans L.property⟩
  invFun L := ⟨L.val.map e.symm.toLinearMap,(e.symm.finrank_map_eq L.val).trans L.property⟩
  left_inv L := by
    apply Subtype.ext
    exact (Submodule.map_symm_eq_iff e).mpr rfl
  right_inv L := by
    apply Subtype.ext
    exact (Submodule.map_symm_eq_iff e.symm).mpr rfl

/-- Exact flag count, including the incidence restriction in each fibre. -/
theorem card_incidentFlag [Finite K] (hn : 2 ≤ n) :
    (Nat.card (IncidentFlag K n) : ℚ) =
      (((Nat.card K:ℚ)^n-1)/((Nat.card K:ℚ)-1)) *
        (((Nat.card K:ℚ)^(n-1)-1)/((Nat.card K:ℚ)-1)) := by
  classical
  let : Fintype (OneLine K (Fin n → K)) := Fintype.ofFinite _
  have hbase : (Nat.card (OneLine K (Fin n → K)) : ℚ) =
      (((Nat.card K:ℚ)^n-1)/((Nat.card K:ℚ)-1)) := by
    rw [card_finrank_eq (by omega : (1:ℕ) ≤ n),gaussianCoeff_one]
  have hFiber (L : OneLine K (Fin n → K)) :
      (Nat.card (OneLine K (dotOrth L.val)) : ℚ) =
        (((Nat.card K:ℚ)^(n-1)-1)/((Nat.card K:ℚ)-1)) := by
    have hD : finrank K (dotOrth L.val) = n-1 := by rw [finrank_dotOrth,L.property]
    let b := Module.finBasisOfFinrankEq K (dotOrth L.val) hD
    rw [Nat.card_congr (oneLineEquiv b.equivFun),
      card_finrank_eq (by omega : (1:ℕ) ≤ n-1),gaussianCoeff_one]
  rw [show Nat.card (IncidentFlag K n) =
      ∑ L : OneLine K (Fin n → K), Nat.card (OneLine K (dotOrth L.val)) by
    exact Nat.card_sigma]
  push_cast
  simp_rw [hFiber]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,hbase]

private theorem exists_nonzero_mem_oneLine {V : Type*} [AddCommGroup V] [Module K V]
    (L : OneLine K V) : ∃ v : L.val, v ≠ 0 := by
  have hpos : 0 < finrank K L.val := by rw [L.property]; decide
  letI : Module.Finite K L.val := Module.finite_of_finrank_pos hpos
  exact (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := L.val)).mp hpos

private def lineVector {V : Type*} [AddCommGroup V] [Module K V] (L : OneLine K V) : L.val :=
  (exists_nonzero_mem_oneLine L).choose

private theorem lineVector_ne_zero {V : Type*} [AddCommGroup V] [Module K V] (L : OneLine K V) :
    (lineVector L).val ≠ 0 :=
  fun h => (exists_nonzero_mem_oneLine L).choose_spec (Subtype.ext h)

/-- Representatives are used only to write the unweighted average.
Every choice gives the same average, by a permutation of parameters. -/
def flagRepresentative (F : IncidentFlag K n) : RootPair K n where
  point := (lineVector F.1).val
  dual := (lineVector F.2).val.val
  point_ne_zero := lineVector_ne_zero F.1
  dual_ne_zero := fun h => lineVector_ne_zero F.2 (Subtype.ext h)
  incident := (mem_dotOrth.mp (lineVector F.2).val.property) _ (lineVector F.1).property

theorem exists_flag_reparametrizes_root (X : RootPair K n) :
    ∃ (F : IncidentFlag K n) (e : Equiv.Perm K), ∀ t,
      X.root t = (flagRepresentative F).root (e t) := by
  let L : OneLine K (Fin n → K) := ⟨K ∙ X.point,finrank_span_singleton X.point_ne_zero⟩
  have hDual : X.dual ∈ dotOrth L.val := by
    apply mem_dotOrth.mpr
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [dotProduct_smul,X.incident,smul_zero]
  let w : dotOrth L.val := ⟨X.dual,hDual⟩
  have hw : w ≠ 0 := fun h => X.dual_ne_zero (congrArg Subtype.val h)
  let M : OneLine K (dotOrth L.val) := ⟨K ∙ w,finrank_span_singleton hw⟩
  let F : IncidentFlag K n := ⟨L,M⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (lineVector L).property
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (lineVector M).property
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact lineVector_ne_zero L (by simpa only [zero_smul] using hc.symm)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact lineVector_ne_zero M (by simpa only [zero_smul] using ha.symm)
  have hpa : a • X.dual = (flagRepresentative F).dual := congrArg Subtype.val ha
  have hpc : c • X.point = (flagRepresentative F).point := hc
  let e : Equiv.Perm K :=
    { toFun := fun t => (c*a)⁻¹*t
      invFun := fun t => (c*a)*t
      left_inv := fun t => by
        change (c*a)*((c*a)⁻¹*t) = t
        rw [← mul_assoc,mul_inv_cancel₀ (mul_ne_zero hc₀ ha₀),one_mul]
      right_inv := fun t => by
        change (c*a)⁻¹*((c*a)*t) = t
        rw [← mul_assoc,inv_mul_cancel₀ (mul_ne_zero hc₀ ha₀),one_mul] }
  refine ⟨F,e,fun t => ?_⟩
  simp only [RootPair.root]
  rw [← hpc,← hpa,tv_smul_left,smul_smul,smul_smul]
  have h : c*(e t*a) = t := by
    change c*((c*a)⁻¹*t*a) = t
    field_simp
  rw [mul_assoc,h]

end
end AdditiveDichotomyRebuild.NativePSLRootFlagGeometry
