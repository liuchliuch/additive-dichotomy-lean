import AdditiveDichotomyRebuild.NativeEvenSiegelQuadraticWeight
import CFSG.RankThree.CentralLift.DefiningSymplectic
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations
import CFSG.FeitThompson.Representations.AbelianGroupIrreducibleCharacters
import CFSG.FeitThompson.Representations.TensorAndDualCharacters
import CFSG.LinearAlgebra.CoprimeActions.DistinctCharacterEigenvectorIndependent

/-! Binary Siegel characters are separated by elementary linear
coordinate shears in the literal symplectic Levi subgroup. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.RankThree.Classical
open CFSG.RankThree.CentralLift (coe_leviSp_conj)
open CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeyl (leviSp)
open Matrix Representation Module
open scoped Matrix BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {F : Type} [Field F] [CharP F 2] {a : ℕ}

private def siegelShearCross (v w : Fin a → F) : siegelSymmetricSubmodule a F :=
  ⟨vecMulVec v w+vecMulVec w v,by
    ext i j
    simp only [transpose_apply,Matrix.add_apply,vecMulVec_apply]
    ring⟩

private theorem siegelShearCross_comm (v w : Fin a → F) :
    siegelShearCross v w=siegelShearCross w v := by
  apply Subtype.ext
  exact add_comm _ _

private theorem siegelShearCross_self (v : Fin a → F) :
    siegelShearCross v v=0 := by
  apply Subtype.ext
  ext i j
  simp only [siegelShearCross,Matrix.add_apply,vecMulVec_apply,Submodule.coe_zero,Matrix.zero_apply]
  rw [←two_mul,CharTwo.two_eq_zero,zero_mul]

private theorem siegelShearCross_add_right (v w z : Fin a → F) :
    siegelShearCross v (w+z)=siegelShearCross v w+siegelShearCross v z := by
  apply Subtype.ext
  change vecMulVec v (w+z)+vecMulVec (w+z) v=_
  rw [vecMulVec_add,add_vecMulVec]
  change vecMulVec v w+vecMulVec v z+(vecMulVec w v+vecMulVec z v)=
    vecMulVec v w+vecMulVec w v+(vecMulVec v z+vecMulVec z v)
  abel

private theorem siegelShearCross_smul_right (v w : Fin a → F) (t : F) :
    siegelShearCross v (t • w)=t • siegelShearCross v w := by
  apply Subtype.ext
  change vecMulVec v (t • w)+vecMulVec (t • w) v=t • (vecMulVec v w+vecMulVec w v)
  rw [vecMulVec_smul,smul_vecMulVec,smul_add]

private def siegelCongruence (A : GL (Fin a) F) :
    Multiplicative (siegelSymmetricSubmodule a F) →*
      Multiplicative (siegelSymmetricSubmodule a F) where
  toFun x := Multiplicative.ofAdd ⟨(A:Matrix (Fin a) (Fin a) F)*x.toAdd.val*
    (A:Matrix (Fin a) (Fin a) F)ᵀ,by
      change ((A:Matrix (Fin a) (Fin a) F)*x.toAdd.val*(A:Matrix (Fin a) (Fin a) F)ᵀ)ᵀ =
        (A:Matrix (Fin a) (Fin a) F)*x.toAdd.val*(A:Matrix (Fin a) (Fin a) F)ᵀ
      rw [transpose_mul,transpose_mul,transpose_transpose,x.toAdd.property,mul_assoc]⟩
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    change _ * 0 * _ = 0
    rw [Matrix.mul_zero,Matrix.zero_mul]
  map_mul' x y := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    change _ * (x.toAdd.val+y.toAdd.val) * _ =
      _ * x.toAdd.val * _ + _ * y.toAdd.val * _
    rw [Matrix.mul_add,Matrix.add_mul]

private theorem siegelCongruence_eq_conj (A : GL (Fin a) F)
    (x : Multiplicative (siegelSymmetricSubmodule a F)) :
    siegelModelParameter a F (siegelCongruence A x) =
      leviSp A*siegelModelParameter a F x*(leviSp A)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  exact (coe_leviSp_conj A (coe_siegelElt x.toAdd.property)).symm

private theorem siegelCongruence_cross (A : GL (Fin a) F) (v w : Fin a → F) :
    siegelCongruence A (Multiplicative.ofAdd (siegelShearCross v w)) =
      Multiplicative.ofAdd (siegelShearCross
        ((A:Matrix (Fin a) (Fin a) F) *ᵥ v) ((A:Matrix (Fin a) (Fin a) F) *ᵥ w)) := by
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  change (A:Matrix (Fin a) (Fin a) F)*(vecMulVec v w+vecMulVec w v)*
      (A:Matrix (Fin a) (Fin a) F)ᵀ=_
  rw [Matrix.mul_add,Matrix.add_mul]
  change _ = vecMulVec _ _+vecMulVec _ _
  simp only [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

private abbrev ShearIndex (p q : Fin a) := {i : Fin a // i ≠ p ∧ i ≠ q}

private def shearRow (p q : Fin a) (f : ShearIndex p q → F) : Fin a → F :=
  fun i => if h : i ≠ p ∧ i ≠ q then f ⟨i,h⟩ else 0

private def coordinateShear (p q : Fin a) (f g : ShearIndex p q → F) :
    GL (Fin a) F :=
  let N := vecMulVec (Pi.single p 1) (shearRow p q f)+
    vecMulVec (Pi.single q 1) (shearRow p q g)
  have hs : N*N=0 := by
    dsimp only [N]
    simp [Matrix.add_mul,Matrix.mul_add,vecMulVec_mul_vecMulVec,dotProduct_single_one,shearRow]
  Units.mkOfMulEqOne (1+N) (1+N) (by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hs,add_zero]
    rw [add_assoc]
    have h : N+N=0 := by
      ext i j
      rw [Matrix.add_apply,←two_mul,CharTwo.two_eq_zero,zero_mul,Matrix.zero_apply]
    rw [h,add_zero])

private theorem coordinateShear_basis (p q : Fin a) (f g : ShearIndex p q → F) (i : Fin a) :
    (coordinateShear p q f g:Matrix (Fin a) (Fin a) F) *ᵥ (Pi.single i 1) =
      Pi.single i 1+shearRow p q f i • Pi.single p 1+shearRow p q g i • Pi.single q 1 := by
  change (1+(vecMulVec (Pi.single p 1) (shearRow p q f)+
    vecMulVec (Pi.single q 1) (shearRow p q g))) *ᵥ (Pi.single i 1)=_
  simp only [add_mulVec,one_mulVec,vecMulVec_mulVec,dotProduct_single_one,op_smul_eq_smul]
  abel

private theorem coordinateShear_cross_left (p q : Fin a) (f g : ShearIndex p q → F)
    (i : ShearIndex p q) :
    siegelCongruence (coordinateShear p q f g)
      (Multiplicative.ofAdd (siegelShearCross (Pi.single p 1) (Pi.single i.val 1))) =
      Multiplicative.ofAdd (siegelShearCross (Pi.single p 1) (Pi.single i.val 1)+
        g i • siegelShearCross (Pi.single p 1) (Pi.single q 1)) := by
  rw [siegelCongruence_cross,coordinateShear_basis,coordinateShear_basis]
  have hp (u : ShearIndex p q → F) : shearRow p q u p=0 := by simp [shearRow]
  have hi (u : ShearIndex p q → F) : shearRow p q u i.val=u i := dif_pos i.property
  rw [hp,hp,hi,hi]
  simp only [zero_smul,add_zero,siegelShearCross_add_right,siegelShearCross_smul_right,
    siegelShearCross_self,smul_zero]

private theorem coordinateShear_cross_right (p q : Fin a) (f g : ShearIndex p q → F)
    (i : ShearIndex p q) :
    siegelCongruence (coordinateShear p q f g)
      (Multiplicative.ofAdd (siegelShearCross (Pi.single q 1) (Pi.single i.val 1))) =
      Multiplicative.ofAdd (siegelShearCross (Pi.single q 1) (Pi.single i.val 1)+
        f i • siegelShearCross (Pi.single p 1) (Pi.single q 1)) := by
  rw [siegelCongruence_cross,coordinateShear_basis,coordinateShear_basis]
  have hq (u : ShearIndex p q → F) : shearRow p q u q=0 := by simp [shearRow]
  have hi (u : ShearIndex p q → F) : shearRow p q u i.val=u i := dif_pos i.property
  rw [hq,hq,hi,hi]
  simp only [zero_smul,add_zero,siegelShearCross_add_right,siegelShearCross_smul_right,
    siegelShearCross_self,smul_zero]
  rw [siegelShearCross_comm (Pi.single q 1) (Pi.single p 1)]

private theorem exists_detecting_abelian_weight {C V : Type*} [CommGroup C] [Finite C]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ C V) {c : C} (hc : τ c ≠ 1) :
    ∃ (χ : C →* ℂˣ) (v : V), v ≠ 0 ∧ χ c ≠ 1 ∧
      ∀ b : C, τ b v=(χ b:ℂ) • v := by
  classical
  obtain ⟨n,S,hS,hI⟩ := CFSG.FeitThompson.exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α:=C)).ne') τ
  have hdim (i : Fin n) : finrank ℂ (S i).toSubmodule=1 := by
    let : (S i).toRepresentation.IsIrreducible := hI i
    exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (S i).toRepresentation
  choose χ hχ using fun i => CFSG.FeitThompson.Representation.exists_monoidHom_units_of_finrank_eq_one
    (S i).toRepresentation (hdim i)
  have hi : ∃ i, χ i c ≠ 1 := by
    by_contra! h
    apply hc
    let T := DirectSum.coeLinearMap fun i => (S i).toSubmodule
    have he : (τ c).comp T=T := by
      apply DirectSum.linearMap_ext ℂ
      intro i
      ext x
      change (τ c) ((DirectSum.coeLinearMap fun j => (S j).toSubmodule)
        (DirectSum.lof ℂ (Fin n) (fun j => (S j).toSubmodule) i x)) =
        (DirectSum.coeLinearMap fun j => (S j).toSubmodule)
          (DirectSum.lof ℂ (Fin n) (fun j => (S j).toSubmodule) i x)
      rw [DirectSum.lof_eq_of,DirectSum.coeLinearMap_of]
      have hx := congrArg Subtype.val (hχ i c x)
      change τ c x.val = (χ i c : ℂ) • x.val at hx
      simpa only [h i,Units.val_one,one_smul] using hx
    ext x
    obtain ⟨w,rfl⟩ := hS.surjective x
    exact congrArg (fun L => L w) he
  obtain ⟨i,hi⟩ := hi
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdim]; decide :
    0<finrank ℂ (S i).toSubmodule)
  exact ⟨χ i,v.val,fun h => hv (Subtype.ext h),hi,fun b => congrArg Subtype.val (hχ i b v)⟩

/-- In any faithful genuine representation of the binary symplectic
group, a detected off-diagonal Siegel parameter gives
(2^{2(a-2)}) distinct character eigenspaces under actual Levi shears. -/
theorem binary_psp_degree_lower_of_faithful_siegel_action
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype F] (hF : Nat.card F=2) (ha : 2 ≤ a)
    (σ : Representation ℂ (StatedSp a F) V) (hσ : Function.Injective σ) :
    2^(2*(a-2)) ≤ finrank ℂ V := by
  classical
  let p : Fin a := ⟨0,by omega⟩
  let q : Fin a := ⟨1,by omega⟩
  have hpq : p ≠ q := by
    intro h
    have he := congrArg Fin.val h
    norm_num [p,q] at he
  let C := Multiplicative (siegelSymmetricSubmodule a F)
  let Z : C := Multiplicative.ofAdd (siegelShearCross (Pi.single p 1) (Pi.single q 1))
  let τ := σ.comp (siegelModelParameter a F)
  have hZ : τ Z ≠ 1 := by
    intro h
    change σ (siegelModelParameter a F Z)=1 at h
    rw [←map_one σ] at h
    have he := hσ h
    have ht := congrArg (fun s : StatedSp a F =>
      ((s : GL (Fin a ⊕ Fin a) F) : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) F)
        (Sum.inl p) (Sum.inr q)) he
    change (Matrix.fromBlocks 1
      (vecMulVec (Pi.single p 1) (Pi.single q 1)+
        vecMulVec (Pi.single q 1) (Pi.single p 1)) 0 1) (Sum.inl p) (Sum.inr q) =
          (1 : Matrix (Fin a ⊕ Fin a) (Fin a ⊕ Fin a) F) (Sum.inl p) (Sum.inr q) at ht
    simpa [vecMulVec_apply,Matrix.one_apply,hpq,hpq.symm] using ht
  obtain ⟨χ,y,hy,hχ,hτ⟩ := exists_detecting_abelian_weight τ hZ
  let J := ShearIndex p q
  let I := (J → F) × (J → F)
  let A (i : I) := coordinateShear p q i.1 i.2
  let θ (i : I) : C →* ℂˣ := χ.comp (siegelCongruence (A i))
  let Y (i : I) := σ (leviSp (A i))⁻¹ y
  have hY (i : I) : Y i ≠ 0 := by
    intro h
    apply hy
    have he := congrArg (σ (leviSp (A i))) h
    change (σ (leviSp (A i))*σ (leviSp (A i))⁻¹) y=σ (leviSp (A i)) 0 at he
    rwa [←map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_zero] at he
  have hEig (i : I) (b : C) : τ b (Y i)=(θ i b:ℂ) • Y i := by
    let g := leviSp (A i)
    have hconj := siegelCongruence_eq_conj (A i) b
    change siegelModelParameter a F (siegelCongruence (A i) b) =
      g*siegelModelParameter a F b*g⁻¹ at hconj
    have hp : siegelModelParameter a F b*g⁻¹ =
        g⁻¹*siegelModelParameter a F (siegelCongruence (A i) b) := by
      rw [hconj,←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul]
    calc
      τ b (Y i) = σ (siegelModelParameter a F b*g⁻¹) y := by rw [map_mul]; rfl
      _ = σ g⁻¹ (τ (siegelCongruence (A i) b) y) := by rw [hp,map_mul]; rfl
      _ = (θ i b:ℂ) • Y i := by rw [hτ,map_smul]; rfl
  have h01 (t : F) : t=0 ∨ t=1 := by
    by_cases ht : t=0
    · exact Or.inl ht
    · exact Or.inr ((Nat.card_eq_two_iff' (0:F)).mp hF |>.unique ht one_ne_zero)
  have hbit : Function.Injective (fun t : F =>
      χ (Multiplicative.ofAdd (t • Z.toAdd))) := by
    intro s t h
    rcases h01 s with rfl|rfl <;> rcases h01 t with rfl|rfl
    · rfl
    · exact (hχ (by simpa using h.symm)).elim
    · exact (hχ (by simpa using h)).elim
    · rfl
  have hθ : Function.Injective θ := by
    intro i j h
    apply Prod.ext
    · funext k
      have he := congrFun (congrArg DFunLike.coe h)
        (Multiplicative.ofAdd (siegelShearCross (Pi.single q 1) (Pi.single k.val 1)))
      change χ (siegelCongruence (A i) _) = χ (siegelCongruence (A j) _) at he
      dsimp only [A] at he
      rw [coordinateShear_cross_right,coordinateShear_cross_right,
        ofAdd_add,ofAdd_add,map_mul,map_mul] at he
      exact hbit (mul_left_cancel he)
    · funext k
      have he := congrFun (congrArg DFunLike.coe h)
        (Multiplicative.ofAdd (siegelShearCross (Pi.single p 1) (Pi.single k.val 1)))
      change χ (siegelCongruence (A i) _) = χ (siegelCongruence (A j) _) at he
      dsimp only [A] at he
      rw [coordinateShear_cross_left,coordinateShear_cross_left,
        ofAdd_add,ofAdd_add,map_mul,map_mul] at he
      exact hbit (mul_left_cancel he)
  have hLI := CFSG.LinearAlgebra.CoprimeActions.DistinctCharacterEigenvectorIndependent.linearIndependent
    τ θ Y hY hEig hθ
  have hJ : Fintype.card J=a-2 := by
    let e : J ≃ {i : Fin a // ¬(i=p ∨ i=q)} := Equiv.subtypeEquivRight fun i => not_or.symm
    rw [Fintype.card_congr e,Fintype.card_subtype_compl,
      Fintype.card_subtype_eq_or_eq_of_ne hpq,Fintype.card_fin]
  have hc : Fintype.card F=2 := Fintype.card_eq_nat_card.trans hF
  have hDim := hLI.fintype_card_le_finrank
  simpa only [I,Fintype.card_prod,Fintype.card_fun,hJ,hc,←pow_add,two_mul] using hDim

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
