import AdditiveDichotomyRebuild.NativeTetrahedralOddPhysicalBlocks
import AdditiveDichotomyRebuild.NativeTetrahedralNaturalPlacementMatch
import AdditiveDichotomyRebuild.NativeWeilFusionCentralSupports
import Mathlib.GroupTheory.NoncommPiCoprod

/-! Every supported block is part of an actual partition of the
physical register. The independent cubic centers give its rank. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower NativeTetrahedral NativeCyclicChargeNormalizer
open NativeDihedralSocleExtraction NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeWeilFusionCapacity NativeWeilFusionCentralSupports Representation
open NativeCanonicalWeilOrbits (StandardSU)
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def tailBlockPlacement (k : ℕ) (j : Fin 2) : Fin k ↪ Fin (2*k) where
  toFun i := ⟨j.val*k+i.val,by fin_cases j <;> simp <;> omega⟩
  inj' := by
    intro i i' he
    apply Fin.ext
    have h := congrArg Fin.val he
    change j.val*k+i.val = j.val*k+i'.val at h
    omega

/-- Use the enumeration of the given subset as the first block, and
split its actual complement into two further disjoint blocks. -/
theorem exists_disjoint_tetrahedral_partition {k : ℕ} (S : Finset (Fin (3*k)))
    (hS : S.card = k) :
    ∃ p : Fin 3 → Placement k (3*k),
      p 0 = (finCongr hS.symm).toEmbedding.trans (supportPlacement S) ∧
      Pairwise fun i j => Disjoint (Set.range (p i)) (Set.range (p j)) := by
  classical
  let T := Sᶜ
  have hT : T.card = 2*k := by simp [T,Finset.card_compl,hS] <;> omega
  let e := (finCongr hT.symm).trans T.equivFin.symm
  let h : Fin (2*k) ↪ Fin (3*k) := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let p₀ := (finCongr hS.symm).toEmbedding.trans (supportPlacement S)
  let p' (i : Fin 2) := (tailBlockPlacement k i).trans h
  let p : Fin 3 → Placement k (3*k) := Fin.cases p₀ p'
  have hSet (x : Fin k) : p₀ x ∈ S :=
    (supportPlacement_range S).le ⟨finCongr hS.symm x,rfl⟩
  have hTail (j : Fin 2) (x : Fin k) : p' j x ∉ S := by
    have he : p' j x ∈ T := (e (tailBlockPlacement k j x)).property
    exact Finset.mem_compl.mp he
  have hDisj (j : Fin 2) : Disjoint (Set.range p₀) (Set.range (p' j)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact hTail j y (hy.symm ▸ hSet x)
  refine ⟨p,rfl,?_⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro he
    exact (he rfl).elim
  · intro _
    exact hDisj j
  · intro _
    exact (hDisj i).symm
  · intro hij
    have hne : i ≠ j := fun e => hij (congrArg Fin.succ e)
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hEq := congrArg Fin.val (h.injective hy)
    change j.val*k+y.val = i.val*k+x.val at hEq
    fin_cases i <;> fin_cases j <;> simp_all <;> omega

variable {F : Type} [Field F] [Finite F] [CharP F 2]

def naturalWidthRepresentation {G : GateLibrary} {n : ℕ}
    (ν : WidthResidual (widthGroup G n) →* SUid (unitaryInvolution F 2 1) n) :
    Representation F (WidthResidual (widthGroup G n)) (Fin n → F) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp
    ((SUid (unitaryInvolution F 2 1) n).subtype.comp ν))

theorem naturalWidthRepresentation_injective {G : GateLibrary} {n : ℕ}
    (ν : WidthResidual (widthGroup G n) →* SUid (unitaryInvolution F 2 1) n)
    (hν : Function.Injective ν) : Function.Injective (naturalWidthRepresentation ν) :=
  Matrix.toLinAlgEquiv'.injective.comp (Units.val_injective.comp (Subtype.val_injective.comp hν))

private theorem cubic_generator_ne_one {m : ℕ} (hm : 0 < m)
    (hF : Nat.card F = 4) (h₃ : 3 ∣ m) (w : Fˣ) (hw : w ≠ 1) :
    cubicScalarSU hF h₃ w ≠ 1 := by
  intro h
  let i : Fin m := ⟨0,hm⟩
  have he := congrArg (fun g : StandardSU F m => g.val.val i i) h
  apply hw
  apply Units.ext
  change (Matrix.GeneralLinearGroup.scalar (Fin m) w).val i i = (1 : F) at he
  simpa [Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar,Matrix.diagonal] using he

/-- The literal block at any chosen support has the correct moved
space dimension in the ambient natural module. -/
theorem placed_cubic_support_dimension
    (hF : Nat.card F = 4) (G : GateLibrary) {k : ℕ} (hk : 20 ≤ k)
    (h₃ : 3 ∣ k-1) (w : Fˣ) (hw : w ≠ 1)
    (f : StandardSU F (k-1) →* widthGroup G k) (hf : Function.Injective f)
    (ν : WidthResidual (widthGroup G (3*k)) →* SUid (unitaryInvolution F 2 1) (3*k))
    (hν : Function.Injective ν) [Group.IsPerfect (StandardSU F (k-1))]
    (S : Finset (Fin (3*k))) (hS : S.card = k) :
    let p := (finCongr hS.symm).toEmbedding.trans (supportPlacement S)
    let η := (naturalWidthRepresentation ν).comp (oddBlock_residualPlacement G p f)
    let z := cubicScalarSU hF h₃ w
    Module.finrank F (cubicMoving (η z)) = k-1 ∧
      ∀ g x, η z x = x → η g x = x := by
  classical
  intro p η z
  obtain ⟨P,hP,hPair⟩ := exists_disjoint_tetrahedral_partition S hS
  let ι (i : Fin 3) := oddBlock_residualPlacement G (P i) f
  have comm (i j : Fin 3) (hij : i ≠ j) (x y : StandardSU F (k-1)) :
      Commute (ι i x) (ι j y) :=
    oddBlock_disjoint_residualPlacements_commute G (P i) (P j) (hPair hij) f f x y
  let a := MonoidHom.noncommPiCoprod ι (fun i j h => comm i j h)
  let σ := (naturalWidthRepresentation ν).comp a
  have hCoord (i : Fin 3) :
      σ.comp (coreCoordinate (r := k-1) i) = (naturalWidthRepresentation ν).comp (ι i) := by
    apply MonoidHom.ext
    intro x
    change naturalWidthRepresentation ν (a (Pi.mulSingle i x)) =
      naturalWidthRepresentation ν (ι i x)
    rw [MonoidHom.noncommPiCoprod_mulSingle]
  have hN (i : Fin 3) : Function.Injective (ι i) :=
    (MulEquiv.subgroupCongr (widthResidual_eq_perfectResidual (widthGroup G (3*k))).symm).injective.comp
      (oddBlock_perfectPlacement_injective G (P i) f hf)
  have hVis (i : Fin 3) : σ (coreCoordinate i z) ≠ 1 := by
    change (σ.comp (coreCoordinate i)) z ≠ 1
    rw [hCoord]
    intro h
    have hi : Function.Injective ((naturalWidthRepresentation ν).comp (ι i)) :=
      (naturalWidthRepresentation_injective ν hν).comp (hN i)
    exact cubic_generator_ne_one (by omega) hF h₃ w hw
      (hi (h.trans (map_one _).symm))
  have hdim : Module.finrank F (Fin (3*k) → F) = 3*k := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hChoose : Module.finrank F (Fin (3*k) → F) < (k-1).choose 2 := by
    rw [hdim,Nat.choose_two_right]
    have hM := Nat.mul_le_mul_left (k-1) (show 9 ≤ (k-1)-1 by omega)
    rw [Nat.mul_comm (k-1) 9] at hM
    omega
  have hCap : Module.finrank F (Fin (3*k) → F) < (Fintype.card (Fin 3)+1)*(k-1) := by
    rw [hdim,Fintype.card_fin]
    omega
  have h := cubic_centers_split_actual_supports hF (show 5 ≤ k-1 by omega) h₃ w hw σ
    hChoose hCap hVis (0 : Fin 3)
  dsimp only at h
  rw [hCoord,show ι 0 = oddBlock_residualPlacement G p f from by dsimp [ι]; rw [hP]] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
