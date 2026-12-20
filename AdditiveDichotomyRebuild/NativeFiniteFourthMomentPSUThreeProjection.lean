import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeActualRoots
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddRootInvariants
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormSpectrum
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentTwoTransitiveOrbit
import AdditiveDichotomyRebuild.NativeAbelianDiagonalization
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Average the genuine, equivariantly lifted long roots at each
unitary point and apply the exact doubly transitive orbit dimension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open NativeResidualAlmostSimple NativeClassTwoOperatorSystemRepresentatives
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits FiniteMomentCommutant
open Module Representation
open scoped Matrix ComplexOrder

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {G K ι : Type} [Group G] [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {p f : ℕ} [CharP K p]
variable (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (h : UnitaryFieldData p f K)
variable (e : A.simpleSubgroup ≃* CFSG.ClassicalGroups.UnitaryFlag.hypPSU h 1 1)
variable (hc : Nat.Coprime p (Nat.card (socleLiftProjection A).ker))
variable [Fintype (Multiplicative h.traceZero)]
variable (ρ : G →* Matrix.unitaryGroup ι ℂ)

abbrev psuThreeRepresentedRoot (x : UnitaryThreePoint h) : Multiplicative h.traceZero →* G :=
  (socleLift A).subtype.comp (unitaryThreeRootLift A h e hc x)

def psuThreeRootAverage (x : UnitaryThreePoint h) : Mat ι :=
  (Fintype.card (Multiplicative h.traceZero) : ℂ)⁻¹ • ∑ c, (ρ (psuThreeRepresentedRoot A h e hc x c)).val

private theorem R_conj (g : G) (x : UnitaryThreePoint h) :
    conjugationRepresentation (matrixUnitHom ρ) g (psuThreeRootAverage A h e hc ρ x) =
      psuThreeRootAverage A h e hc ρ (unitaryThreePermutation A h e g x) := by
  obtain ⟨θ,hθ⟩ := exists_unitaryThreeRootLift_conj A h e hc g x
  let u := matrixUnitHom ρ
  have hterm (c : Multiplicative h.traceZero) :
      conjugationRepresentation u g (ρ (psuThreeRepresentedRoot A h e hc x c)).val =
      (ρ (psuThreeRepresentedRoot A h e hc (unitaryThreePermutation A h e g x) (θ c))).val := by
    change (u g : Mat ι) * (u (psuThreeRepresentedRoot A h e hc x c) : Mat ι) * (↑(u g)⁻¹ : Mat ι) = _
    rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul]
    change (u (g * (unitaryThreeRootLift A h e hc x c).val * g⁻¹) : Mat ι) = _
    rw [hθ c]
    rfl
  change conjugationRepresentation u g (psuThreeRootAverage A h e hc ρ x) = _
  simp only [psuThreeRootAverage,map_smul,map_sum,hterm]
  congr 1
  exact Equiv.sum_comp θ.toEquiv (fun c =>
    (ρ (psuThreeRepresentedRoot A h e hc (unitaryThreePermutation A h e g x) c)).val)

theorem psuThreeRootAverage_formAdjoint (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val * (B : Mat ι) * (ρ g).val.transpose = (B : Mat ι))
    (x : UnitaryThreePoint h) :
    formAdjoint B (traceFree (psuThreeRootAverage A h e hc ρ x)).val = (traceFree (psuThreeRootAverage A h e hc ρ x)).val := by
  let u := matrixUnitHom ρ
  have ht (c : Multiplicative h.traceZero) :
      formAdjoint B (ρ (psuThreeRepresentedRoot A h e hc x c)).val = (ρ (psuThreeRepresentedRoot A h e hc x c⁻¹)).val := by
    change formAdjoint B (u (psuThreeRepresentedRoot A h e hc x c) : Mat ι) = (u (psuThreeRepresentedRoot A h e hc x c⁻¹) : Mat ι)
    rw [formAdjoint_representation u B hB,map_inv (psuThreeRepresentedRoot A h e hc x)]
  have hR : formAdjoint B (psuThreeRootAverage A h e hc ρ x) = psuThreeRootAverage A h e hc ρ x := by
    simp only [psuThreeRootAverage,map_smul,map_sum,ht]
    congr 1
    exact Equiv.sum_comp (Equiv.inv (Multiplicative h.traceZero))
      (fun c => (ρ (psuThreeRepresentedRoot A h e hc x c)).val)
  change formAdjoint B (psuThreeRootAverage A h e hc ρ x - _ • 1) = _
  rw [map_sub,map_smul,formAdjoint_one,hR]
  rfl

private theorem R_hermitian (x : UnitaryThreePoint h) :
    (psuThreeRootAverage A h e hc ρ x)ᴴ = psuThreeRootAverage A h e hc ρ x := by
  have ht (c : Multiplicative h.traceZero) :
      (ρ (psuThreeRepresentedRoot A h e hc x c)).valᴴ = (ρ (psuThreeRepresentedRoot A h e hc x c⁻¹)).val := by
    rw [map_inv (psuThreeRepresentedRoot A h e hc x),map_inv ρ]
    rfl
  simp only [psuThreeRootAverage,Matrix.conjTranspose_inv_natCast_smul,Matrix.conjTranspose_sum,ht]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Multiplicative h.traceZero))
      (fun c => (ρ (psuThreeRepresentedRoot A h e hc x c)).val)

private theorem traceFree_R_hermitian (x : UnitaryThreePoint h) :
    ((traceFree (psuThreeRootAverage A h e hc ρ x)).val)ᴴ = (traceFree (psuThreeRootAverage A h e hc ρ x)).val := by
  let M := psuThreeRootAverage A h e hc ρ x
  have hM : Mᴴ = M := R_hermitian A h e hc ρ x
  have htr : star (Matrix.trace M) = Matrix.trace M := by
    simpa only [Matrix.trace_conjTranspose] using congrArg Matrix.trace hM
  change (M - (Matrix.trace M / (Fintype.card ι : ℂ)) • 1)ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,hM,
    star_div₀,star_natCast,htr]
  rfl

omit [Nonempty ι] in
/-- Nonzero invariant vectors at the base root make its literal
averaging matrix nonscalar in every faithful ambient representation. -/
theorem psuThreeRootAverage_not_scalar
    (hf : Function.Injective ρ)
    (hbot : Representation.invariants ((MultiplicityBellForms.representation ρ).comp
      (psuThreeRepresentedRoot A h e hc (infL h))) ≠ ⊥) :
    ∀ z : ℂ, psuThreeRootAverage A h e hc ρ (infL h) ≠ z • 1 := by
  let C := Multiplicative h.traceZero
  let β := psuThreeRepresentedRoot A h e hc (infL h)
  let σ := MultiplicityBellForms.representation ρ
  let η : Representation ℂ C (ι → ℂ) := σ.comp β
  have hη : Function.Injective η := by
    intro x y hxy
    apply unitaryThreeRootLift_injective A h e hc (infL h)
    apply Subtype.ext
    apply hf
    apply Subtype.ext
    exact Matrix.toLin'.injective hxy
  have htop : η.invariants ≠ ⊤ := by
    have hCard : Nat.card C = p^f := h.card_traceZero
    have hC2 : 1 < Nat.card C := by
      rw [hCard]
      exact one_lt_pow₀ h.prime.one_lt (by have := h.one_le; omega)
    let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hC2
    obtain ⟨c,hc0⟩ := exists_ne (1 : C)
    intro htop
    apply hc0 (hη ?_)
    rw [map_one]
    apply LinearMap.ext
    intro v
    have hv : v ∈ η.invariants := htop.symm ▸ Submodule.mem_top
    exact hv c
  let : Invertible (Fintype.card C : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hR : Matrix.toLin' (psuThreeRootAverage A h e hc ρ (infL h)) = η.averageMap := by
    simp only [psuThreeRootAverage,map_smul,map_sum,Representation.averageMap,GroupAlgebra.average,
      Representation.asAlgebraHom_of,invOf_eq_inv]
    rfl
  intro z hz
  have hAvg : η.averageMap = z • (1 : Module.End ℂ (ι → ℂ)) := by
    rw [← hR,hz,map_smul,Matrix.toLin'_one,Module.End.one_eq_id]
  obtain ⟨x,hx,hx0⟩ := (η.invariants.ne_bot_iff).mp hbot
  have hfix := η.averageMap_id x hx
  rw [hAvg] at hfix
  have hz1 : z = 1 := smul_left_injective ℂ hx0 (by simpa using hfix)
  have he : η.averageMap = 1 := by rw [hAvg,hz1,one_smul]
  apply htop
  apply eq_top_iff.mpr
  intro y _
  have hy := η.averageMap_invariant y
  rw [he,Module.End.one_apply] at hy
  exact hy

omit [Nonempty ι] in
private theorem R_not_scalar_odd
    (hp₂ : p ≠ 2) (hf : Function.Injective ρ) (ho : Odd (Fintype.card ι)) :
    ∀ z : ℂ, psuThreeRootAverage A h e hc ρ (infL h) ≠ z • 1 := by
  refine psuThreeRootAverage_not_scalar A h e hc ρ hf ?_
  let C := Multiplicative h.traceZero
  let β := psuThreeRepresentedRoot A h e hc (infL h)
  let σ := MultiplicityBellForms.representation ρ
  have hP (c : C) : c^p = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change p • (c.toAdd : K) = 0
    rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]
  obtain ⟨t,ht⟩ := exists_unitaryThreeRootLift_inverter A h e hc
  exact odd_invariants_ne_bot_of_root_inversion σ β h.prime hp₂ hP t ht
      (by simpa only [Module.finrank_fintype_fun_eq_card] using ho)

/-- If the traceless actual root averages lie in an irreducible
conjugation constituent, that constituent has exact dimension q³. -/
theorem psu_three_projection_finrank_of_not_scalar
    (hnsc : ∀ z : ℂ, psuThreeRootAverage A h e hc ρ (infL h) ≠ z • 1)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    (hWi : W.toRepresentation.IsIrreducible) (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ x, (traceFree (psuThreeRootAverage A h e hc ρ x)).val ∈ W.toSubmodule) :
    finrank ℂ W.toSubmodule = (p^f)^3 := by
  classical
  let X := UnitaryThreePoint h
  let : Finite X := finite_hypIsotropicLines_one h
  let : Fintype X := Fintype.ofFinite X
  let : Nontrivial X := ⟨infL h,zeroL h,zeroL_ne_infL.symm⟩
  let P : G →* Equiv.Perm X := unitaryThreePermutation A h e
  let : MulAction G X := MulAction.compHom _ P
  have h2 : MulAction.IsMultiplyPretransitive G X 2 := unitaryThree_actual_two_transitive A h e
  let σ := W.toRepresentation
  let : σ.IsIrreducible := hWi
  let L (x : X) : W.toSubmodule := ⟨_,hmem x⟩
  let B (i : X) : W.toSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun M => Matrix.trace ((L i).val*M.val)
      map_add' := fun M N => by simp [Matrix.mul_add,Matrix.trace_add]
      map_smul' := fun c M => by simp [Matrix.trace_smul] }
  have hE (g : G) (i : X) : L (P g i) = σ g (L i) := by
    apply Subtype.ext
    change (traceFree (psuThreeRootAverage A h e hc ρ (P g i))).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (psuThreeRootAverage A h e hc ρ i)).val
    rw [traceFree_conjugation,R_conj]
  have hB (g : G) (i : X) (N : W.toSubmodule) : B (P g i) (σ g N) = B i N := by
    let U := matrixUnitHom ρ g
    change Matrix.trace ((L (P g i)).val*(σ g N).val) = _
    rw [hE]
    change Matrix.trace (((U : Mat ι)*(L i).val*(↑U⁻¹:Mat ι))*
      ((U:Mat ι)*N.val*(↑U⁻¹:Mat ι))) = Matrix.trace ((L i).val*N.val)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U⁻¹ : Mat ι) (U : Mat ι) (N.val*(↑U⁻¹ : Mat ι)),
      Units.inv_mul,Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using Matrix.trace_units_conj U ((L i).val*N.val)
  have hsum : ∑ i, L i = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    simp_rw [map_sum,←hE]
    exact Equiv.sum_comp (P g) L)
  let x₀ := infL h
  have hV : (L x₀).val ≠ 0 := by
    intro h0
    exact hnsc _ (sub_eq_zero.mp h0)
  have hNZ : B x₀ (L x₀) ≠ 0 := by
    have hh := traceFree_R_hermitian A h e hc ρ x₀
    change ((L x₀).val)ᴴ = (L x₀).val at hh
    intro hz
    apply hV
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by
      rw [hh]
      exact hz)
  have hdiag (x : X) : B x (L x) = B x₀ (L x₀) := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨g,hg,_⟩ := MulAction.is_two_pretransitive_iff.mp h2
      (show x₀ ≠ zeroL h from zeroL_ne_infL.symm) hy.symm
    have hg' : P g x₀ = x := hg
    rw [← hg',hE,hB]
  have hne : Matrix.trace (fun x y => B x (L y) : Matrix X X ℂ) ≠ 0 := by
    simpa only [Matrix.trace,Matrix.diag,hdiag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hNZ)
  have hz := finrank_of_two_transitive_orbit (G := G) (X := X) h2 σ L B hE hB hsum hne
  rw [← Nat.card_eq_fintype_card,card_unitary_three_points] at hz
  omega

/-- The odd-dimensional inversion proof gives a nonscalar base
average when the defining prime is odd. -/
theorem psu_three_odd_projection_finrank
    (hp₂ : p ≠ 2) (hf : Function.Injective ρ) (ho : Odd (Fintype.card ι))
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    (hWi : W.toRepresentation.IsIrreducible) (hW : 1 < finrank ℂ W.toSubmodule)
    (hmem : ∀ x, (traceFree (psuThreeRootAverage A h e hc ρ x)).val ∈ W.toSubmodule) :
    finrank ℂ W.toSubmodule = (p^f)^3 :=
  psu_three_projection_finrank_of_not_scalar A h e hc ρ (R_not_scalar_odd A h e hc ρ hp₂ hf ho)
    W hWi hW hmem

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
