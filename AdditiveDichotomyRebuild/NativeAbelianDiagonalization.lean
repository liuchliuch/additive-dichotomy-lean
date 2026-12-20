import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import AdditiveDichotomyRebuild.NativeDesignPrimitivity

/-! Actual simultaneous unitary diagonalization of an abelian represented
subgroup. The orthonormal basis is assembled from the joint eigenspaces of
the commuting Hermitian real and imaginary parts; no spectral decomposition
or diagonalizing matrix is supplied as a hypothesis. -/
namespace AdditiveDichotomyRebuild.NativeAbelianDiagonalization
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local instance euclideanInner (ι : Type*) [Fintype ι] :
    InnerProductSpace ℂ (EuclideanSpace ℂ ι) := PiLp.innerProductSpace (fun _ : ι => ℂ)

variable {K ι : Type*} [Group K] [Fintype ι] [DecidableEq ι]

def hermitianPart (ρ : K →* Matrix.unitaryGroup ι ℂ) (a : K) (s : Bool) : Matrix ι ι ℂ :=
  if s then Complex.I • ((ρ a).val - (ρ a⁻¹).val) else (ρ a).val + (ρ a⁻¹).val

theorem representation_inverse_adjoint (ρ : K →* Matrix.unitaryGroup ι ℂ) (a : K) :
    (ρ a⁻¹).val = (ρ a).val.conjTranspose := by
  rw [map_inv]
  rfl

theorem hermitianPart_isHermitian (ρ : K →* Matrix.unitaryGroup ι ℂ) (a : K) (s : Bool) :
    (hermitianPart ρ a s).IsHermitian := by
  rw [Matrix.IsHermitian]
  cases s
  · change ((ρ a).val + (ρ a⁻¹).val).conjTranspose = (ρ a).val + (ρ a⁻¹).val
    rw [representation_inverse_adjoint,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose]
    exact add_comm _ _
  · change (Complex.I • ((ρ a).val - (ρ a⁻¹).val)).conjTranspose = Complex.I • ((ρ a).val - (ρ a⁻¹).val)
    rw [representation_inverse_adjoint,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
    simp only [Complex.star_def,Complex.conj_I,smul_sub]
    module

theorem represented_commute (ρ : K →* Matrix.unitaryGroup ι ℂ)
    (hK : ∀ a b : K, a*b=b*a) (a b : K) : Commute (ρ a).val (ρ b).val := by
  change (ρ a).val * (ρ b).val = (ρ b).val * (ρ a).val
  have h : ρ a * ρ b = ρ b * ρ a := by rw [←map_mul,←map_mul,hK a b]
  exact congrArg Subtype.val h

theorem hermitianPart_commute (ρ : K →* Matrix.unitaryGroup ι ℂ)
    (hK : ∀ a b : K, a*b=b*a) (a b : K) (s t : Bool) :
    Commute (hermitianPart ρ a s) (hermitianPart ρ b t) := by
  have h₁ := represented_commute ρ hK a b
  have h₂ := represented_commute ρ hK a b⁻¹
  have h₃ := represented_commute ρ hK a⁻¹ b
  have h₄ := represented_commute ρ hK a⁻¹ b⁻¹
  cases s <;> cases t <;> simp only [hermitianPart,Bool.false_eq_true,ite_false,ite_true]
  · exact (h₁.add_right h₂).add_left (h₃.add_right h₄)
  · exact ((h₁.sub_right h₂).add_left (h₃.sub_right h₄)).smul_right _
  · exact ((h₁.add_right h₂).sub_left (h₃.add_right h₄)).smul_left _
  · exact (((h₁.sub_right h₂).sub_left (h₃.sub_right h₄)).smul_left _).smul_right _

theorem reconstruct_unitary (ρ : K →* Matrix.unitaryGroup ι ℂ) (a : K) :
    (ρ a).val = (1/2 : ℂ) • (hermitianPart ρ a false - Complex.I • hermitianPart ρ a true) := by
  ext i j
  simp [hermitianPart,Matrix.smul_apply,smul_eq_mul,smul_sub,smul_smul]
  ring

/-- A genuine common orthonormal eigenbasis, with eigenvalues for every
represented group element. The group need not be finite. -/
theorem abelian_orthonormal_eigenbasis (ρ : K →* Matrix.unitaryGroup ι ℂ)
    (hK : ∀ a b : K, a*b=b*a) :
    ∃ (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (eig : K → ι → ℂ),
      ∀ a i, (ρ a).val.mulVec (b i) = eig a i • (b i : ι → ℂ) := by
  classical
  let T : K × Bool → Module.End ℂ (EuclideanSpace ℂ ι) :=
    fun p => (hermitianPart ρ p.1 p.2).toEuclideanLin
  have hT (p) : (T p).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hermitianPart_isHermitian ρ p.1 p.2)
  have hC : Pairwise (fun p q => Commute (T p) (T q)) := by
    intro p q hpq
    have h := hermitianPart_commute ρ hK p.1 q.1 p.2 q.2
    exact h.map (Matrix.toLpLinAlgEquiv (2 : ENNReal)).toMonoidHom
  let J : ((K × Bool) → ℂ) → Submodule ℂ (EuclideanSpace ℂ ι) :=
    fun χ => ⨅ p, Module.End.eigenspace (T p) (χ p)
  have hJ : DirectSum.IsInternal J :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC
  have hO : OrthogonalFamily ℂ (fun χ => J χ) (fun χ => (J χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let I := {χ : (K × Bool) → ℂ // J χ ≠ ⊥}
  letI : Fintype I := hJ.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  let J' : I → Submodule ℂ (EuclideanSpace ℂ ι) := fun χ => J χ.val
  have hJ' : DirectSum.IsInternal J' := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hJ.submodule_iSupIndep.comp Subtype.val_injective)
    change (⨆ χ : {χ // J χ ≠ ⊥}, J χ.val) = ⊤
    rw [iSup_ne_bot_subtype]
    exact hJ.submodule_iSup_eq_top
  have hO' : OrthogonalFamily ℂ (fun χ => J' χ) (fun χ => (J' χ).subtypeₗᵢ) :=
    hO.comp Subtype.val_injective
  let b₀ := hJ'.subordinateOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)) hO'
  let χ := fun i : Fin (Fintype.card ι) =>
    (hJ'.subordinateOrthonormalBasisIndex (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)) i hO').val
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := b₀.reindex (Fintype.equivFin ι).symm
  let eig : K → ι → ℂ := fun a i =>
    (1/2 : ℂ) * (χ (Fintype.equivFin ι i) (a,false) - Complex.I * χ (Fintype.equivFin ι i) (a,true))
  have hb (i : ι) (p : K × Bool) :
      T p (b i) = χ (Fintype.equivFin ι i) p • b i := by
    apply Module.End.mem_eigenspace_iff.mp
    have h := hJ'.subordinateOrthonormalBasis_subordinate
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)) (Fintype.equivFin ι i) hO'
    simpa only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm, b₀] using
      (Submodule.mem_iInf (fun q => Module.End.eigenspace (T q) (χ (Fintype.equivFin ι i) q))).mp h p
  refine ⟨b,eig,?_⟩
  intro a i
  have he : (ρ a).val.toEuclideanLin (b i) = eig a i • b i := by
    rw [reconstruct_unitary ρ a]
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply]
    change (1/2 : ℂ) • (T (a,false) (b i) - Complex.I • T (a,true) (b i)) = _
    rw [hb,hb]
    simp only [eig,mul_smul,sub_smul]
  exact congrArg (fun v : EuclideanSpace ℂ ι => (v : ι → ℂ)) he


/-- The diagonalizer is the inverse of the matrix whose columns are the
constructed common orthonormal eigenbasis. -/
theorem abelian_simultaneous_diagonalization (ρ : K →* Matrix.unitaryGroup ι ℂ)
    (hK : ∀ a b : K, a*b=b*a) :
    ∃ (W : Matrix.unitaryGroup ι ℂ) (d : K → ι → ℂ),
      ∀ a, W.val * (ρ a).val * (W⁻¹).val = Matrix.diagonal (d a) := by
  classical
  obtain ⟨b,eig,hb⟩ := abelian_orthonormal_eigenbasis ρ hK
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU (i j : ι) : U.val i j = b j i := rfl
  have hmul (a : K) : (ρ a).val * U.val = U.val * Matrix.diagonal (eig a) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hb a j) i
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,hU,
      Pi.smul_apply,smul_eq_mul,mul_comm] using h
  have hcancel : (U⁻¹).val * U.val = 1 := congrArg Subtype.val (inv_mul_cancel U)
  have hd (a : K) : (U⁻¹).val * (ρ a).val * U.val = Matrix.diagonal (eig a) := by
    calc
      _ = (U⁻¹).val * ((ρ a).val * U.val) := by rw [mul_assoc]
      _ = (U⁻¹).val * (U.val * Matrix.diagonal (eig a)) := by rw [hmul]
      _ = ((U⁻¹).val * U.val) * Matrix.diagonal (eig a) := by rw [mul_assoc]
      _ = Matrix.diagonal (eig a) := by rw [hcancel,one_mul]
  refine ⟨U⁻¹,eig,?_⟩
  intro a
  simpa only [inv_inv] using hd a

/-- Every actual abelian subgroup has an actual simultaneous unitary
coordinate basis. No diagonalizability, blocks, or character decomposition
are premises; the ambient group and the subgroup may even be infinite. -/
theorem abelian_subgroup_simultaneous_diagonalization
    {G : Type*} [Group G] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : Subgroup G) (hA : ∀ a b : A, a*b=b*a) :
    ∃ W : Matrix.unitaryGroup ι ℂ,
      ∀ a : A, ∀ i j : ι, i ≠ j →
        (W.val * (ρ a.val).val * (W⁻¹).val) i j = 0 := by
  let σ : A →* Matrix.unitaryGroup ι ℂ := ρ.comp A.subtype
  obtain ⟨W,d,hd⟩ := abelian_simultaneous_diagonalization σ hA
  refine ⟨W,?_⟩
  intro a i j hij
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) (hd a)
  simpa only [σ,MonoidHom.comp_apply,Subgroup.coe_subtype,Matrix.diagonal_apply_ne _ hij] using h

end
end AdditiveDichotomyRebuild.NativeAbelianDiagonalization
