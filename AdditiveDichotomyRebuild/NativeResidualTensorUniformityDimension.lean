import AdditiveDichotomyRebuild.NativeTensorAlgebraNormalizerBlocks

/-! A nonzero actual intertwiner between two irreducible factor actions
with arbitrary multiplicities forces equality of the factor dimensions. -/
namespace AdditiveDichotomyRebuild.NativeResidualTensorUniformity
open Representation FiniteMomentCommutant
open scoped Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G I J K L : Type*} [Group G]
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

def rectangularBlock (U : Matrix (K × L) (I × J) ℂ) (l : L) (j : J) : Matrix K I ℂ :=
  fun k i => U (k,l) (i,j)

theorem rectangularBlock_mul_right (U : Matrix (K × L) (I × J) ℂ)
    (A : Matrix I I ℂ) (l : L) (j : J) :
    rectangularBlock (U * (A ⊗ₖ (1 : Matrix J J ℂ))) l j = rectangularBlock U l j * A := by
  ext k i
  simp [rectangularBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

theorem rectangularBlock_mul_left (B : Matrix K K ℂ)
    (U : Matrix (K × L) (I × J) ℂ) (l : L) (j : J) :
    rectangularBlock ((B ⊗ₖ (1 : Matrix L L ℂ)) * U) l j = B * rectangularBlock U l j := by
  ext k i
  simp [rectangularBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

/-- Multiplicity dimensions may differ: one nonzero rectangular block
is an intertwiner of the two actual irreducible representations. -/
theorem tensor_intertwiner_factor_card_eq
    (τ : G →* (Matrix I I ℂ)ˣ) (σ : G →* (Matrix K K ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] [IsIrreducible (matrixRepresentation σ)]
    (U : Matrix (K × L) (I × J) ℂ) (hU : U ≠ 0)
    (hinter : ∀ g, U * (matrixValue τ g ⊗ₖ (1 : Matrix J J ℂ)) =
      (matrixValue σ g ⊗ₖ (1 : Matrix L L ℂ)) * U) :
    Fintype.card I = Fintype.card K := by
  classical
  have hex : ∃ l j, rectangularBlock U l j ≠ 0 := by
    by_contra! h
    apply hU
    ext ⟨k,l⟩ ⟨i,j⟩
    exact congrFun (congrFun (h l j) k) i
  obtain ⟨l,j,hB⟩ := hex
  let B := rectangularBlock U l j
  have hb (g : G) : B * matrixValue τ g = matrixValue σ g * B := by
    have h := congrArg (fun A => rectangularBlock A l j) (hinter g)
    simpa only [rectangularBlock_mul_right, rectangularBlock_mul_left] using h
  let f : IntertwiningMap (matrixRepresentation τ) (matrixRepresentation σ) :=
    { toLinearMap := Matrix.toLin' B
      isIntertwining' g := by
        change (Matrix.toLin' B).comp (Matrix.toLin' (matrixValue τ g)) =
          (Matrix.toLin' (matrixValue σ g)).comp (Matrix.toLin' B)
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hb] }
  have hf : Function.Bijective f :=
    (IsIrreducible.bijective_or_eq_zero f).resolve_right (fun hz => by
      apply hB
      apply Matrix.toLin'.injective
      simpa [f] using congrArg IntertwiningMap.toLinearMap hz)
  have he := (LinearEquiv.ofBijective f.toLinearMap hf).finrank_eq
  simpa using he

theorem tensor_intertwiner_factor_dim_eq {d e d' e' : ℕ}
    (τ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (σ : G →* (Matrix (Fin d') (Fin d') ℂ)ˣ)
    [IsIrreducible (matrixRepresentation τ)] [IsIrreducible (matrixRepresentation σ)]
    (U : Matrix (Fin d' × Fin e') (Fin d × Fin e) ℂ) (hU : U ≠ 0)
    (hinter : ∀ g, U * (matrixValue τ g ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) =
      (matrixValue σ g ⊗ₖ (1 : Matrix (Fin e') (Fin e') ℂ)) * U) : d = d' := by
  simpa using tensor_intertwiner_factor_card_eq τ σ U hU hinter

end
end AdditiveDichotomyRebuild.NativeResidualTensorUniformity
