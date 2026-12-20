import AdditiveDichotomyRebuild.Reconstruction.IntertwinerScalar
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Scalar commutants over an algebraically closed field

On a nonzero finite-dimensional space, every endomorphism has an eigenvector
over an algebraically closed field. For a simple action, this identifies the
commutant with the scalar field and gives it dimension one.
-/
namespace AdditiveDichotomyRebuild.IntertwinerTransport

variable {K G U : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]

/-- Every commuting endomorphism is scalar; eigenvector existence is derived. -/
theorem exists_scalar_of_algClosed
    (a : G → Module.End K U) (ha : invariantSimple a)
    (f : homSpace a a) : ∃ c : K, f.val = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.val
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  exact ⟨c, scalar_of_eigenvector a ha f c x hx.2 hx.apply_eq_smul⟩

/-- Scalars act as genuine commuting endomorphisms. -/
def scalarEmbedding (a : G → Module.End K U) : K →ₗ[K] homSpace a a where
  toFun c := ⟨c • LinearMap.id, by
    intro g x
    simp⟩
  map_add' c d := by
    apply Subtype.ext
    simp [add_smul]
  map_smul' c d := by
    apply Subtype.ext
    simp [mul_smul]

theorem scalarEmbedding_injective (a : G → Module.End K U) :
    Function.Injective (scalarEmbedding a) := by
  intro c d h
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  have he : c • x = d • x := by
    have hm := congrArg (fun f : homSpace a a => f.val x) h
    simpa [scalarEmbedding] using hm
  have hz : (c - d) • x = 0 := by rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hx)

theorem scalarEmbedding_surjective
    (a : G → Module.End K U) (ha : invariantSimple a) :
    Function.Surjective (scalarEmbedding a) := by
  intro f
  obtain ⟨c, hc⟩ := exists_scalar_of_algClosed a ha f
  refine ⟨c, ?_⟩
  apply Subtype.ext
  exact hc.symm

/-- Actual scalar parametrization of the commutant. -/
noncomputable def scalarEquiv
    (a : G → Module.End K U) (ha : invariantSimple a) :
    K ≃ₗ[K] homSpace a a :=
  LinearEquiv.ofBijective (scalarEmbedding a)
    ⟨scalarEmbedding_injective a, scalarEmbedding_surjective a ha⟩

theorem commutant_finrank_one
    (a : G → Module.End K U) (ha : invariantSimple a) :
    Module.finrank K (homSpace a a) = 1 := by
  rw [← (scalarEquiv a ha).finrank_eq]
  exact Module.finrank_self K

end AdditiveDichotomyRebuild.IntertwinerTransport
