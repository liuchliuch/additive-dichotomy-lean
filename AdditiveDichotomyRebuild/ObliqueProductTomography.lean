import AdditiveDichotomyRebuild.ProductProjectorTomography
import AdditiveDichotomyRebuild.ObliqueUnaryProjectors

/-!
# Oblique physical product tests force a common monomial frame

The finite test family consists entirely of actual unary rank-one projectors:
the two computational poles and the two displayed rotations about the axis.
Its full complex span is proved from the strict obliqueness inequalities.
All compressions retain an arbitrary original physical port. No tensor
factorization, diagonalization witness, or spanning hypothesis is supplied.
-/
namespace AdditiveDichotomyRebuild.ObliqueProductTomography

open GateSemantics PortLocalAxisGeometry GlobalCommonDiagonal
open OneSitePauliAlgebra (Coordinates normSq axis isUnaryAxis_iff)
open ProductProjectorTomography ObliqueUnaryProjectors UnaryAxisTensorAlgebra
open UnaryAxisDiagonalNormalizer
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Tomography by four actual rank-one unary projectors recovers membership
in the common axis tensor algebra at every width. -/
theorem oblique_axisTensorAlgebra_of_product_compressions
    (u : Coordinates) (hu : normSq u = 1) (hz : 0 < |u.z|) (hzt : |u.z| < 1)
    {n : ℕ} (A : QubitMatrix n)
    (hA : ∀ i : Fin n, ∀ q : OtherPort i → Fin 4,
      portCompression A i (fun j => pureProjectorFamily u (q j)) ∈ unaryAxisSpan (axis u)) :
    A ∈ axisTensorAlgebra (axis u) n := by
  exact axisTensorAlgebra_of_product_tests (pureProjectorFamily u)
    (pureProjectorFamily_span_top u hu hz hzt) (axis u)
    ((isUnaryAxis_iff _).mpr ⟨u, hu, rfl⟩) A hA

/-- One frame works simultaneously for an arbitrary family of actual
unitary matrices whose local-axis conjugates pass the physical product tests. -/
theorem oblique_family_monomial_of_product_compressions
    (u : Coordinates) (hu : normSq u = 1) (hz : 0 < |u.z|) (hzt : |u.z| < 1)
    {J : Type*} {arity : J → ℕ} (U : (g : J) → QubitMatrix (arity g))
    (hU : ∀ g, IsUnitary (U g))
    (hA : ∀ g (i j : Fin (arity g)), ∀ q : OtherPort j → Fin 4,
      portCompression (U g * siteOperator i (axis u) * (U g).conjTranspose) j
        (fun k => pureProjectorFamily u (q k)) ∈ unaryAxisSpan (axis u)) :
    ∃ V : UnaryFrame, ∀ g, IsMonomialUnitary (inFrame V (U g)) := by
  apply family_forward_axisTensorAlgebra_monomial U hU
    ((isUnaryAxis_iff _).mpr ⟨u, hu, rfl⟩)
  intro g i
  exact oblique_axisTensorAlgebra_of_product_compressions u hu hz hzt _ (hA g i)

/-- The native oblique branch: actual library matrices and actual product
compressions produce the common unary monomial frame. -/
theorem oblique_library_monomial_of_product_compressions
    (G : GateLibrary) (u : Coordinates) (hu : normSq u = 1)
    (hz : 0 < |u.z|) (hzt : |u.z| < 1)
    (hA : ∀ g (i j : Fin (G.arity g)), ∀ q : OtherPort j → Fin 4,
      portCompression (G.matrix g * siteOperator i (axis u) * (G.matrix g).conjTranspose) j
        (fun k => pureProjectorFamily u (q k)) ∈ unaryAxisSpan (axis u)) :
    SatisfiesMonomialCondition G :=
  oblique_family_monomial_of_product_compressions u hu hz hzt G.matrix G.unitary hA

/-- If the native library has no common monomial frame, an oblique axis
has a concrete conjugated local operator and a product of the finite actual
projectors whose retained unary compression escapes the axis plane. -/
theorem oblique_nonmonomial_product_witness
    (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G)
    (u : Coordinates) (hu : normSq u = 1) (hz : 0 < |u.z|) (hzt : |u.z| < 1) :
    ∃ (g : Fin G.size) (i j : Fin (G.arity g)) (q : OtherPort j → Fin 4),
      portCompression (G.matrix g * siteOperator i (axis u) * (G.matrix g).conjTranspose) j
        (fun k => pureProjectorFamily u (q k)) ∉ unaryAxisSpan (axis u) := by
  classical
  by_contra h
  push Not at h
  exact hm (oblique_library_monomial_of_product_compressions G u hu hz hzt h)


/-- The produced unary witness is Hermitian and genuinely fails to commute
with the given actual axis. It uses only a gate, one conjugated site axis,
and a finite product of the four displayed pure-state projectors. -/
theorem oblique_nonmonomial_noncommuting_witness
    (G : GateLibrary) (hm : ¬ SatisfiesMonomialCondition G)
    (u : Coordinates) (hu : normSq u = 1) (hz : 0 < |u.z|) (hzt : |u.z| < 1) :
    ∃ (g : Fin G.size) (i j : Fin (G.arity g)) (q : OtherPort j → Fin 4),
      let M := portCompression
        (G.matrix g * siteOperator i (axis u) * (G.matrix g).conjTranspose) j
        (fun k => pureProjectorFamily u (q k))
      M.conjTranspose = M ∧ axis u * M ≠ M * axis u := by
  obtain ⟨g, i, j, q, hq⟩ := oblique_nonmonomial_product_witness G hm u hu hz hzt
  let M := portCompression
    (G.matrix g * siteOperator i (axis u) * (G.matrix g).conjTranspose) j
    (fun k => pureProjectorFamily u (q k))
  have haxis : (axis u).conjTranspose = axis u :=
    ((isUnaryAxis_iff _).mpr ⟨u, hu, rfl⟩).1
  have hsite : (siteOperator i (axis u)).conjTranspose = siteOperator i (axis u) := by
    apply PortTensorFactorization.tensorFactors_hermitian
    intro k
    by_cases hki : k = i
    · simpa [siteFactors, hki, OneSitePauliAlgebra.Hermitian] using haxis
    · simp [siteFactors, hki, OneSitePauliAlgebra.Hermitian]
  have hM : M.conjTranspose = M := by
    apply portCompression_hermitian
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hsite,
        mul_assoc]
    · intro k
      exact (pureProjectorFamily_spec u hu (q k)).1
  refine ⟨g, i, j, q, hM, ?_⟩
  intro hcomm
  have hun : u ≠ OneSitePauliAlgebra.zeroCoordinates := by
    intro he
    have hez := congrArg Coordinates.z he
    have hzne : u.z ≠ 0 := abs_pos.mp hz
    exact hzne hez
  obtain ⟨a, b, hab⟩ := OneSitePauliAlgebra.commuting_hermitian_is_affine_axis
    hM hun hcomm
  apply hq
  change M ∈ unaryAxisSpan (axis u)
  rw [hab]
  exact (unaryAxisSpan (axis u)).add_mem
    ((unaryAxisSpan (axis u)).smul_mem _ (one_mem_unaryAxisSpan (axis u)))
    ((unaryAxisSpan (axis u)).smul_mem _ (axis_mem_unaryAxisSpan (axis u)))

end
end AdditiveDichotomyRebuild.ObliqueProductTomography
