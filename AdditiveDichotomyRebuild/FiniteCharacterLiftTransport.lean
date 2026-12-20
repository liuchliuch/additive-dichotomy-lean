import AdditiveDichotomyRebuild.FiniteCharacterConjugation

/-!
# Unitary matrices and their projective images

The equivalence between `U2` and the unitary subgroup of the invertible
matrices preserves every matrix entry. Passing to the quotients by
scalar matrices identifies the projective images of corresponding lifts
and hence their orders in the character formula.
-/

namespace AdditiveDichotomyRebuild.FiniteCharacterLiftTransport

open GateSemantics FiniteCharacterAsymptotics

noncomputable section

theorem unit_inverse_eq_adjoint (u : UnaryMatrixˣ) (hu : IsUnitary (u : UnaryMatrix)) :
    ((u⁻¹ : UnaryMatrixˣ) : UnaryMatrix) = (u : UnaryMatrix).conjTranspose := by
  calc
    ((u⁻¹ : UnaryMatrixˣ) : UnaryMatrix) = ((u⁻¹ : UnaryMatrixˣ) : UnaryMatrix) * 1 := by simp
    _ = ((u⁻¹ : UnaryMatrixˣ) : UnaryMatrix) *
        ((u : UnaryMatrix) * (u : UnaryMatrix).conjTranspose) := by rw [hu.2]
    _ = _ := by rw [← mul_assoc]; simp

/-- Its carrier is definitionally the earlier UnarySymmetryGroups U2 carrier. -/
def unitaryMatrixUnits : Subgroup UnaryMatrixˣ where
  carrier := {u | IsUnitary (u : UnaryMatrix)}
  one_mem' := isUnitary_one
  mul_mem' := by intro u v hu hv; exact hu.mul hv
  inv_mem' := by
    intro u hu
    change IsUnitary ((u⁻¹ : UnaryMatrixˣ) : UnaryMatrix)
    rw [unit_inverse_eq_adjoint u hu]
    exact ⟨by simpa using hu.2, by simpa using hu.1⟩

/-- A literal-entry-preserving group equivalence; no abstract wrapper is assumed. -/
def unitaryUnitsEquiv : U2 ≃* unitaryMatrixUnits where
  toFun a := ⟨Unitary.toUnits a, matrix_isUnitary a⟩
  invFun a := ⟨(a.val : UnaryMatrix), a.property⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; apply Units.ext; rfl
  map_mul' a b := by apply Subtype.ext; apply Units.ext; rfl

@[simp] theorem unitaryUnitsEquiv_matrix (a : U2) :
    ((unitaryUnitsEquiv a).val : UnaryMatrix) = matrix a := rfl

@[simp] theorem unitaryUnitsEquiv_symm_matrix (a : unitaryMatrixUnits) :
    matrix (unitaryUnitsEquiv.symm a) = (a.val : UnaryMatrix) := rfl

/-- The range of the restricted quotient homomorphism is the literal subgroup image. -/
theorem projectiveImage_eq_map (L : Subgroup U2) :
    projectiveImage L = L.map (QuotientGroup.mk' ambientScalars) := by
  ext q
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.property, ha⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨⟨a, ha⟩, hq⟩

variable {H : Type*} [Group H] (S : Subgroup H) [S.Normal]
variable (e : U2 ≃* H) (he : ambientScalars.map e.toMonoidHom = S)

/-- Only equality of the actual scalar subgroups is needed to transport PU(2). -/
def projectiveEquiv : (U2 ⧸ ambientScalars) ≃* (H ⧸ S) :=
  QuotientGroup.congr ambientScalars S e he

@[simp] theorem projectiveEquiv_mk (a : U2) :
    projectiveEquiv S e he (QuotientGroup.mk' ambientScalars a) =
      QuotientGroup.mk' S (e a) := rfl

/-- Compatibility of actual projective subgroup images with the wrapper equivalence. -/
theorem projectiveImage_transport (L : Subgroup U2) :
    (projectiveImage L).map (projectiveEquiv S e he).toMonoidHom =
      (L.map e.toMonoidHom).map (QuotientGroup.mk' S) := by
  rw [projectiveImage_eq_map, Subgroup.map_map, Subgroup.map_map]
  congr 1

/-- Pullback of a lift preserves its projective image under the induced equivalence. -/
theorem projectiveImage_preimage_transport (L : Subgroup H) :
    (projectiveImage (L.comap e.toMonoidHom)).map (projectiveEquiv S e he).toMonoidHom =
      L.map (QuotientGroup.mk' S) := by
  rw [projectiveImage_transport]
  congr 1
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro ha
    exact ⟨e.symm a, by simpa using ha, e.apply_symm_apply a⟩

/-- The source phrase "L is a lift of K" is exact equality of these projective
subgroups. The resulting cardinal equality is derived by an actual equivalence. -/
def liftedProjectiveImageEquiv (L : Subgroup H) (K : Subgroup (H ⧸ S))
    (hL : L.map (QuotientGroup.mk' S) = K) :
    projectiveImage (L.comap e.toMonoidHom) ≃* K :=
  ((projectiveEquiv S e he).subgroupMap (projectiveImage (L.comap e.toMonoidHom))).trans
    (MulEquiv.subgroupCongr ((projectiveImage_preimage_transport S e he L).trans hL))

include he in
theorem liftedProjectiveImage_card (L : Subgroup H) (K : Subgroup (H ⧸ S))
    (hL : L.map (QuotientGroup.mk' S) = K) :
    Nat.card (projectiveImage (L.comap e.toMonoidHom)) = Nat.card K :=
  Nat.card_congr (liftedProjectiveImageEquiv S e he L K hL).toEquiv

/-- Finiteness of the original literal lift survives the wrapper change. -/
theorem finite_comap_equiv (L : Subgroup H) [Finite L] : Finite (L.comap e.toMonoidHom) := by
  let f : L.comap e.toMonoidHom → L := fun a => ⟨e a.val, a.property⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  exact e.injective (congrArg Subtype.val hab)

end
end AdditiveDichotomyRebuild.FiniteCharacterLiftTransport
