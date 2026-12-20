import AdditiveDichotomyRebuild.NativeCyclicWeilCoordinateSupport
import CFSG.LieType.Universal.Unitary.Comparison

/-! Restriction to an actual coordinate block is a full special-unitary
representation. Finite cardinality then identifies its full image. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix GateSemantics MonomialCircuitEstimator
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeCanonicalWeilOrbits
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}

private def supportRestriction (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin S.card) (Fin S.card) F :=
  A.submatrix (supportPlacement S) (supportPlacement S)

private def supportSplit (S : Finset (Fin n)) :
    Fin S.card ⊕ OffWire (supportPlacement S) ≃ Fin n := placementWireEquiv (supportPlacement S)

omit [Finite F] [CharP F 2] in
private theorem supportSplit_fromBlocks (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) F)
    (hA : HasCoordinateSupport S A) :
    A.submatrix (supportSplit S) (supportSplit S) = Matrix.fromBlocks (supportRestriction S A)
      0 0 (1 : Matrix (OffWire (supportPlacement S)) (OffWire (supportPlacement S)) F) := by
  classical
  let p := supportPlacement S
  have ho (i : OffWire p) : i.val ∉ S := by
    intro hi
    exact i.property ((Set.ext_iff.mp (supportPlacement_range S) i.val).mpr hi)
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · change A (p i) j.val = 0
    rw [hA _ _ (Or.inr (ho j)), Matrix.one_apply_ne]
    exact fun h => j.property ⟨i,h⟩
  · change A i.val (p j) = 0
    rw [hA _ _ (Or.inl (ho i)), Matrix.one_apply_ne]
    exact fun h => i.property ⟨j,h.symm⟩
  · change A i.val j.val = (1 : Matrix (OffWire p) (OffWire p) F) i j
    rw [hA _ _ (Or.inl (ho i))]
    simp [Matrix.one_apply, Subtype.val_injective.eq_iff]

private theorem supportRestriction_eq_implies_eq
    (S : Finset (Fin n)) {A B : Matrix (Fin n) (Fin n) F}
    (hA : HasCoordinateSupport S A) (hB : HasCoordinateSupport S B)
    (he : supportRestriction S A = supportRestriction S B) : A = B := by
  have hB' := supportSplit_fromBlocks S B hB
  rw [← he] at hB'
  have h := (supportSplit_fromBlocks S A hA).trans hB'.symm
  ext i j
  have hentry := congrFun (congrFun h ((supportSplit S).symm i)) ((supportSplit S).symm j)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using hentry

private theorem supportRestriction_mul
    (S : Finset (Fin n)) {A B : Matrix (Fin n) (Fin n) F}
    (hA : HasCoordinateSupport S A) (hB : HasCoordinateSupport S B) :
    supportRestriction S (A * B) = supportRestriction S A * supportRestriction S B := by
  classical
  let e := supportSplit S
  have h := Matrix.submatrix_mul_equiv A B e e e
  change A.submatrix (supportSplit S) (supportSplit S) *
      B.submatrix (supportSplit S) (supportSplit S) =
      (A*B).submatrix (supportSplit S) (supportSplit S) at h
  rw [supportSplit_fromBlocks S A hA,supportSplit_fromBlocks S B hB,Matrix.fromBlocks_multiply] at h
  ext i j
  have he := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  simpa [supportRestriction,supportSplit,placementWireEquiv] using he.symm

private theorem supportRestriction_det (S : Finset (Fin n)) {A : Matrix (Fin n) (Fin n) F}
    (hA : HasCoordinateSupport S A) : (supportRestriction S A).det = A.det := by
  classical
  let e := supportSplit S
  have h := Matrix.det_submatrix_equiv_self e A
  change (A.submatrix (supportSplit S) (supportSplit S)).det = A.det at h
  rw [supportSplit_fromBlocks S A hA, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at h
  exact h

private theorem supportRestriction_unitary (σ : F ≃+* F)
    (S : Finset (Fin n)) {A : Matrix (Fin n) (Fin n) F} (hA : HasCoordinateSupport S A)
    (hU : conjTr σ A * A = 1) :
    conjTr σ (supportRestriction S A) * supportRestriction S A = 1 := by
  classical
  let e := supportSplit S
  have h := congrArg (fun U : Matrix (Fin n) (Fin n) F => U.submatrix e e) hU
  rw [← Matrix.submatrix_mul_equiv (conjTr σ A) A e e e, Matrix.submatrix_one_equiv] at h
  have he : (conjTr σ A).submatrix e e = ((A.submatrix e e).map σ)ᵀ := rfl
  rw [he] at h
  change ((A.submatrix (supportSplit S) (supportSplit S)).map σ)ᵀ *
    (A.submatrix (supportSplit S) (supportSplit S)) = 1 at h
  rw [supportSplit_fromBlocks S A hA, Matrix.fromBlocks_map, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply] at h
  ext i j
  have hentry := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  simpa [conjTr, Matrix.one_apply] using hentry

private def restrictSUid (S : Finset (Fin n)) (σ : F ≃+* F) (B : SUid σ n)
    (hB : HasCoordinateSupport S (B.val : Matrix (Fin n) (Fin n) F)) : SUid σ S.card := by
  let A := supportRestriction S (B.val : Matrix (Fin n) (Fin n) F)
  have hdet : A.det = 1 := (supportRestriction_det S hB).trans B.property.1
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hdet]; exact one_ne_zero),?_⟩
  exact ⟨hdet,supportRestriction_unitary σ S hB B.property.2⟩

def restrictSUidHom {G : Type*} [Group G] (S : Finset (Fin n)) (σ : F ≃+* F)
    (ι : G →* SUid σ n) (hS : ∀ g, HasCoordinateSupport S ((ι g).val : Matrix (Fin n) (Fin n) F)) :
    G →* SUid σ S.card where
  toFun g := restrictSUid S σ (ι g) (hS g)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change supportRestriction S ((ι 1).val : Matrix (Fin n) (Fin n) F) = 1
    rw [map_one]
    exact Matrix.submatrix_one_embedding (supportPlacement S)
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change supportRestriction S ((ι (g*h)).val : Matrix (Fin n) (Fin n) F) =
      supportRestriction S ((ι g).val : Matrix (Fin n) (Fin n) F) *
        supportRestriction S ((ι h).val : Matrix (Fin n) (Fin n) F)
    rw [map_mul]
    exact supportRestriction_mul S (hS g) (hS h)

theorem restrictSUidHom_injective {G : Type*} [Group G] (S : Finset (Fin n)) (σ : F ≃+* F)
    (ι : G →* SUid σ n) (hS : ∀ g, HasCoordinateSupport S ((ι g).val : Matrix (Fin n) (Fin n) F))
    (hι : Function.Injective ι) : Function.Injective (restrictSUidHom S σ ι hS) := by
  intro g h he
  apply hι
  apply Subtype.ext
  apply Units.ext
  exact supportRestriction_eq_implies_eq S (hS g) (hS h)
    (congrArg (fun B : SUid σ S.card => (B.val : Matrix (Fin S.card) (Fin S.card) F)) he)

/-- An injective copy of the rank-k special unitary group supported on
exactly k natural coordinates exhausts the supported special unitary image. -/
theorem supported_SU_image_inclusion (hF : Nat.card F = 4) (S : Finset (Fin n))
    (ι κ : StandardSU F S.card →* SUid (unitaryInvolution F 2 1) n)
    (hSι : ∀ g, HasCoordinateSupport S ((ι g).val : Matrix (Fin n) (Fin n) F))
    (hSκ : ∀ g, HasCoordinateSupport S ((κ g).val : Matrix (Fin n) (Fin n) F))
    (hκ : Function.Injective κ) :
    ∀ g, ∃ h, ι g = κ h := by
  classical
  let σ := unitaryInvolution F 2 1
  let j := restrictSUidHom S σ κ hSκ
  have hj := restrictSUidHom_injective S σ κ hSκ hκ
  obtain ⟨P,hP⟩ := exists_wittMatrix (p := 2) (f := 1) (by simpa using hF) S.card
  let e : StandardSU F S.card ≃* SUid σ S.card := conjEquiv P hP
  have hsurj : Function.Surjective j := by
    let _ : Fintype (StandardSU F S.card) := Fintype.ofFinite _
    let _ : Fintype (SUid σ S.card) := Fintype.ofFinite _
    exact ((Fintype.bijective_iff_injective_and_card j).mpr
      ⟨hj,Fintype.card_congr e.toEquiv⟩).2
  intro g
  obtain ⟨h,he⟩ := hsurj (restrictSUid S σ (ι g) (hSι g))
  refine ⟨h,?_⟩
  apply Subtype.ext
  apply Units.ext
  exact supportRestriction_eq_implies_eq S (hSι g) (hSκ h)
    (congrArg (fun B : SUid σ S.card => (B.val : Matrix (Fin S.card) (Fin S.card) F)) he.symm)

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
