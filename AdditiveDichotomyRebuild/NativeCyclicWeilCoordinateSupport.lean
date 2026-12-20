import AdditiveDichotomyRebuild.NativeCyclicWeilCentralSupport

/-! Exact natural-coordinate support once the cubic block center is
diagonal in the common orthonormal weight basis. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open Matrix Representation NativeCanonicalWeilOrbits
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {F : Type} [Field F] [Finite F] [CharP F 2] {k n : ℕ}

def naturalMatrixRepresentation (ι : StandardSU F k →* GL (Fin n) F) :
    Representation F (StandardSU F k) (Fin n → F) :=
  (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).toAlgHom.toMonoidHom.comp
    ((Units.coeHom _).comp ι)

@[simp] theorem naturalMatrixRepresentation_apply (ι : StandardSU F k →* GL (Fin n) F)
    (g : StandardSU F k) (x : Fin n → F) :
    naturalMatrixRepresentation ι g x = (ι g : Matrix (Fin n) (Fin n) F) *ᵥ x := rfl

def centralSupportMatrix (S : Finset (Fin n)) (a : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal (fun i => if i ∈ S then a else 1)

def outsideSpace (S : Finset (Fin n)) : Submodule F (Fin n → F) where
  carrier := {x | ∀ i ∈ S, x i = 0}
  zero_mem' := by simp
  add_mem' hx hy := by intro i hi; simp [hx i hi, hy i hi]
  smul_mem' a _ hx := by intro i hi; simp [hx i hi]

private abbrev Outside (S : Finset (Fin n)) := {i : Fin n // i ∉ S}

private def outsideCoordinates (S : Finset (Fin n)) :
    outsideSpace (F := F) S ≃ₗ[F] (Outside S → F) where
  toFun x i := x.val i.val
  invFun x := ⟨fun i => if hi : i ∉ S then x ⟨i,hi⟩ else 0,
    by intro i hi; simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (if i ∉ S then x.val i else 0) = x.val i
    by_cases hi : i ∈ S
    · rw [ite_eq_right (not_not_intro hi), x.property i hi]
    · rw [ite_eq_left hi]
  right_inv x := by
    funext i
    change (if hi : i.val ∉ S then x ⟨i.val, hi⟩ else 0) = x i
    rw [dite_eq_left i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite F] [CharP F 2] in
theorem outsideSpace_finrank (S : Finset (Fin n)) :
    Module.finrank F (outsideSpace (F := F) S) = n - S.card := by
  rw [(outsideCoordinates (F := F) S).finrank_eq, Module.finrank_fintype_fun_eq_card]
  change Fintype.card {i : Fin n // ¬ i ∈ S} = _
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

omit [Finite F] [CharP F 2] in
theorem eigenspace_centralSupportMatrix_one (S : Finset (Fin n)) (a : F) (ha : a ≠ 1) :
    Module.End.eigenspace (Matrix.toLinAlgEquiv' (centralSupportMatrix S a)) 1 =
      outsideSpace (F := F) S := by
  ext x
  constructor
  · intro hx i hi
    have he := congrFun (Module.End.mem_eigenspace_iff.mp hx) i
    simp only [one_smul] at he
    change (centralSupportMatrix S a *ᵥ x) i = x i at he
    rw [centralSupportMatrix, Matrix.mulVec_diagonal, ite_eq_left hi] at he
    have hz : (a - 1) * x i = 0 := by rw [sub_mul,one_mul,he,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)
  · intro hx
    apply Module.End.mem_eigenspace_iff.mpr
    simp only [one_smul]
    funext i
    change (centralSupportMatrix S a *ᵥ x) i = x i
    rw [centralSupportMatrix, Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, hx i hi, mul_zero]
    · rw [ite_eq_right hi, one_mul]

/-- Identity outside a set of selected coordinates, with all off-support
matrix entries fixed to their literal spectator identity entries. -/
def HasCoordinateSupport (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, (i ∉ S ∨ j ∉ S) → A i j = (1 : Matrix (Fin n) (Fin n) F) i j

theorem actual_su_natural_support_of_cubic_center
    (hF : Nat.card F = 4) (hk : 5 ≤ k) (hk₃ : 3 ∣ k)
    (ω : Fˣ) (hω : ω ≠ 1) (ι : StandardSU F k →* GL (Fin n) F)
    (S : Finset (Fin n)) (a : F) (ha : a ≠ 1) (hsize : n - S.card < k.choose 2)
    (hcenter : (ι (cubicScalarSU hF hk₃ ω) : Matrix (Fin n) (Fin n) F) =
      centralSupportMatrix S a) :
    ∀ g, HasCoordinateSupport S (ι g : Matrix (Fin n) (Fin n) F) := by
  let ρ := naturalMatrixRepresentation ι
  let z := cubicScalarSU hF hk₃ ω
  have hZ : ρ z = Matrix.toLinAlgEquiv' (centralSupportMatrix S a) := congrArg (Matrix.toLinAlgEquiv' (R := F)) hcenter
  have hdim : Module.finrank F (Module.End.eigenspace (ρ z) 1) < k.choose 2 := by
    rw [hZ,eigenspace_centralSupportMatrix_one S a ha,outsideSpace_finrank]
    exact hsize
  have hfix := fixed_cubic_space_trivial hF hk hk₃ ω hω ρ hdim
  intro g i j hj
  have hcol (j : Fin n) (hj : j ∉ S) (i : Fin n) :
      (ι g : Matrix (Fin n) (Fin n) F) i j = (1 : Matrix (Fin n) (Fin n) F) i j := by
    let e : Fin n → F := Pi.single j 1
    have he : e ∈ Module.End.eigenspace (ρ z) 1 := by
      rw [hZ,eigenspace_centralSupportMatrix_one S a ha]
      intro i hi
      have hn : i ≠ j := by intro he; subst i; exact hj hi
      simp [e, hn]
    have hv := hfix g e (by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp he)
    have hb := congrFun hv i
    change ((ι g : Matrix (Fin n) (Fin n) F) *ᵥ e) i = e i at hb
    simpa [e, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hb
  by_cases hs : j ∈ S
  · have ho : i ∉ S := hj.resolve_right (not_not_intro hs)
    have hcomm : g*z = z*g := Subgroup.mem_center_iff.mp (cubicScalarSU_central hF hk₃ ω) g
    have hcu := congrArg (fun B : StandardSU F k => (ι B : Matrix (Fin n) (Fin n) F)) hcomm
    simp only [map_mul,Units.val_mul] at hcu
    change (ι g : Matrix (Fin n) (Fin n) F) * (ι z : Matrix (Fin n) (Fin n) F) =
      (ι z : Matrix (Fin n) (Fin n) F) * (ι g : Matrix (Fin n) (Fin n) F) at hcu
    rw [hcenter] at hcu
    have he := congrFun (congrFun hcu i) j
    rw [centralSupportMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_left hs, ite_eq_right ho, one_mul] at he
    have hz : (ι g : Matrix (Fin n) (Fin n) F) i j * (a - 1) = 0 := by
      rw [mul_sub,he,mul_one,sub_self]
    have hzero := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ha)
    have hne : i ≠ j := fun he => ho (he.symm ▸ hs)
    rw [hzero,Matrix.one_apply_ne hne]
  · exact hcol j hs i

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
