import AdditiveDichotomyRebuild.NativeResidualTensorUniformityCoordinates
import AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesBinary

/-! Simultaneous ordinary coordinates for irreducible representations of
a finite external product. -/
namespace AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesFinite
open Representation NativeNormalPRestrictionCoordinates FiniteMomentCommutant
open NativeResidualTensorUniformity
open scoped TensorProduct BigOperators Kronecker MonoidAlgebra
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

section TensorCoordinates
variable {G H V W X I J : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensor_coordinates_entry
    (σ : Representation ℂ G V) (τ : Representation ℂ H W)
    (ρ : Representation ℂ (G × H) X)
    (E : Representation.Equiv
      (Representation.tprod (σ.comp (MonoidHom.fst G H))
        (τ.comp (MonoidHom.snd G H))) ρ)
    (b : Module.Basis I ℂ V) (c : Module.Basis J ℂ W)
    (g : G) (h : H) (i k : I) (j l : J) :
    LinearMap.toMatrix ((b.tensorProduct c).map E.toLinearEquiv)
      ((b.tensorProduct c).map E.toLinearEquiv) (ρ (g,h)) (i,j) (k,l) =
      LinearMap.toMatrix b b (σ g) i k * LinearMap.toMatrix c c (τ h) j l := by
  have he := congrArg (fun f : (V ⊗[ℂ] W) →ₗ[ℂ] X => f (b k ⊗ₜ[ℂ] c l))
    (E.isIntertwining' (g,h))
  change E.toLinearEquiv (σ g (b k) ⊗ₜ[ℂ] τ h (c l)) =
    ρ (g,h) (E.toLinearEquiv (b k ⊗ₜ[ℂ] c l)) at he
  simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply,
    Module.Basis.tensorProduct_apply]
  rw [← he]
  change (b.tensorProduct c).repr
      (E.toLinearEquiv.symm (E.toLinearEquiv (σ g (b k) ⊗ₜ[ℂ] τ h (c l)))) (i,j) = _
  rw [E.toLinearEquiv.symm_apply_apply]
  simp [mul_comm]
end TensorCoordinates

section Indices
variable {ι : Type*} (P : ι → Type*) [∀ i, Group (P i)]

/-- Reindexing the sites uses the actual product-group equivalence. -/
def productReindex {κ : Type*} (e : κ ≃ ι) :
    (∀ i, P i) ≃* (∀ k, P (e k)) where
  toEquiv := (Equiv.piCongrLeft P e).symm
  map_mul' _ _ := rfl

/-- Split the distinguished Option site from all remaining sites. -/
def productOptionEquiv {κ : Type*} (Q : Option κ → Type*) [∀ i, Group (Q i)] :
    (∀ i, Q i) ≃* (Q none × ∀ i, Q (some i)) where
  toFun g := (g none,fun i => g (some i))
  invFun g := fun i => Option.rec g.1 g.2 i
  left_inv g := by ext i; cases i <;> rfl
  right_inv g := rfl
  map_mul' _ _ := rfl

def configOptionEquiv {κ : Type*} (d₀ : ℕ) (d : κ → ℕ) :
    (Fin d₀ × ∀ i, Fin (d i)) ≃ (∀ i : Option κ, Fin (Option.rec d₀ d i)) where
  toFun x := fun i => Option.rec x.1 x.2 i
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by ext i; cases i <;> rfl
end Indices

universe u v w

/-- The complete coordinate output records the single chosen ambient
basis and literal product entries for every element of the product group. -/
def HasFiniteTensorCoordinates {ι : Type u} [Fintype ι]
    (P : ι → Type v) [∀ i, Group (P i)]
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (∀ i, P i) V) : Prop := by
  classical
  exact ∃ d : ι → ℕ, (∀ i, 0 < d i) ∧
    ∃ b : Module.Basis (∀ i, Fin (d i)) ℂ V,
    ∃ τ : ∀ i, P i →* (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ,
      (∀ i, IsIrreducible (matrixRepresentation (τ i))) ∧
      ∀ g x y, LinearMap.toMatrix b b (ρ g) x y =
        ∏ i, (τ i (g i)).val (x i) (y i)

structure LocalTensorCoordinates (P : Type v) [Group P] where
  dimension : ℕ
  positive : 0 < dimension
  matrices : P →* (Matrix (Fin dimension) (Fin dimension) ℂ)ˣ
  irreducible : IsIrreducible (matrixRepresentation matrices)

theorem LocalTensorCoordinates.entry_cast {P : Type v} [Group P]
    (A B : LocalTensorCoordinates P) (h : A = B) (g : P)
    (x y : Fin B.dimension) :
    (A.matrices g).val (Fin.cast (congrArg LocalTensorCoordinates.dimension h).symm x)
      (Fin.cast (congrArg LocalTensorCoordinates.dimension h).symm y) =
      (B.matrices g).val x y := by
  subst B
  rfl

section Reindex
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
  (P : ι → Type v) [∀ i, Group (P i)]
  {V : Type w} [AddCommGroup V] [Module ℂ V]

theorem hasFiniteTensorCoordinates_of_equiv (e : κ ≃ ι)
    (ρ : Representation ℂ (∀ i, P i) V)
    (hc : HasFiniteTensorCoordinates (fun k => P (e k))
      (ρ.comp (productReindex P e).symm.toMonoidHom)) :
    HasFiniteTensorCoordinates P ρ := by
  classical
  obtain ⟨d,hd,b,τ,hτ,hm⟩ := hc
  let T (k : κ) : LocalTensorCoordinates (P (e k)) := ⟨d k,hd k,τ k,hτ k⟩
  let T' : ∀ i, LocalTensorCoordinates (P i) :=
    Equiv.piCongrLeft (fun i => LocalTensorCoordinates (P i)) e T
  have hT (k : κ) : T' (e k) = T k := Equiv.piCongrLeft_apply_apply _ _ _ k
  let d' : ι → ℕ := fun i => (T' i).dimension
  let τ' (i : ι) : P i →* (Matrix (Fin (d' i)) (Fin (d' i)) ℂ)ˣ := (T' i).matrices
  let E : (∀ k, Fin (d k)) ≃ (∀ i, Fin (d' i)) :=
    Equiv.piCongr e (fun k => finCongr (congrArg LocalTensorCoordinates.dimension (hT k)).symm)
  refine ⟨d',fun i => (T' i).positive,b.reindex E,τ',?_,?_⟩
  · intro i
    exact (T' i).irreducible
  · intro g x y
    simp only [LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply]
    have h := hm (productReindex P e g) (E.symm x) (E.symm y)
    have he : (ρ.comp (productReindex P e).symm.toMonoidHom)
        (productReindex P e g) = ρ g := by simp
    rw [he] at h
    rw [LinearMap.toMatrix_apply] at h
    rw [h]
    apply Fintype.prod_equiv e
    intro k
    simpa [τ',E,productReindex,Equiv.piCongr] using
      LocalTensorCoordinates.entry_cast (T k) (T' (e k)) (hT k).symm
        (g (e k)) (x (e k)) (y (e k))
end Reindex

section Empty
variable (P : PEmpty.{u+1} → Type v) [∀ i, Group (P i)]
  {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem hasFiniteTensorCoordinates_empty
    (ρ : Representation ℂ (∀ i, P i) V) [IsIrreducible ρ] :
    HasFiniteTensorCoordinates P ρ := by
  classical
  have hdim := IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  let d : PEmpty.{u+1} → ℕ := fun i => nomatch i
  let E : Fin (Module.finrank ℂ V) ≃ (∀ i, Fin (d i)) :=
    (finCongr hdim).trans (Equiv.ofUnique _ _)
  let b := (Module.finBasis ℂ V).reindex E
  refine ⟨d,(fun i => nomatch i),b,(fun i => nomatch i),(fun i => nomatch i),?_⟩
  intro g x y
  have hg : g = 1 := Subsingleton.elim _ _
  rw [hg,map_one,LinearMap.toMatrix_one]
  simp [Matrix.one_apply,Subsingleton.elim x y]
end Empty

section Option
variable {ι : Type u} [Fintype ι]
  (P : Option ι → Type v) [∀ i, Group (P i)] [∀ i, Fintype (P i)]
  {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem hasFiniteTensorCoordinates_option
    (ih : ∀ (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ (∀ i, P (some i)) W) [IsIrreducible τ],
      HasFiniteTensorCoordinates (fun i => P (some i)) τ)
    (ρ : Representation ℂ (∀ i, P i) V) [IsIrreducible ρ] :
    HasFiniteTensorCoordinates P ρ := by
  classical
  let A := productOptionEquiv P
  let ρ' := ρ.comp A.symm.toMonoidHom
  have : IsIrreducible ρ' := irreducible_comp_equiv ρ A.symm
  obtain ⟨S,hS,hR,E,_⟩ :=
    NativeResidualMultiTensorCoordinatesBinary.exists_binary_tensor ρ'
  have := hS
  have := hR
  let σ := NativeResidualMultiTensorCoordinatesBinary.leftSimple ρ' S
  let R := NativeResidualMultiTensorCoordinatesBinary.rightMultiplicity ρ' S
  have hσ : IsIrreducible σ := irreducible_comp_equiv S.toRepresentation
    NativeResidualMultiTensorCoordinatesBinary.leftEquiv
  have := hσ
  obtain ⟨d,hd,b,τ,hτ,hm⟩ := ih _ R
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[P none] σ.asModule
  have : Nontrivial S.toSubmodule :=
    σ.asModuleEquiv.symm.toEquiv.nontrivial
  let d₀ := Module.finrank ℂ S.toSubmodule
  let b₀ := Module.finBasis ℂ S.toSubmodule
  let τ₀ := coordinateMatrices σ b₀
  have hτ₀ : IsIrreducible (matrixRepresentation τ₀) :=
    coordinateMatrices_irreducible σ b₀
  let L : ∀ i, LocalTensorCoordinates (P i) := by
    intro i
    cases i with
    | none => exact ⟨d₀,Module.finrank_pos,τ₀,hτ₀⟩
    | some i => exact ⟨d i,hd i,τ i,hτ i⟩
  let d' : Option ι → ℕ := fun i => (L i).dimension
  let τ' (i : Option ι) : P i →* (Matrix (Fin (d' i)) (Fin (d' i)) ℂ)ˣ := (L i).matrices
  have hdim (i : Option ι) : d' i = Option.rec d₀ d i := by cases i <;> rfl
  let C := (configOptionEquiv d₀ d).trans
    (Equiv.piCongrRight fun i => finCongr (hdim i).symm)
  let b' := ((b₀.tensorProduct b).map E.toLinearEquiv).reindex C
  refine ⟨d',?_,b',τ',?_,?_⟩
  · intro i
    cases i with
    | none => exact Module.finrank_pos
    | some i => exact hd i
  · intro i
    cases i with
    | none => exact hτ₀
    | some i => exact hτ i
  · intro g x y
    have hentry := tensor_coordinates_entry σ R ρ' E b₀ b
      (g none) (fun i => g (some i)) (x none) (y none)
      (fun i => x (some i)) (fun i => y (some i))
    have he : ρ' (g none,fun i => g (some i)) = ρ g := by
      change ρ (A.symm (A g)) = ρ g
      rw [A.symm_apply_apply]
    rw [he] at hentry
    rw [hm] at hentry
    change LinearMap.toMatrix ((b₀.tensorProduct b).map E.toLinearEquiv)
        ((b₀.tensorProduct b).map E.toLinearEquiv) (ρ g)
        (x none,fun i => x (some i)) (y none,fun i => y (some i)) =
      (τ₀ (g none)).val (x none) (y none) *
        ∏ i, (τ i (g (some i))).val (x (some i)) (y (some i)) at hentry
    simpa [b',C,configOptionEquiv,LinearMap.toMatrix_apply,τ',d',L,
      Fintype.prod_option] using hentry
end Option

/-- A finite product has one common tensor basis. No scalar leftover
space is omitted: the empty-product endpoint is proved one-dimensional. -/
theorem exists_finite_tensor_coordinates {ι : Type u} [Fintype ι]
    (P : ι → Type v) [∀ i, Group (P i)] [∀ i, Fintype (P i)]
    {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (∀ i, P i) V) [IsIrreducible ρ] :
    HasFiniteTensorCoordinates P ρ := by
  classical
  let T : ∀ (κ : Type u) [Fintype κ], Prop := fun κ _ =>
    ∀ (Q : κ → Type v) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)]
      (W : Type w) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (∀ i, Q i) W) [IsIrreducible σ],
      HasFiniteTensorCoordinates Q σ
  have hall : T ι := by
    apply Fintype.induction_empty_option (P := T)
    · intro α β _ e h
      letI : Fintype α := Fintype.ofEquiv β e.symm
      intro Q _ _ W _ _ _ σ _
      apply hasFiniteTensorCoordinates_of_equiv Q e σ
      have := irreducible_comp_equiv σ (productReindex Q e).symm
      exact h (fun a => Q (e a)) W (σ.comp (productReindex Q e).symm.toMonoidHom)
    · intro Q _ _ W _ _ _ σ _
      exact hasFiniteTensorCoordinates_empty Q σ
    · intro α _ h Q _ _ W _ _ _ σ _
      exact hasFiniteTensorCoordinates_option Q (h (fun a => Q (some a))) σ
  exact hall P V ρ

end
end AdditiveDichotomyRebuild.NativeResidualMultiTensorCoordinatesFinite
