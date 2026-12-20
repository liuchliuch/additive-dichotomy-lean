import AdditiveDichotomyRebuild.NativeParitySymplecticRefinements
import AdditiveDichotomyRebuild.NativeParitySubdirectGraph
import CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration.Bridge

/-! Isometric transport of the split orthogonal model in the actual
binary Pauli label coordinates. -/
namespace AdditiveDichotomyRebuild.NativeParitySplitOrthogonalCoordinates

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySymplecticRefinements
open NativeParitySubdirect NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativePauliNormalizerTrace
open CFSG.ClassicalGroups.Orthogonal
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open QuadraticMap

noncomputable section

section Transport

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  {A : QuadraticForm (ZMod 2) V} {B : QuadraticForm (ZMod 2) W}

private theorem conjugate_eichler (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, B (e x) = A x)
    {u v : V} (hu : A u = 0) (huv : polar A u v = 0) :
    conjAut e (eichler A u v) = eichler B (e u) (e v) := by
  have hu' : B (e u) = 0 := (he u).trans hu
  have huv' : polar B (e u) (e v) = 0 := (polar_isometry e he u v).trans huv
  apply LinearEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [conjAut_apply,LinearEquiv.symm_apply_apply,eichler_apply hu huv,eichler_apply hu' huv']
  simp only [map_sub,map_add,map_smul,he,polar_isometry e he]

/-- Transport the actual elementary subgroup by transporting each
Eichler generator. This applies in every rank. -/
theorem map_elementaryGroup_of_isometry
    (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, B (e x) = A x) :
    (elementaryGroup A).map (conjAut e).toMonoidHom = elementaryGroup B := by
  apply le_antisymm
  · rw [elementaryGroup,MonoidHom.map_closure,Subgroup.closure_le]
    rintro _ ⟨_,⟨u,v,hu,huv,rfl⟩,rfl⟩
    change conjAut e (eichler A u v) ∈ elementaryGroup B
    rw [conjugate_eichler e he hu huv]
    exact eichler_mem_elementaryGroup B _ _
  · apply elementaryGroup_le_of_eichler_mem
    intro u v hu huv
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    have hx : A x = 0 := (he x).symm.trans hu
    have hxy : polar A x y = 0 := (polar_isometry e he x y).symm.trans huv
    exact ⟨eichler A x y,eichler_mem_elementaryGroup A x y,conjugate_eichler e he hx hxy⟩

/-- The orthogonal group is transported by the same isometry. -/
theorem map_orthogonalGroup_of_isometry
    (e : V ≃ₗ[ZMod 2] W) (he : ∀ x, B (e x) = A x) :
    (TauCeti.QuadraticMap.orthogonalGroup A).map (conjAut e).toMonoidHom =
      TauCeti.QuadraticMap.orthogonalGroup B := by
  have h (g : V ≃ₗ[ZMod 2] V) :
      conjAut e g ∈ TauCeti.QuadraticMap.orthogonalGroup B ↔
      g ∈ TauCeti.QuadraticMap.orthogonalGroup A := by
    simp only [TauCeti.QuadraticMap.mem_orthogonalGroup_iff,conjAut_apply,he]
    constructor
    · intro h x
      simpa only [LinearEquiv.symm_apply_apply,he] using h (e x)
    · intro h x
      obtain ⟨x,rfl⟩ := e.surjective x
      simpa only [LinearEquiv.symm_apply_apply,he] using h x
  ext g
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (h g).mpr hg
  · intro hg
    obtain ⟨g,rfl⟩ := (conjAut e).surjective g
    exact ⟨g,(h g).mp hg,rfl⟩

end Transport

theorem hyperbolicForm_isStdSpace (d : ℕ) : IsStdSpace true (hyperbolicForm d) d :=
  ⟨(coordinateEquiv d).symm,fun _ => rfl⟩

/-- In hyperbolic coordinates, the subgroup defined on the direct sum
equals the elementary orthogonal group of the hyperbolic form. -/
theorem hyperbolicOmega_eq_elementaryGroup (d : ℕ) :
    hyperbolicOmega d = elementaryGroup (hyperbolicForm d) := by
  have h := map_elementaryGroup_of_isometry (B := splitForm d) (A := hyperbolicForm d)
    (coordinateEquiv d).symm (fun _ => rfl)
  change (elementaryGroup (hyperbolicForm d)).map (toCoordinates d).toMonoidHom = splitOmega d at h
  rw [hyperbolicOmega,← h]
  exact Subgroup.comap_map_eq_self_of_injective (toCoordinates d).injective _

theorem hyperbolicOrthogonal_eq_orthogonalGroup (d : ℕ) :
    hyperbolicOrthogonal d = TauCeti.QuadraticMap.orthogonalGroup (hyperbolicForm d) := by
  ext g
  rw [mem_hyperbolicOrthogonal_iff,TauCeti.QuadraticMap.mem_orthogonalGroup_iff]

/-- Any standard plus form on the actual labels admits a change to the
hyperbolic coordinates, transporting the two actual subgroups. -/
theorem exists_plus_hyperbolic_coordinates {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} {A : QuadraticForm (ZMod 2) V} (hA : IsStdSpace true A d) :
    ∃ e : V ≃ₗ[ZMod 2] HyperbolicSpace d,
      (∀ x, hyperbolicForm d (e x) = A x) ∧
      (elementaryGroup A).map (conjAut e).toMonoidHom = hyperbolicOmega d ∧
      (TauCeti.QuadraticMap.orthogonalGroup A).map (conjAut e).toMonoidHom =
        hyperbolicOrthogonal d := by
  obtain ⟨a,ha⟩ := hA
  let e := a.trans (coordinateEquiv d)
  have he (x : V) : hyperbolicForm d (e x) = A x := by
    rw [hyperbolicForm_apply]
    change splitForm d ((coordinateEquiv d).symm ((coordinateEquiv d) (a x))) = A x
    rw [LinearEquiv.symm_apply_apply]
    exact ha x
  refine ⟨e,he,?_,?_⟩
  · rw [hyperbolicOmega_eq_elementaryGroup]
    exact map_elementaryGroup_of_isometry e he
  · rw [hyperbolicOrthogonal_eq_orthogonalGroup]
    exact map_orthogonalGroup_of_isometry e he

@[simp] theorem labelLinear_labelAut {d : ℕ} (e : HyperbolicLinear d) :
    labelLinear (labelAut e) = e :=
  LinearEquiv.ext fun _ => rfl

/-- Labels in the hyperbolic model can be read directly as labels of
any original standard plus form. The inverse map conjugates the two
actual subgroups to their hyperbolic models. -/
theorem exists_plus_label_reindex {d : ℕ} {A : QuadraticForm (ZMod 2) (HyperbolicSpace d)}
    (hA : IsStdSpace true A d) :
    ∃ a : Label d ≃* Label d,
      (∀ x, A (labelLinear a x) = hyperbolicForm d x) ∧
      (elementaryGroup A).map (conjAut (labelLinear a).symm).toMonoidHom = hyperbolicOmega d ∧
      (TauCeti.QuadraticMap.orthogonalGroup A).map (conjAut (labelLinear a).symm).toMonoidHom =
        hyperbolicOrthogonal d := by
  obtain ⟨e,he,hE,hO⟩ := exists_plus_hyperbolic_coordinates hA
  refine ⟨labelAut e.symm,?_,?_,?_⟩
  · intro x
    rw [labelLinear_labelAut,← he,LinearEquiv.apply_symm_apply]
  · simpa only [labelLinear_labelAut,LinearEquiv.symm_symm] using hE
  · simpa only [labelLinear_labelAut,LinearEquiv.symm_symm] using hO

section Reindex

variable {d : ℕ} {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Group Γ]

/-- Applying the same change of labels to both Pauli systems transports
any original action to conjugation in the new coordinates. -/
theorem reindexPauliSystem_realizesAction_of_coordinates
    (s : System (Label d) ι) (e : HyperbolicLinear d)
    {U : MatUnit ι} {g : HyperbolicLinear d} (h : RealizesAction s U (labelAut g)) :
    RealizesAction (reindexPauliSystem s (labelAut e.symm)) U (labelAut (conjAut e g)) := by
  intro p
  change project (U * s.representative (labelAut e.symm p) * U⁻¹) =
    project (s.representative (labelAut e.symm (labelAut (conjAut e g) p)))
  rw [h (labelAut e.symm p)]
  congr 2
  apply Multiplicative.toAdd.injective
  change g (e.symm p.toAdd) = e.symm (conjAut e g p.toAdd)
  rw [conjAut_apply,LinearEquiv.symm_apply_apply]

variable [Nonempty ι]

/-- The diagonal relabeling only permutes the generators of an original
sector's Pauli subgroup. -/
theorem pauliImage_reindexPauliSystem_eq
    (s : System (Label d) ι) (u : Γ →* MatUnit ι)
    (hs : ∀ p, labelProjective s p ∈ sectorImage u)
    (a : Label d ≃* Label d) :
    pauliImage (reindexPauliSystem s a) u (fun p => hs (a p)) = pauliImage s u hs := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨a p,rfl⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := a.surjective p
    exact ⟨q,rfl⟩

local instance : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

omit [Nonempty ι] in
/-- Under a split isometry the actual sector commutator pairing becomes
the polar form in the new hyperbolic label coordinates. -/
theorem binaryValue_reindexPauliSystem_of_coordinates
    (s : System (Label d) ι) (e : HyperbolicLinear d)
    {A : QuadraticForm (ZMod 2) (HyperbolicSpace d)}
    (he : ∀ x, hyperbolicForm d (e x) = A x)
    (hA : ∀ p q : Label d, binaryValue s p q = polar A p.toAdd q.toAdd)
    (p q : Label d) :
    binaryValue (reindexPauliSystem s (labelAut e.symm)) p q =
      polar (hyperbolicForm d) p.toAdd q.toAdd := by
  change binaryValue s (labelAut e.symm p) (labelAut e.symm q) = _
  rw [hA]
  change polar A (e.symm p.toAdd) (e.symm q.toAdd) = _
  exact polar_isometry e.symm (fun x => by rw [← he,LinearEquiv.apply_symm_apply]) _ _

end Reindex

end
end AdditiveDichotomyRebuild.NativeParitySplitOrthogonalCoordinates
