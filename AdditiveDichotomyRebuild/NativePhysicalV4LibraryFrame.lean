import AdditiveDichotomyRebuild.NativePhysicalV4BlockCoreInclusion
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLibrary
import AdditiveDichotomyRebuild.UnarySymmetryGroups

/-! A Pauli subgroup normal in the actual joint-sector projective image
supplies the normalizer action of each original native gate, and
the Clifford normalizer reflects through its physical placement. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower UnaryCharacterExactification UnarySymmetryGroups
open NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyLibrary
open NativeFiniteTowerCliffordAssemblyBlockIntersections
open OneSitePauliAlgebra (pauliX pauliZ)

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The two physical rays belonging to the literal exact unary subgroup
act by commuting global X and Z on each native gate. -/
theorem libraryCommutesWithGlobals_of_exact_physical_axes (G : GateLibrary)
    (X Z : UnaryFrame) (hX : X.matrix = pauliX) (hZ : Z.matrix = pauliZ)
    (hx : UnarySymmetryGroups.projectivize (ofFrame X) ∈ K G)
    (hz : UnarySymmetryGroups.projectivize (ofFrame Z) ∈ K G) :
    libraryCommutesWithGlobals G := by
  have h (A : UnaryFrame) (ha : UnarySymmetryGroups.projectivize (ofFrame A) ∈ K G)
      (g : Fin G.size) : Commute (G.matrix g) (tensorPower A.matrix (G.arity g)) := by
    have he := (frame_mem_K_iff G A).mp ha g
    change G.matrix g * tensorPower A.matrix (G.arity g) * (G.matrix g).conjTranspose =
      (1 : ℂ) • tensorPower A.matrix (G.arity g) at he
    rw [one_smul] at he
    have he' := congrArg (fun T : QubitMatrix (G.arity g) => T * G.matrix g) he
    change (_ * (G.matrix g).conjTranspose) * G.matrix g = _ at he'
    rw [mul_assoc,(G.unitary g).1,mul_one] at he'
    exact he'
  intro g
  have hx' := h X hx g
  have hz' := h Z hz g
  rw [hX] at hx'
  rw [hZ] at hz'
  exact ⟨hx',hz'⟩

variable {n : ℕ} {x y : Bit}
variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem jointRestriction_congr {U V : QubitMatrix n}
    (hU : CommutesWithGlobals U) (hV : CommutesWithGlobals V) (h : U = V) :
    jointRestriction x y U hU = jointRestriction x y V hV := by
  subst V
  rfl

/-- Normality in the actual sector image induces conjugation by original
physical width matrices on the represented intrinsic rays. -/
theorem jointWidthRepresentation_preserves_rays (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) (B : Module.Basis ι ℂ (jointSector n x y))
    (s : System P ι) (hs : projectivePauli s ≤ jointProjectiveWidthGroup G hG B)
    [( (projectivePauli s).subgroupOf (jointProjectiveWidthGroup G hG B)).Normal]
    (w : widthGroup G n) (T : Module.End ℂ (jointSector n x y))
    (hT : IntrinsicJointPauliRay B s T) :
    IntrinsicJointPauliRay B s
      (jointRestriction x y w.val.val (widthGroup_le_globallyCommutingUnits G hG n w.property) *
        T * jointRestriction x y w.val.val.conjTranspose
          (widthGroup_le_globallyCommutingUnits G hG n w.property).conjTranspose) := by
  obtain ⟨p,c,hc,rfl⟩ := hT
  let H := jointProjectiveWidthGroup G hG B
  let R := jointWidthRepresentation G hG B
  let u : H := ⟨project (R w),⟨w,rfl⟩⟩
  have hp : project (s.representative p) ∈ projectivePauli s := Subgroup.subset_closure ⟨p,rfl⟩
  let v : H := ⟨project (s.representative p),hs hp⟩
  have hv : v ∈ (projectivePauli s).subgroupOf H := hp
  have huv := (inferInstance : ((projectivePauli s).subgroupOf H).Normal).conj_mem v hv u
  change project (R w) * project (s.representative p) * (project (R w))⁻¹ ∈
    (projectivePauli s : Set (ProjectiveMatrixGroup ι)) at huv
  rw [← map_inv,← map_mul,← map_mul,projectivePauli_eq_range] at huv
  obtain ⟨q,hq⟩ := huv
  obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp hq.symm
  have he := congrArg (fun g : MatUnit ι => g.val) hz
  change (R w).val * (s.representative p).val * ((R w)⁻¹).val =
    ((z : ℂ) • (1 : Mat ι)) * (s.representative q).val at he
  rw [smul_mul_assoc,one_mul,← map_inv R] at he
  have hAdj : (w⁻¹ : widthGroup G n).val.val = w.val.val.conjTranspose :=
    matrixUnit_inv_eq_conjTranspose w.val (widthGroup_isUnitary w.property)
  have hInvAction :
      Matrix.toLinAlgEquiv B (R w⁻¹).val =
        jointRestriction x y w.val.val.conjTranspose
          (widthGroup_le_globallyCommutingUnits G hG n w.property).conjTranspose := by
    change Matrix.toLinAlgEquiv B ((Matrix.toLinAlgEquiv B).symm
      (jointRestriction x y (w⁻¹ : widthGroup G n).val.val _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact jointRestriction_congr (x := x) (y := y)
      (widthGroup_le_globallyCommutingUnits G hG n (w⁻¹).property)
      (widthGroup_le_globallyCommutingUnits G hG n w.property).conjTranspose hAdj
  have hAction : Matrix.toLinAlgEquiv B (R w).val =
      jointRestriction x y w.val.val (widthGroup_le_globallyCommutingUnits G hG n w.property) := by
    change Matrix.toLinAlgEquiv B ((Matrix.toLinAlgEquiv B).symm
      (jointRestriction x y w.val.val (widthGroup_le_globallyCommutingUnits G hG n w.property))) = _
    exact (Matrix.toLinAlgEquiv B).apply_symm_apply _
  have hE := congrArg (Matrix.toLinAlgEquiv B) he
  rw [map_mul,map_mul,map_smul,hAction,hInvAction,← jointIntrinsicBasis_apply,
    ← jointIntrinsicBasis_apply] at hE
  refine ⟨q,c*z,mul_ne_zero hc z.ne_zero,?_⟩
  rw [mul_smul_comm,smul_mul_assoc,hE,smul_smul]

/-- Apply the verified physical frame recovery to every original gate
at an actual doubled width with room for two spectators. -/
theorem library_clifford_of_coordinate_jointBlocks (G : GateLibrary)
    (hG : libraryCommutesWithGlobals G) {k : ℕ} (hk : 3 ≤ k)
    (hwidth : ∀ g, G.arity g + 2 ≤ k+k)
    (B : Module.Basis ι ℂ (jointSector (k+k) x y)) (s : System P ι)
    (h2 : ∀ p : P, p*p=1)
    (hs : projectivePauli s ≤ jointProjectiveWidthGroup G hG B)
    [((projectivePauli s).subgroupOf (jointProjectiveWidthGroup G hG B)).Normal]
    (hcoord : ∀ J : Finset (Fin (k+k)), J.card = k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace x y (J : Set (Fin (k+k))))) :
    SatisfiesCliffordCondition G := by
  classical
  refine ⟨identityFrame,?_⟩
  intro g
  rw [inFrame_identity]
  have hw := hwidth g
  let p : Placement (G.arity g) (k+k) := Fin.castLEEmb (by omega)
  let a : GateApplication G (k+k) := ⟨g,p⟩
  let S : Finset (Fin (k+k)) := Finset.univ.map p
  have hS : (S : Set (Fin (k+k))) = Set.range p := by ext i; simp [S]
  have hcard : S.card = G.arity g := by simp [S]
  have hcompl : 1 < Sᶜ.card := by
    rw [Finset.card_compl,hcard,Fintype.card_fin]
    omega
  obtain ⟨j,l,hj,hl,hjl⟩ := Finset.one_lt_card_iff.mp hcompl
  have hj' : j ∉ S := Finset.mem_compl.mp hj
  have hl' : l ∉ S := Finset.mem_compl.mp hl
  have hlocal : place p (G.matrix g) ∈ localSpace (S : Set (Fin (k+k))) := by
    rw [hS,localSpace_range_placement]
    exact ⟨G.matrix g,rfl⟩
  have hu := widthGroup_isUnitary (nativeGateUnit_mem_widthGroup a)
  let w : widthGroup G (k+k) := ⟨nativeGateUnit a,nativeGateUnit_mem_widthGroup a⟩
  have hg := (commutesWithGlobals_place_iff p _).mpr (hG g)
  exact (isCliffordUnitary_place_iff p (G.unitary g)).mp
    (clifford_of_coordinate_jointBlocks hk B s h2 hcoord S hjl hj' hl' hlocal hu hg
      (jointWidthRepresentation_preserves_rays G hG B s hs w))

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
