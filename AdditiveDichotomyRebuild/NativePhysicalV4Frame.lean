import AdditiveDichotomyRebuild.NativePhysicalV4CanonicalRays

/-! The intrinsic Pauli rays are exactly the physical global-centralizer
quotient, and the two-spectator criterion gives the original Clifford frame. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics PauliSamplingCoordinates Matrix
open NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {a b : Bit}
variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A nonzero ray represented by a physical Pauli commuting with both
global axes. Equality of its representatives is the exact global coset
relation of jointRestriction_pauliRay_eq_iff. -/
def PhysicalCentralizerJointRay (a b : Bit) (T : Module.End ℂ (jointSector n a b)) : Prop :=
  ∃ (p : Label n) (hp : CommutesWithGlobals (pauli p)) (c : ℂ), c ≠ 0 ∧
    T = c • jointRestriction a b (pauli p) hp

private theorem PhysicalCentralizerJointRay.smul {T : Module.End ℂ (jointSector n a b)}
    (hT : PhysicalCentralizerJointRay a b T) (c : ℂ) (hc : c ≠ 0) :
    PhysicalCentralizerJointRay a b (c • T) := by
  obtain ⟨p,hp,d,hd,he⟩ := hT
  exact ⟨p,hp,c*d,mul_ne_zero hc hd,by rw [he,smul_smul]⟩

/-- Inclusion of all physical pair rays identifies the entire intrinsic
Pauli system with the full physical centralizer quotient on this sector. -/
theorem intrinsicJointPauliRay_iff_physicalCentralizer (hn : Even n) (hn₂ : 2 ≤ n)
    (B : Module.Basis ι ℂ (jointSector n a b)) (s : System P ι)
    (hpair : ∀ (i j : Fin n) (hij : i ≠ j) (t : Fin 4),
      IntrinsicJointPauliRay B s (sectorPairPauli a b hij t))
    (T : Module.End ℂ (jointSector n a b)) :
    IntrinsicJointPauliRay B s T ↔ PhysicalCentralizerJointRay a b T := by
  have hin := physicalCentralizer_rays_in_intrinsic hn hn₂ B s hpair
  constructor
  · intro hT
    let r : Fin n := ⟨0,by omega⟩
    let z : Fin n := ⟨1,by omega⟩
    have hrz : r ≠ z := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let D := jointIntrinsicBasis B s
    let L : Set P := {p | PhysicalCentralizerJointRay a b (D p)}
    have hC : (⊤ : Submodule ℂ (Module.End ℂ (jointSector n a b))) ≤ coordinateSpace D L := by
      rw [← canonicalSectorRay_span hn hn₂ a b hrz]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      have hR : IntrinsicJointPauliRay B s (canonicalSectorRay a b r z x) :=
        hin (canonicalLabel r z x) (canonicalLabel_commutesWithGlobals r z x)
      obtain ⟨p,c,hc,hRep⟩ := hR
      have hp : p ∈ L := by
        refine ⟨canonicalLabel r z x,canonicalLabel_commutesWithGlobals r z x,c⁻¹,inv_ne_zero hc,?_⟩
        change D p = c⁻¹ • canonicalSectorRay a b r z x
        rw [hRep,smul_smul,inv_mul_cancel₀ hc,one_smul]
      rw [hRep]
      exact (coordinateSpace D L).smul_mem c (Submodule.subset_span ⟨p,hp,rfl⟩)
    obtain ⟨p,c,hc,he⟩ := hT
    have hp : D p ∈ coordinateSpace D L := hC (Submodule.mem_top : D p ∈ ⊤)
    have hpL : p ∈ L := D.self_mem_span_image.mp hp
    rw [he]
    exact (show PhysicalCentralizerJointRay a b (D p) from hpL).smul c hc
  · rintro ⟨p,hp,c,hc,rfl⟩
    exact (hin p hp).smul c hc

/-- The original coordinate k-block hypothesis suffices for the exact
global-centralizer quotient conclusion. -/
theorem coordinate_blocks_identify_jointPauli {k : ℕ} (hk : 3 ≤ k) {x y : Bit}
    (B : Module.Basis ι ℂ (jointSector (k+k) x y)) (s : System P ι) (h2 : ∀ p : P, p*p=1)
    (hc : ∀ J : Finset (Fin (k+k)), J.card=k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace x y (J : Set (Fin (k+k)))))
    (T : Module.End ℂ (jointSector (k+k) x y)) :
    IntrinsicJointPauliRay B s T ↔ PhysicalCentralizerJointRay x y T :=
  intrinsicJointPauliRay_iff_physicalCentralizer ⟨k,rfl⟩ (by omega) B s
    (fun _ _ hij t => physicalPair_rays_of_coordinate_k_blocks hk B s h2 hc hij t) T

theorem CommutesWithGlobals.conjTranspose {n : ℕ} {U : QubitMatrix n}
    (hU : CommutesWithGlobals U) : CommutesWithGlobals U.conjTranspose := by
  have hx := congrArg Matrix.conjTranspose hU.1.eq
  have hz := congrArg Matrix.conjTranspose hU.2.eq
  simp only [Matrix.conjTranspose_mul,globalPauli_hermitian] at hx hz
  exact ⟨hx.symm,hz.symm⟩

/-- At the recovered coordinate frame, an original local unitary
normalizing the intrinsic sector rays is physical Clifford whenever its
support leaves two spectators. -/
theorem clifford_of_coordinate_jointBlocks {k : ℕ} (hk : 3 ≤ k) {x y : Bit}
    (B : Module.Basis ι ℂ (jointSector (k+k) x y)) (s : System P ι) (h2 : ∀ p : P, p*p=1)
    (hc : ∀ J : Finset (Fin (k+k)), J.card=k →
      IsCoordinate (jointIntrinsicBasis B s) (jointBlockSpace x y (J : Set (Fin (k+k)))))
    (S : Finset (Fin (k+k))) {j l : Fin (k+k)} (hjl : j ≠ l) (hj : j ∉ S) (hl : l ∉ S)
    {U : QubitMatrix (k+k)} (hU : U ∈ localSpace (S : Set (Fin (k+k)))) (hu : IsUnitary U)
    (hg : CommutesWithGlobals U)
    (hN : ∀ T : Module.End ℂ (jointSector (k+k) x y), IntrinsicJointPauliRay B s T →
      IntrinsicJointPauliRay B s
        (jointRestriction x y U hg * T * jointRestriction x y U.conjTranspose hg.conjTranspose)) :
    IsCliffordUnitary U := by
  have hn : Even (k+k) := ⟨k,rfl⟩
  apply clifford_of_jointSector_physical_rays hn x y S hjl hj hl hU hu
  intro p hp
  have hRay : IntrinsicJointPauliRay B s (jointRestriction x y (pauli p) hp) :=
    (coordinate_blocks_identify_jointPauli hk B s h2 hc _).mpr
      ⟨p,hp,1,one_ne_zero,(one_smul ℂ _).symm⟩
  have hcU : CommutesWithGlobals (conjugate U (pauli p)) := (hg.mul hp).mul hg.conjTranspose
  have he : jointRestriction x y (conjugate U (pauli p)) hcU =
      jointRestriction x y U hg * jointRestriction x y (pauli p) hp *
        jointRestriction x y U.conjTranspose hg.conjTranspose := by
    unfold conjugate
    rw [jointRestriction_mul x y (hg.mul hp) hg.conjTranspose,jointRestriction_mul x y hg hp]
  have hR := hN _ hRay
  rw [← he] at hR
  obtain ⟨q,hq,c,hc₀,hrep⟩ := (coordinate_blocks_identify_jointPauli hk B s h2 hc _).mp hR
  rw [← jointRestriction_smul x y c hq] at hrep
  have hcomp := (jointRestriction_eq_iff_compressed_eq hn x y hcU (hq.smul c)).mp hrep
  exact ⟨q,c,hq,hc₀,by simpa only [jointCompressed,smul_mul_assoc] using hcomp⟩

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
