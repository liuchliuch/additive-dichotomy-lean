import AdditiveDichotomyRebuild.NativeDihedralMomentObstruction
import AdditiveDichotomyRebuild.NormalizedBulkScalarPrimes

/-! The extraspecial commutator pairing on a literal multiplicity action
yields a scalar on a physical invariant copy over the fixed original
number field. One prime set works at both dihedral widths. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open GateSemantics ProjectiveTower TensorSquareReduction TensorFrameReflection
open NativeUnaryBootstrapAssembly NativeFusionVisibility NativeWeilFusionCapacity
open NativeBulkMultiplicityRigidity FiniteTowerPreparation
open FiniteCharacterMultiplicity FixedNumberField FixedFieldLift
open Representation ScalarFieldDegreeBound ScalarCommutatorPrimeWitness
open PerfectProjectiveCentralizer SparseDegreeArithmetic BoundedScalarPrimes
open scoped MonoidAlgebra TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Pairing

variable {Γ M P : Type*} [Group Γ] [AddCommGroup M] [Module ℂ M] [CommGroup P]

def scalarEndUnits (M : Type*) [AddCommGroup M] [Module ℂ M] :
    ℂˣ →* (Module.End ℂ M)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ M)).toMonoidHom

theorem scalarEndUnits_central (z : ℂˣ) (A : (Module.End ℂ M)ˣ) :
    scalarEndUnits M z * A = A * scalarEndUnits M z := by
  apply Units.ext
  exact Algebra.commutes (z : ℂ) (A : Module.End ℂ M)

theorem scalarEndUnits_injective [Nontrivial M] :
    Function.Injective (scalarEndUnits M) := by
  intro z w h
  apply Units.ext
  exact (algebraMap ℂ (Module.End ℂ M)).injective
    (congrArg (fun u : (Module.End ℂ M)ˣ => (u : Module.End ℂ M)) h)

/-- The pairing belongs to an actual subgroup of the source acting on
the chosen multiplicity. A trivial label forces a scalar action. -/
structure SectorPairingData (η : Representation ℂ Γ M) (P : Type*) [CommGroup P] (p : ℕ) where
  nontrivial : Nontrivial P
  subgroup : Subgroup Γ
  labels : subgroup →* P
  surjective : Function.Surjective labels
  pairing : P →* (P →* ℂˣ)
  nondegenerate : ∀ x, (∀ y, pairing x y = 1) → x = 1
  exponent : ∀ x : P, x ^ p = 1
  scalarKernel : ∀ a : subgroup, labels a = 1 →
    NativeWeilFusionCapacity.projectivize η a.val = 1
  commutator : ∀ a b : subgroup,
    groupCommutator (η.toHomUnits a.val) (η.toHomUnits b.val) =
      Units.map (algebraMap ℂ (Module.End ℂ M)).toMonoidHom (pairing (labels a) (labels b))

/-- A nontrivial pairing provides a genuine source commutator with a
primitive scalar action. Its source belongs to the same width group. -/
theorem SectorPairingData.exists_primitive_scalar [Nontrivial M]
    {η : Representation ℂ Γ M} {p : ℕ} (D : SectorPairingData η P p) (hp : p.Prime) :
    ∃ z : ℂˣ, IsPrimitiveRoot (z : ℂ) p ∧ ∃ a : Γ, η a = (z : ℂ) • 1 := by
  let : Nontrivial P := D.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  have h : ¬ ∀ y, D.pairing x y = 1 := fun hall => hx (D.nondegenerate x hall)
  obtain ⟨y, hy⟩ := not_forall.mp h
  obtain ⟨a, ha⟩ := D.surjective x
  obtain ⟨b, hb⟩ := D.surjective y
  let A := η.toHomUnits a.val
  let B := η.toHomUnits b.val
  let z := D.pairing x y
  have hcomm : groupCommutator A B = scalarEndUnits M z := by
    simpa only [A, B, scalarEndUnits, z, ha, hb] using D.commutator a b
  have hne : groupCommutator A B ≠ 1 := by
    intro he
    apply hy
    change z = 1
    apply scalarEndUnits_injective (M := M)
    rw [map_one, ← hcomm, he]
  have htriv : D.labels (a ^ p) = 1 := by
    rw [map_pow, D.exponent]
  have hpower := D.scalarKernel (a ^ p) htriv
  change QuotientGroup.mk' (multiplicityScalars M) (η.toHomUnits (a.val ^ p)) = 1 at hpower
  rw [map_pow] at hpower
  change QuotientGroup.mk' (multiplicityScalars M) (A ^ p) = 1 at hpower
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp hpower
  have hpcomm : A ^ p * B = B * A ^ p := by
    change scalarEndUnits M w = A ^ p at hw
    rw [← hw]
    exact scalarEndUnits_central w B
  have hroot : IsPrimitiveRoot (z : ℂ) p :=
    IsPrimitiveRoot.coe_units_iff.mpr
      (primitive_scalar_of_projective_commutator (scalarEndUnits M)
        scalarEndUnits_injective scalarEndUnits_central A B z hp hcomm hne hpcomm)
  refine ⟨z, hroot, groupCommutator a.val b.val, ?_⟩
  have he : η.toHomUnits (groupCommutator a.val b.val) = scalarEndUnits M z := by
    simpa only [groupCommutator, map_mul, map_inv, A, B] using hcomm
  have hval := congrArg (fun u : (Module.End ℂ M)ˣ => (u : Module.End ℂ M)) he
  change η (groupCommutator a.val b.val) = algebraMap ℂ (Module.End ℂ M) (z : ℂ) at hval
  simpa only [Algebra.algebraMap_eq_smul_one] using hval

end Pairing

section Physical

variable (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
variable (hm : ¬ SatisfiesMonomialCondition G)

private abbrev G' := preparedLibrary G
private abbrev hf' := preparedFinite G hf
private abbrev hm' := preparedNonmonomial G hm
private abbrev he' := preparedLibrary_hasExactUnaryCharacters G
private abbrev L := characterLift (G' G) (hf' G hf) (hm' G hm)
private abbrev gauge (n : ℕ) := physicalRepresentation (L G hf hm) n
private abbrev τ (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) (i : Fin 3) :=
  nativeDihedralGaugeType (G' G) (hf' G hf) (hm' G hm) (he' G) e i

/-- The literal multiplicity action, before choice of a basis in its
physical copy. -/
abbrev preparedDihedralLocalAction (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm)
    (n : ℕ) (i : Fin 3) :=
  multiplicityAction (commutingAction (physicalWidthAction (G' G) n)
    (physicalWidthAction_commutes (G' G) (hf' G hf) (hm' G hm) (he' G) n))
    (τ G hf hm e i)

private abbrev pairedMultiplicitySpace
    (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) (k : ℕ) (i : Fin 3) :=
  IntertwiningMap (τ G hf hm e i) ((gauge G hf hm k).tprod (gauge G hf hm k))

/-- The literal paired multiplicity action at width k+k. -/
abbrev preparedDihedralPairedAction (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm)
    (k : ℕ) (i : Fin 3) : Representation ℂ (widthGroup (G' G) (k + k))
      (pairedMultiplicitySpace G hf hm e k i) :=
  multiplicityAction (commutingAction (physicalWidthActionTensor (G' G) k)
    (physicalWidthActionTensor_commutes (G' G) (hf' G hf) (hm' G hm) (he' G) k))
    (τ G hf hm e i)

/-- The field is the fixed field used in preparing the original tower.
The dimensions of both dihedral sequences occupy at least one sixth
of the physical coordinate space. -/
def preparedDihedralPrimeCandidates : Finset ℕ :=
  scalarPrimeCandidates
    (Module.finrank ℚ (normalizedCoefficientField (tensorSquareLibrary G)) : ℚ) (1 / 3)

theorem preparedDihedralPrimeCandidates_prime :
    ∀ p ∈ preparedDihedralPrimeCandidates G, p.Prime :=
  scalarPrimeCandidates_prime _ _

private theorem prepared_multiplicity_size
    (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) {n : ℕ} (hn : 0 < n) (hnEven : Even n)
    (i : Fin 3) :
    2 ^ n ≤ 6 * Module.finrank ℂ (multiplicitySpace (τ G hf hm e i) n) := by
  obtain ⟨h0, h1, h2⟩ := dihedral_multiplicity_numerators
    (nativeDihedralProjectiveEquiv (G' G) (hf' G hf) (hm' G hm) (he' G) e)
    (fun a => a.property.1) hn hnEven
  have hpow : 2 ≤ 2 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ n by omega)
  fin_cases i
  · change 2 ^ n ≤ 6 * Module.finrank ℂ (multiplicitySpace (τ G hf hm e 0) n)
    rw [h0]
    omega
  · change 2 ^ n ≤ 6 * Module.finrank ℂ (multiplicitySpace (τ G hf hm e 1) n)
    rw [h1]
    omega
  · have h2' : 6 * Module.finrank ℂ (multiplicitySpace (τ G hf hm e 2) n) + 2 = 2 * 2 ^ n := h2
    change 2 ^ n ≤ 6 * Module.finrank ℂ (multiplicitySpace (τ G hf hm e 2) n)
    omega

/-- A primitive scalar on the literal local multiplicity bounds its prime
using the original fixed field. -/
theorem preparedDihedralLocalPrime_mem_of_scalar (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm)
    {n : ℕ} (hn : 0 < n) (hnEven : Even n) (i : Fin 3)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (hscalar : ∃ a : widthGroup (G' G) n, preparedDihedralLocalAction G hf hm e n i a = z • 1) :
    p ∈ preparedDihedralPrimeCandidates G := by
  let σ := gauge G hf hm n
  let υ := τ G hf hm e i
  let E := normalizedCoefficientField (tensorSquareLibrary G)
  let Δ := normalizedFieldWidthGroup (tensorSquareLibrary G) n
  let : Finite Δ := normalizedFieldWidthGroup_finite _ _
    ((TensorProjectiveReflection.allWidthsProjectivelyFinite_tensorSquareLibrary_iff G).mpr hf n)
  let : υ.IsIrreducible := dihedralGaugeType_irreducible
    (nativeDihedralProjectiveEquiv (G' G) (hf' G hf) (hm' G hm) (he' G) e) i
  let : Nontrivial (dihedralType i).V :=
    IsSimpleModule.nontrivial ℂ[D3Perm] (dihedralType i).ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : (dihedralType i).V)
  let ev := MultiplicityDeficitBounds.evaluation υ σ v
  let W := LinearMap.range ev
  have hd : Module.finrank ℂ W = Module.finrank ℂ (multiplicitySpace υ n) :=
    LinearMap.finrank_range_of_inj (MultiplicityDeficitBounds.evaluation_injective υ σ hv)
  have hlarge_nat : 2 ^ n ≤ 6 * Module.finrank ℂ W := by
    rw [hd]
    exact prepared_multiplicity_size G hf hm e hn hnEven i
  have hpos : 0 < Module.finrank ℂ W := by
    have hpow : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
    omega
  obtain ⟨a, ha⟩ := hscalar
  let aF : Δ := (FixedNumberField.widthRepresentation (G' G) n).rangeRestrict a
  have hE : FixedNumberField.extendUnitHom E n aF.val = a.val :=
    FixedNumberField.extendUnit_widthRepresentation (G' G) n a
  have hscalarF : ∀ w : W,
      ((((aF : Matrix.GeneralLinearGroup (Bits n) E) : Matrix (Bits n) (Bits n) E).map
        (algebraMap E ℂ)).mulVecLin) (w : State n) = z • (w : State n) := by
    intro w
    obtain ⟨f, hfval⟩ := w.property
    have hh := congrArg (fun A : Module.End ℂ (multiplicitySpace υ n) => A f v) ha
    change physicalWidthAction (G' G) n a (f v) = z • f v at hh
    have hmats : (((aF : Matrix.GeneralLinearGroup (Bits n) E) : Matrix (Bits n) (Bits n) E).map
        (algebraMap E ℂ)) = (a.val : QubitMatrix n) :=
      congrArg (fun u : AmbientGroup n => (u : QubitMatrix n)) hE
    rw [hmats, ← hfval]
    exact hh
  have hb := scalar_prime_bound_of_primitive_witness Δ W hp hz hpos ⟨aF, hscalarF⟩
  have hlarge : ((1 / 3 : ℚ) / 2) * (Fintype.card (Bits n) : ℚ) ≤
      (Module.finrank ℂ W : ℚ) := by
    have hcast : (2 : ℚ) ^ n ≤ 6 * (Module.finrank ℂ W : ℚ) := by exact_mod_cast hlarge_nat
    simp only [Bits, Bit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  apply (mem_scalarPrimeCandidates _ _ _).mpr
  refine ⟨hp, prime_bound_of_dimension_ratio hp.one_lt.le ?_ ?_
    (by norm_num : 0 < (1 / 3 : ℚ)) hlarge hb⟩
  · exact_mod_cast (Fintype.card_pos (α := Bits n))
  · exact_mod_cast hpos

/-- The prime supplied by the actual extraspecial pairing of any local
dihedral sector is in the fixed finite candidate set. -/
theorem localPairing_prime_mem_preparedDihedralCandidates
    (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) {n : ℕ} (hn : 0 < n) (hnEven : Even n)
    (i : Fin 3) {P : Type*} [CommGroup P] {p : ℕ} (hp : p.Prime)
    (D : SectorPairingData (preparedDihedralLocalAction G hf hm e n i) P p) :
    p ∈ preparedDihedralPrimeCandidates G := by
  have hd := prepared_multiplicity_size G hf hm e hn hnEven i
  have hpos : 0 < Module.finrank ℂ (multiplicitySpace (τ G hf hm e i) n) := by
    have hpow : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
    omega
  let : Nontrivial (multiplicitySpace (τ G hf hm e i) n) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z, hz, a, ha⟩ := D.exists_primitive_scalar hp
  exact preparedDihedralLocalPrime_mem_of_scalar G hf hm e hn hnEven i hp hz ⟨a, ha⟩

/-- The same field and same candidate set apply to the actual paired
action at width k+k. -/
theorem pairedPairing_prime_mem_preparedDihedralCandidates
    (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) {k : ℕ} (hk : 0 < k)
    (i : Fin 3) {P : Type*} [CommGroup P] {p : ℕ} (hp : p.Prime)
    (D : SectorPairingData (Γ := widthGroup (G' G) (k + k))
      (M := pairedMultiplicitySpace G hf hm e k i) (preparedDihedralPairedAction G hf hm e k i) P p) :
    p ∈ preparedDihedralPrimeCandidates G := by
  let E := pairedMultiplicityEquiv (G' G) (hf' G hf) (hm' G hm) (he' G) (τ G hf hm e i) k
  have heven : Even (k + k) := ⟨k, rfl⟩
  have hn : 0 < k + k := by omega
  have hd := prepared_multiplicity_size G hf hm e hn heven i
  have hpos : 0 < Module.finrank ℂ (multiplicitySpace (τ G hf hm e i) (k + k)) := by
    have hpow : 0 < (2 : ℕ) ^ (k + k) := pow_pos (by decide) _
    omega
  let : Nontrivial (multiplicitySpace (τ G hf hm e i) (k + k)) :=
    Module.nontrivial_of_finrank_pos hpos
  let := E.toLinearEquiv.symm.injective.nontrivial
  obtain ⟨z, hz, a, ha⟩ := D.exists_primitive_scalar hp
  apply preparedDihedralLocalPrime_mem_of_scalar G hf hm e hn heven i hp hz
  refine ⟨a, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := E.toLinearEquiv.surjective y
  have he := congrArg (fun T => T x) (E.toIntertwiningMap.isIntertwining' a)
  change E (preparedDihedralPairedAction G hf hm e k i a x) =
    preparedDihedralLocalAction G hf hm e (k + k) i a (E x) at he
  rw [ha] at he
  change preparedDihedralLocalAction G hf hm e (k + k) i a (E x) = (z : ℂ) • E x
  simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using he.symm


section Classification

variable {F : Type} [Field F]

/-- The numerical alternatives with the extraspecial branch expressed
using its actual pairing on the original source action. -/
def DihedralSectorAlternativesWithPairing {Γ M : Type} [Group Γ]
    [AddCommGroup M] [Module ℂ M] (F : Type) [Field F]
    (η : Representation ℂ Γ M) (bound d : ℝ) : Prop :=
  DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize η) ∅ bound d ∨
    ∃ p : ℕ, p.Prime ∧ ∃ a : ℕ, d = (p : ℝ) ^ a ∧
      ∃ (P : Type) (_ : CommGroup P), Nonempty (SectorPairingData η P p)

private theorem DihedralSectorAlternativesWithPairing.toBounded
    {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
    {η : Representation ℂ Γ M} {bound d : ℝ} {primes : Finset ℕ}
    (h : DihedralSectorAlternativesWithPairing F η bound d)
    (hC : ∀ {P : Type} [CommGroup P] {p : ℕ}, p.Prime → SectorPairingData η P p → p ∈ primes) :
    DihedralSectorAlternatives F (NativeWeilFusionCapacity.projectivize η) primes bound d := by
  rcases h with h | ⟨p, hp, a, hd, P, hP, ⟨D⟩⟩
  · rcases h with h | ⟨p, hp, _⟩ | h | h | h
    · exact Or.inl h
    · exact (Finset.notMem_empty p hp).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · let : CommGroup P := hP
    exact Or.inr (Or.inl ⟨p, hC hp D, a, hd⟩)

/-- The classification needs to provide actual pairing data when an
extraspecial branch occurs. The finite prime set follows from the source. -/
structure PreparedDihedralClassificationWithPairing (F : Type) [Field F]
    (e : UnarySymmetryGroups.K (G' G) ≃* D3Perm) (bound : ℝ) (cutoff : ℕ) : Prop where
  localAlternatives : ∀ n ≥ cutoff, n % 6 = 4 →
    letI : Finite (widthGroup (G' G) n) := prepared_widthGroup_finite G hf n
    letI : Fintype (widthGroup (G' G) n) := Fintype.ofFinite _
    ∀ i : Fin 3,
      SectorFourthMoments (M := multiplicitySpace (τ G hf hm e i) n)
        (preparedDihedralLocalAction G hf hm e n i) →
      DihedralSectorAlternativesWithPairing F (M := multiplicitySpace (τ G hf hm e i) n)
        (preparedDihedralLocalAction G hf hm e n i) bound
        (Module.finrank ℂ (multiplicitySpace (τ G hf hm e i) n) : ℝ)
  ambientAlternative : ∀ k ≥ cutoff, k % 6 = 4 →
    letI : Finite (widthGroup (G' G) (k + k)) := prepared_widthGroup_finite G hf (k + k)
    letI : Fintype (widthGroup (G' G) (k + k)) := Fintype.ofFinite _
    SectorFourthMoments (P := widthGroup (G' G) (k + k))
      (M := pairedMultiplicitySpace G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0) →
    DihedralSectorAlternativesWithPairing F (Γ := widthGroup (G' G) (k + k))
      (M := pairedMultiplicitySpace G hf hm e k 0) (preparedDihedralPairedAction G hf hm e k 0) bound
      (Module.finrank ℂ (pairedMultiplicitySpace G hf hm e k 0) : ℝ)

/-- The branch contradicts the classification on the actual moment
actions. There is no upper bound on extraspecial primes in the input. -/
theorem no_native_dihedral_of_moment_classification_with_pairing [Finite F] [CharP F 2]
    (hp : ¬ SatisfiesProductCondition G) (hr : HomogeneousRayReflection.homogeneousRaySet G = ∅)
    (hF : Nat.card F = 4) (e : UnarySymmetryGroups.H G ≃* D3Perm) (bound : ℝ) (cutoff : ℕ)
    (hc : PreparedDihedralClassificationWithPairing G hf hm F (preparedDihedralEquiv G e)
      bound cutoff) : False := by
  apply no_native_dihedral_of_moment_classification G hf hm hp hr hF e
    (preparedDihedralPrimeCandidates G) (preparedDihedralPrimeCandidates_prime G) bound cutoff
  constructor
  · intro n hn hn6 i hM
    have hnpos : 0 < n := by omega
    have hEven : Even n := ⟨n / 2, by omega⟩
    exact (hc.localAlternatives n hn hn6 i hM).toBounded
      (fun pPrime D => localPairing_prime_mem_preparedDihedralCandidates G hf hm
        (preparedDihedralEquiv G e) hnpos hEven i pPrime D)
  · intro k hk hk6 hM
    have hkpos : 0 < k := by omega
    exact (hc.ambientAlternative k hk hk6 hM).toBounded
      (fun pPrime D => pairedPairing_prime_mem_preparedDihedralCandidates G hf hm
        (preparedDihedralEquiv G e) hkpos 0 pPrime D)

end Classification

end Physical

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
