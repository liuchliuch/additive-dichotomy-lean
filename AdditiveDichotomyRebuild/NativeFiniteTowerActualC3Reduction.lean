import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicCubicFrame
import AdditiveDichotomyRebuild.FiniteTowerPreparation
import AdditiveDichotomyRebuild.NativeCyclicWeilChargeCRT
import AdditiveDichotomyRebuild.NativeCyclicWeilOrdinaryMatching
import AdditiveDichotomyRebuild.SparseDensityLimits
import AdditiveDichotomyRebuild.NativeFrameSymmetryReflection

/-! Actual cyclic sectors at two simultaneous good widths give the
canonical block algebras and the Clifford predicate on the original gates. -/
namespace AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction

open GateSemantics ProjectiveTower CommonUnaryFrame UnaryCharacterExactification UnarySymmetryGroups
open HomogeneousRayReflection FiniteTowerPreparation TensorSquareReduction
open NativeFrameTowerTransport NativeFrameSymmetryReflection NativeFiniteUnaryAlgebraicCubicFrame
open NativeBulkMultiplicityRigidity TensorFrameReflection
open NativeUnaryBootstrapAssembly
open NativeCyclicChargeNormalizer NativeCanonicalWeilCenter NativeCanonicalWeilTrace
open NativeCanonicalWeilTypes NativeCanonicalWeilOrbits NativeCanonicalPauliFrame
open NativeExtraspecialOperatorBasis NativePauliNormalizerTrace NativePhaseReflection
open FiniteMomentCommutant Representation
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open SparseWidthSeparation SparseDensityLimits
open scoped Matrix MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The actual graph subgroup in the original width group and the
projective representation identities on its three literal charges. -/
structure CubicGraphWeilMatch (G : GateLibrary) (n : ℕ) (a : ℂ)
    (ρ : StandardSU F n →* AmbientGroup n)
    (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g)) where
  derivedIndex : ℕ
  action : StandardSU F n →* AmbientGroup n
  range_eq : action.range = (derivedSeries (widthGroup G n) derivedIndex).map (widthGroup G n).subtype
  projectiveCharges : ∀ (hA : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)
    (action g)) (i : Fin 3),
    let ζ := a^(i:ℕ)
    let D := (collectiveOperator canonicalCubicUnary n).eigenspace ζ
    ∃ E : D ≃ₗ[ℂ] D, ∀ g : StandardSU F n, ∃ c : ℂˣ,
      ∀ x : D, E (actualCubicChargeAction action hA ζ g x) =
        (c:ℂ) • actualCubicChargeAction ρ hρ ζ g (E x)

/-- At good even widths divisible by three, recognition is stated on
an already constructed canonical model and the actual derived image. -/
def CubicGraphWeilRecognition (G : GateLibrary) (hF : Nat.card F = 4) (a : ℂ) : Prop :=
  ∃ (B : Set ℕ) (cutoff : ℕ), HasNaturalDensityZero B ∧
    ∀ (n : ℕ), cutoff ≤ n → Even n → 3 ∣ n → n ∉ B →
      ∀ (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
        (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
        (ρ : StandardSU F n →* AmbientGroup n),
        FiniteMomentCommutant.IsUnitary ρ →
        (∀ g, RealizesAction (standardSystem n) (ρ g)
          (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) →
        ∀ (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g)),
          Nonempty (CubicGraphWeilMatch G n a ρ hρ)

private theorem library_commutes_of_cubic_mem (G : GateLibrary)
    (h : projectivize (ofFrame canonicalCubicFrame) ∈ K G) :
    ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)) := by
  intro g
  have he := (frame_mem_K_iff G canonicalCubicFrame).mp h g
  change G.matrix g * tensorPower canonicalCubicUnary (G.arity g) * (G.matrix g).conjTranspose =
    (1:ℂ) • tensorPower canonicalCubicUnary (G.arity g) at he
  rw [one_smul] at he
  have hh := congrArg (fun T : QubitMatrix (G.arity g) => T * G.matrix g) he
  change (_ * (G.matrix g).conjTranspose) * G.matrix g = _ at hh
  rw [mul_assoc,(G.unitary g).1,mul_one] at hh
  exact hh

private theorem mem_width_of_graph {G : GateLibrary} {n : ℕ} {a : ℂ}
    {ρ : StandardSU F n →* AmbientGroup n} {hρ}
    (matchCore : CubicGraphWeilMatch G n a ρ hρ) (g : StandardSU F n) :
    matchCore.action g ∈ widthGroup G n := by
  have h : matchCore.action g ∈ matchCore.action.range := ⟨g,rfl⟩
  rw [matchCore.range_eq] at h
  obtain ⟨u,_,hu⟩ := h
  rw [←hu]
  exact u.property

private theorem graph_exact_intertwiner {G : GateLibrary} {n : ℕ} {a : ℂ}
    (hF : Nat.card F = 4) (hn : 4 ≤ n) (ha : IsPrimitiveRoot a 3)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    {ρ : StandardSU F n →* AmbientGroup n} {hρ}
    (matchCore : CubicGraphWeilMatch G n a ρ hρ) :
    ∃ A : AmbientGroup n, Commute A (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) ∧
      ∀ g, A * matchCore.action g = ρ g * A := by
  letI := standardSU_isPerfect hF hn
  have hσQ (g : StandardSU F n) :
      Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (matchCore.action g) :=
    (native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary canonicalCubicUnary_unitary
      symmetry ⟨matchCore.action g,mem_width_of_graph matchCore g⟩).symm
  exact exists_ordinary_cubic_physical_intertwiner_of_projective_charges matchCore.action ρ hσQ hρ
    a ha (matchCore.projectiveCharges hσQ)

private def representation_equiv_of_matrix_intertwiner {Γ : Type} [Group Γ] {n : ℕ}
    (σ ρ : Γ →* AmbientGroup n) (A : AmbientGroup n) (hA : ∀ g, A * σ g = ρ g * A) :
    Representation.Equiv (matrixRepresentation σ) (matrixRepresentation ρ) :=
  Representation.Equiv.mk (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (fun g => by
    let M := Matrix.toLinAlgEquiv' (R := ℂ) (n := Bits n)
    change M A.val * M (σ g).val = M (ρ g).val * M A.val
    rw [← map_mul,← map_mul]
    exact congrArg (fun u : AmbientGroup n => M u.val) (hA g))

private def intertwiner_end_equiv {Γ : Type} [Group Γ] {n : ℕ}
    {σ ρ : Representation ℂ Γ (State n)} (e : Representation.Equiv σ ρ) :
    IntertwiningMap σ σ ≃ₗ[ℂ] IntertwiningMap ρ ρ where
  toFun f := e.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  invFun f := e.symm.toIntertwiningMap.comp (f.comp e.toIntertwiningMap)
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f h := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact map_add e _ _
  map_smul' a f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact map_smul e _ _

private theorem commutant_dim_of_matrix_intertwiner {Γ : Type} [Group Γ] {n : ℕ}
    {σ ρ : Γ →* AmbientGroup n} (A : AmbientGroup n) (hA : ∀ g, A * σ g = ρ g * A) :
    Module.finrank ℂ (commutant (matrixRepresentation σ)) =
      Module.finrank ℂ (commutant (matrixRepresentation ρ)) := by
  let S := matrixRepresentation σ
  let T := matrixRepresentation ρ
  let E := representation_equiv_of_matrix_intertwiner σ ρ A hA
  change Module.finrank ℂ (S.linHom S).invariants = Module.finrank ℂ (T.linHom T).invariants
  rw [(invariantsEquivIntertwiningMap S S).finrank_eq,
    (intertwiner_end_equiv E).finrank_eq,(invariantsEquivIntertwiningMap T T).finrank_eq]

private theorem physical_core_of_graph_match {G : GateLibrary} {n : ℕ} {a : ℂ}
    (hF : Nat.card F = 4) (hn : 8 ≤ n) (h₃ : 3 ∣ n) (ha : IsPrimitiveRoot a 3)
    (w : Fˣ) (hw : w ≠ 1) (R : GL (Fin n) F)
    (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    (ρ : StandardSU F n →* AmbientGroup n) (hU : FiniteMomentCommutant.IsUnitary ρ)
    (hAct : ∀ g, RealizesAction (standardSystem n) (ρ g)
      (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g))
    (hQ : ∀ g, Commute (project (ρ g))
      (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary)))
    (hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g))
    (matchCore : CubicGraphWeilMatch G n a ρ hρ) :
    ∃ base : CyclicWeilCore F n canonicalCubicUnary,
      (∀ g, base.action g ∈ widthGroup G n) ∧
      project (base.action (cubicScalarSU hF h₃ w)) =
        project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) := by
  obtain ⟨A,hAQ,hA⟩ := graph_exact_intertwiner hF (by omega : 4 ≤ n) ha symmetry matchCore
  obtain ⟨C,hC,hz⟩ := canonical_WeilCore_and_projective_center hF (by omega : 3 ≤ n) h₃ w hw R hR
    ρ hU hAct hQ
  let σ := matchCore.action
  have hPhysical (g : StandardSU F n) : Commute (tensorPower canonicalCubicUnary n) (matrixValue σ g) := by
    have h := native_collective_symmetry_commutes_widthGroup G canonicalCubicUnary
      canonicalCubicUnary_unitary symmetry ⟨σ g,mem_width_of_graph matchCore g⟩
    exact congrArg Units.val h.symm.eq
  have hDim : Module.finrank ℂ (commutant (matrixRepresentation σ)) = 3 := by
    rw [commutant_dim_of_matrix_intertwiner A hA,← hC]
    exact C.commutantDim
  let base : CyclicWeilCore F n canonicalCubicUnary := ⟨σ,hPhysical,hDim⟩
  refine ⟨base,mem_width_of_graph matchCore,?_⟩
  let z := cubicScalarSU hF h₃ w
  have he := congrArg project (hA z)
  rw [map_mul,map_mul,hz,← (hAQ.map project).eq] at he
  exact mul_left_cancel he

private theorem exists_simultaneous_cubic_widths (B : Set ℕ) (hB : HasNaturalDensityZero B) (R : ℕ) :
    ∃ k, R ≤ k ∧ 6 ∣ k ∧ k ∉ B ∧ (k+k) ∉ B ∧ ((k+k)+(k+k)) ∉ B := by
  let a : Fin 3 → ℕ := ![6,12,24]
  have ha (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 < a i := by
    fin_cases i <;> decide
  obtain ⟨j,hj,hs⟩ := exists_simultaneous_good_of_densityZero
    (Finset.univ : Finset (Fin 3)) (fun _ => B) a (fun _ => 0) ha (fun _ _ => hB) R
  refine ⟨6*j,by omega,⟨j,rfl⟩,?_,?_,?_⟩
  · simpa [a] using hs 0 (Finset.mem_univ 0)
  · have he : 6*j+6*j = 12*j := by omega
    simpa [a,he] using hs 1 (Finset.mem_univ 1)
  · have he : (6*j+6*j)+(6*j+6*j) = 24*j := by omega
    simpa [a,he] using hs 2 (Finset.mem_univ 2)

/-- The source-library symmetries and the density-zero selection give
an actual smaller-width block and a doubled-width global intertwiner. -/
theorem clifford_of_physical_cubic_graph_recognition
    (hF : Nat.card F = 4) (G : GateLibrary) (a : ℂ) (ha : a ≠ 0) (ha₃ : IsPrimitiveRoot a 3)
    (V : UnaryFrame) (hV : unaryConj V canonicalCubicUnary = unaryCharge a a)
    (symmetry : ∀ g, Commute (G.matrix g) (tensorPower canonicalCubicUnary (G.arity g)))
    (recognize : CubicGraphWeilRecognition G hF a) : SatisfiesCliffordCondition G := by
  classical
  obtain ⟨B,cutoff,hB,hGood⟩ := recognize
  let C := max cutoff (max 8 (G.maxArity + 1))
  obtain ⟨k,hkC,hk6,hkB,hkkB,_⟩ := exists_simultaneous_cubic_widths B hB C
  have hk₀ : 8 ≤ k := by dsimp [C] at hkC; omega
  have hkCut : cutoff ≤ k := by dsimp [C] at hkC; omega
  have hke : Even k := by obtain ⟨j,hj⟩ := hk6; exact ⟨3*j,by omega⟩
  have hk₃ : 3 ∣ k := dvd_trans (by decide : 3 ∣ 6) hk6
  have hwidth (g : Fin G.size) : G.arity g < k+k := by
    have hg : G.arity g ≤ G.maxArity := by
      unfold GateLibrary.maxArity
      exact Finset.le_sup (Finset.mem_univ g)
    dsimp [C] at hkC
    omega
  letI : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units,hF]; decide)
  obtain ⟨w,hw⟩ := exists_ne (1 : Fˣ)
  have models (n : ℕ) (hCut : cutoff ≤ n) (hn : 8 ≤ n) (he : Even n) (hd : 3 ∣ n) (hnb : n ∉ B) :
      ∃ (R : GL (Fin n) F) (hR : conjTr (unitaryInvolution F 2 1) R.val * R.val = antidiag n)
        (ρ : StandardSU F n →* AmbientGroup n),
        FiniteMomentCommutant.IsUnitary ρ ∧
        (∀ g, RealizesAction (standardSystem n) (ρ g)
          (canonicalWeilBinaryAction hF w hw (conjEquiv R hR) g)) ∧
        (∀ g, Commute (project (ρ g))
          (project (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary))) ∧
        ∃ hρ : ∀ g, Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g),
          Nonempty (CubicGraphWeilMatch G n a ρ hρ) := by
    obtain ⟨R,hR⟩ := exists_wittMatrix (p:=2) (f:=1) hF n
    obtain ⟨ρ,hU,hAct,hQ⟩ := exists_canonical_cubic_Weil_representation hF he hn w hw (conjEquiv R hR)
    have hExact (g : StandardSU F n) :
        Commute (collectiveUnit canonicalCubicUnary n canonicalCubicUnary_unitary) (ρ g) :=
      (commute_of_projective_commute _ _ (hQ g)
        (collectiveMatrix_trace_ne_zero canonicalCubicUnary n canonicalCubicUnary_trace)).symm
    exact ⟨R,hR,ρ,hU,hAct,hQ,hExact,hGood n hCut he hd hnb w hw R hR ρ hU hAct hExact⟩
  obtain ⟨R₀,hR₀,ρ₀,hU₀,hAct₀,hQ₀,hExact₀,⟨baseMatch⟩⟩ := models k hkCut hk₀ hke hk₃ hkB
  obtain ⟨base,hBase,hz⟩ := physical_core_of_graph_match hF hk₀ hk₃ ha₃ w hw R₀ hR₀ symmetry
    ρ₀ hU₀ hAct₀ hQ₀ hExact₀ baseMatch
  obtain ⟨R,hR,ρ,hU,hAct,_,hExact,⟨globalMatch⟩⟩ :=
    models (k+k) (by omega) (by omega) ⟨k,rfl⟩ (dvd_add hk₃ hk₃) hkkB
  obtain ⟨A,hAQ,hA⟩ := graph_exact_intertwiner hF (by omega) ha₃ symmetry globalMatch
  exact cyclicClifford_of_ordinary_cubic_intertwiner hF G hk₀ hke hk₃ hwidth V a a ha ha₃ hV
    w hw R hR globalMatch.action ρ hU hAct globalMatch.derivedIndex globalMatch.range_eq
    A hAQ hA w hw base hBase hz symmetry

/-- The cubic graph and Weil recognition hypothesis for a finite tower in the chosen frame. -/
abbrev CubicGraphWeilSupplier (hF : Nat.card F = 4) : Prop :=
  ∀ (J : GateLibrary), AllWidthsProjectivelyFinite J → (∀ n, Finite (widthGroup J n)) →
    ¬ SatisfiesProductCondition J → ¬ SatisfiesMonomialCondition J →
    HasExactUnaryCharacters J → homogeneousRaySet J = ∅ →
    H J = Subgroup.closure ({projectivize (ofFrame canonicalCubicFrame)} : Set PU2) →
    (∀ g, Commute (J.matrix g) (tensorPower canonicalCubicUnary (J.arity g))) →
    ∀ a, IsPrimitiveRoot a 3 → CubicGraphWeilRecognition J hF a

/-- Frame and descend the original cyclic finite tower using the graph
and the Weil charge identifications in its literal physical sectors. -/
theorem clifford_of_actual_residual_c3
    (hF : Nat.card F = 4) (remaining : CubicGraphWeilSupplier hF)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G) (hOrd : ∀ n, Finite (widthGroup G n))
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (he : HasExactUnaryCharacters G) (hno : homogeneousRaySet G = ∅)
    (e : K G ≃* Multiplicative (ZMod 3)) : SatisfiesCliffordCondition G := by
  obtain ⟨W,hW,hMap⟩ := exists_algebraic_physical_frame_of_residual_c3 G hf hm he e
  let J := frameLibrary G W hW
  have hfJ : AllWidthsProjectivelyFinite J := frameLibrary_allWidthsProjectivelyFinite hW hf
  have hOrdJ (n : ℕ) : Finite (widthGroup J n) := by
    change Finite (widthGroup (frameLibrary G W hW) n)
    rw [frameLibrary_widthGroup]
    letI : Finite (widthGroup G n) := hOrd n
    let f := frameConjugation W n
    let q : widthGroup G n → (widthGroup G n).map f := fun x => ⟨f x,⟨x,x.property,rfl⟩⟩
    apply Finite.of_surjective q
    rintro ⟨y,x,hx,hxy⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have hpJ : ¬ SatisfiesProductCondition J := fun h => hp (product_of_frameLibrary G W hW h)
  have hmJ : ¬ SatisfiesMonomialCondition J := fun h => hm (monomial_of_frameLibrary G W hW h)
  have heJ : HasExactUnaryCharacters J := hasExactUnaryCharacters_frameLibrary G W hW he
  have hnoJ : homogeneousRaySet J = ∅ := homogeneousRaySet_frameLibrary_eq_empty G W hW hno
  have hH : H J = Subgroup.closure ({projectivize (ofFrame canonicalCubicFrame)} : Set PU2) := by
    change H (frameLibrary G W hW) = _
    rw [H_frameLibrary,H_eq_K_of_exact he]
    exact hMap
  have hQ : projectivize (ofFrame canonicalCubicFrame) ∈ K J := by
    rw [← H_eq_K_of_exact heJ,hH]
    exact Subgroup.subset_closure (Set.mem_singleton _)
  have hsym := library_commutes_of_cubic_mem J hQ
  obtain ⟨V,a,ha,hprim,hV⟩ := exists_canonicalCubic_charge_frame
  exact clifford_of_frameLibrary G W hW (clifford_of_physical_cubic_graph_recognition hF J a ha hprim V hV
    hsym (remaining J hfJ hOrdJ hpJ hmJ heJ hnoJ hH hsym a hprim))

/-- The cyclic callback on the prepared library follows from original
projective finiteness and the graph and Weil identities in the actual frame. -/
theorem prepared_clifford_of_actual_residual_c3
    (hF : Nat.card F = 4) (remaining : CubicGraphWeilSupplier hF)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 3)) : SatisfiesCliffordCondition (preparedLibrary G) := by
  let J := preparedLibrary G
  have hpJ : ¬ SatisfiesProductCondition J := by
    intro h
    exact hp ((TensorProductReflection.satisfiesProductCondition_tensorSquareLibrary_iff G).mp
      ((satisfiesProductCondition_normalizedLibrary_iff _).mp h))
  have hnoJ : homogeneousRaySet J = ∅ := (homogeneousRaySet_preparedLibrary G).trans hno
  exact clifford_of_actual_residual_c3 hF remaining J (preparedFinite G hf)
    (prepared_widthGroup_finite G hf) hpJ (preparedNonmonomial G hm)
    (preparedLibrary_hasExactUnaryCharacters G) hnoJ e

/-- Reflect the prepared cyclic conclusion through determinant phases
and disjoint tensor-square preparation. -/
theorem original_clifford_of_prepared_residual_c3
    (hF : Nat.card F = 4) (remaining : CubicGraphWeilSupplier hF)
    (G : GateLibrary) (hf : AllWidthsProjectivelyFinite G)
    (hp : ¬ SatisfiesProductCondition G) (hm : ¬ SatisfiesMonomialCondition G)
    (hno : homogeneousRaySet G = ∅)
    (e : K (preparedLibrary G) ≃* Multiplicative (ZMod 3)) : SatisfiesCliffordCondition G := by
  apply (TensorCliffordReflection.satisfiesCliffordCondition_tensorSquareLibrary_iff G).mp
  apply (satisfiesCliffordCondition_normalizedLibrary_iff (tensorSquareLibrary G)).mp
  exact prepared_clifford_of_actual_residual_c3 hF remaining G hf hp hm hno e

end
end AdditiveDichotomyRebuild.NativeFiniteTowerActualC3Reduction
