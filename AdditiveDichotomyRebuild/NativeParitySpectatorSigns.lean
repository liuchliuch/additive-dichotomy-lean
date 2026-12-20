import AdditiveDichotomyRebuild.NativeParityFramedPairRays

/-! A paired ray on the original sector determines both physical
commutation signs of its local factor by cancelling its spectator. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open GateSemantics GlobalCommonDiagonal LocalAdjointProductRigidity
open OneSitePauliAlgebra (pauliZ)
open NativeParityTranspositionTrace NativeExtraspecialOperatorBasis
open NativeFiniteTowerCliffordAssemblyLocalAlgebras NativeFiniteTowerCliffordAssemblyUnaryRays
open NativeLocalFrameDescent ProductProjectorTomography TensorFrameReflection

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem siteEquatorialX_square (V : UnaryFrame) {n : ℕ} (i : Fin n) :
    siteOperator i (frameEquatorialX V) * siteOperator i (frameEquatorialX V) = 1 := by
  apply inFrame_injective V n
  rw [GlobalCommonDiagonal.inFrame_mul,inFrame_siteEquatorialX,xPauli_mul_self]
  simp only [inFrame,mul_one,(tensorPower_isUnitary V.unitary n).1]

theorem siteOperator_mem_localSpace_of_mem {n : ℕ} {S : Set (Fin n)}
    {i : Fin n} (hi : i ∈ S) (A : UnaryMatrix) : siteOperator i A ∈ localSpace S := by
  apply localSpace_mono (Set.singleton_subset_iff.mpr hi)
  rw [localSpace_singleton_eq_range]
  exact ⟨A,rfl⟩

/-- The physical axis taken by V to the corresponding unary generator. -/
def physicalFrameAxis (V : UnaryFrame) (z : Bool) : UnaryMatrix :=
  if z then pauliZ else frameEquatorialX V

theorem inFrame_physicalFrameAxis (V : UnaryFrame)
    (hV : CommonUnaryFrame.unaryConj V pauliZ = pauliZ) {n : ℕ} (i : Fin n) (z : Bool) :
    inFrame V (siteOperator i (physicalFrameAxis V z)) = (sitePauli z i).val := by
  cases z
  · exact inFrame_siteEquatorialX V i
  · rw [sitePauli_val,inFrame_siteOperator]
    exact congrArg (siteOperator i) hV

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
variable [Fact (∀ p : P, p*p=1)] {n : ℕ} {e : Bit} [Nonempty (parityLabels n e)]

private theorem supported_rays_signed (s : System P (parityLabels n e))
    (S : Finset (Fin n)) {h : Fin n} (hh : h ∉ S)
    {A B : QubitMatrix n}
    (ha : A ∈ localSpace (S : Set (Fin n))) (hb : B ∈ localSpace (S : Set (Fin n)))
    (hA : IsSectorPauliMatrix s A) (hB : IsSectorPauliMatrix s B) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ A * B = c • (B * A) := by
  obtain ⟨hap,U,hU,hUr⟩ := hA
  obtain ⟨hbp,W,hW,hWr⟩ := hB
  exact physical_signed_commutation_of_sectorPaulis s S S (by simpa using hh)
    ha hb hap hbp U W hU hW hUr hWr

/-- A padded sector ray gives a sign against each one-wire axis of the
physical frame for its supported local factor. -/
theorem signed_axes_of_paired_sectorRay (s : System P (parityLabels n e))
    (V : UnaryFrame) (S : Finset (Fin n)) {j h : Fin n}
    (hj : j ∉ S) (hh : h ∉ insert j S)
    {A : QubitMatrix n} (hA : A ∈ localSpace (S : Set (Fin n)))
    (hPair : IsSectorPauliMatrix s (A * siteOperator j (frameEquatorialX V)))
    (hz : ∀ i, project (sectorZUnit e i) ∈ representedPauli s)
    (hx : ∀ i j : Fin n, i ≠ j → IsSectorPauliMatrix s
      (siteOperator i (frameEquatorialX V) * siteOperator j (frameEquatorialX V)))
    (i : Fin n) (z : Bool) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      A * siteOperator i (physicalFrameAxis V z) =
        c • (siteOperator i (physicalFrameAxis V z) * A) := by
  classical
  by_cases hi : i ∈ S
  · let T := insert j S
    let X := frameEquatorialX V
    let Pi := siteOperator i X
    let Pj := siteOperator j X
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hS : (S : Set (Fin n)) ⊆ (T : Set (Fin n)) :=
      fun _ hx => Finset.mem_insert_of_mem hx
    have hiT : i ∈ (T : Set (Fin n)) := hS hi
    have hjT : j ∈ (T : Set (Fin n)) := Finset.mem_insert_self _ _
    have hPj := siteOperator_mem_localSpace_of_mem hjT X
    have hAP := localSpace_mul_mem T (localSpace_mono hS hA) hPj
    have hj2 : Pj * Pj = 1 := siteEquatorialX_square V j
    cases z
    · have hPi := siteOperator_mem_localSpace_of_mem hiT X
      obtain ⟨c,hc,he⟩ := supported_rays_signed s T hh hAP
        (localSpace_mul_mem T hPi hPj) hPair (hx i j hij)
      have hjA : Pj * A = A * Pj := (local_operator_commutes_site hA j hj X).symm
      have hjPi : Pj * Pi = Pi * Pj := siteOperator_commute hij.symm X X
      change A * Pj * (Pi * Pj) = c • ((Pi * Pj) * (A * Pj)) at he
      have hL : A * Pj * (Pi * Pj) = A * Pi := by
        rw [mul_assoc A Pj,← mul_assoc Pj Pi,hjPi,mul_assoc Pi, hj2,mul_one]
      have hR : (Pi * Pj) * (A * Pj) = Pi * A := by
        rw [mul_assoc Pi,← mul_assoc Pj A,hjA,mul_assoc A Pj,hj2,mul_one]
      rw [hL,hR] at he
      exact ⟨c,hc,he⟩
    · let Z := siteOperator i pauliZ
      have hZi := siteOperator_mem_localSpace_of_mem hiT pauliZ
      have hZir : IsSectorPauliMatrix s Z := by
        rw [show Z = zPauli i from siteOperator_pauliZ i]
        exact isSectorPauliMatrix_zPauli i (hz i)
      obtain ⟨c,hc,he⟩ := supported_rays_signed s T hh hAP hZi hPair hZir
      change (A * Pj) * Z = c • (Z * (A * Pj)) at he
      have hjZ : Pj * Z = Z * Pj := siteOperator_commute hij.symm X pauliZ
      have hLift := congrArg (fun M : QubitMatrix n => M * Pj) he
      rw [mul_assoc A Pj Z,hjZ,Matrix.smul_mul] at hLift
      simp only [mul_assoc,hj2,mul_one] at hLift
      exact ⟨c,hc,hLift⟩
  · exact ⟨1,Or.inl rfl,by rw [one_smul]; exact local_operator_commutes_site hA i hi _⟩

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
