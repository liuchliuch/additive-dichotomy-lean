import AdditiveDichotomyRebuild.NativeCanonicalWeilTypesSpin
import AdditiveDichotomyRebuild.NativeCanonicalWeilCentralizer

/-! Exact spin symmetry of ordinary Clifford lifts in a Hermitian Pauli frame. -/

namespace AdditiveDichotomyRebuild.NativeCanonicalWeilTypes

open GateSemantics TensorFrameReflection BellPauliVectorization Matrix
open NativeCanonicalWeilCenter NativeCanonicalWeilOrbits NativeCanonicalWeilTrace
open NativeCanonicalWeilCentralizer NativePauliNormalizerTrace NativeExtraspecialOperatorBasis
open CFSG.LieType.BorelTits
open scoped Matrix BigOperators

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- Conjugation by the actual spin antiunitary on matrix units. -/
def spinOnUnits (n : ℕ) : MatUnit (GateSemantics.Bits n) →* MatUnit (GateSemantics.Bits n) :=
  (MulAut.conj (collectiveUnit spinMatrix n spinMatrix_unitary)).toMonoidHom.comp
    (Units.map ((starRingEnd ℂ).mapMatrix).toMonoidHom)

theorem spinOnUnits_val {n : ℕ} (A : MatUnit (GateSemantics.Bits n)) :
    (spinOnUnits n A : Mat (GateSemantics.Bits n)) =
      tensorPower spinMatrix n * (A : Mat (GateSemantics.Bits n)).map (starRingEnd ℂ) *
        (tensorPower spinMatrix n).conjTranspose :=
  rfl

private theorem map_star_smul {n : ℕ} (c : ℂ) (A : GateSemantics.QubitMatrix n) :
    (c • A).map (starRingEnd ℂ) = star c • A.map (starRingEnd ℂ) := by
  ext i j
  change (starRingEnd ℂ) (c * A i j) = star c * (starRingEnd ℂ) (A i j)
  exact map_mul _ _ _

private theorem tensorPower_star {n : ℕ} (A : GateSemantics.UnaryMatrix) :
    (tensorPower A n).map (starRingEnd ℂ) = tensorPower (A.map (starRingEnd ℂ)) n := by
  ext y x
  exact map_prod (starRingEnd ℂ) _ _

theorem spinOnUnits_collective {n : ℕ} (D : GateSemantics.UnaryMatrix)
    (hu : GateSemantics.IsUnitary D) (hd : D.det = 1) :
    spinOnUnits n (collectiveUnit D n hu) = collectiveUnit D n hu := by
  apply Units.ext
  rw [spinOnUnits_val]
  change tensorPower spinMatrix n * (tensorPower D n).map (starRingEnd ℂ) *
    (tensorPower spinMatrix n).conjTranspose = tensorPower D n
  rw [tensorPower_star, ← tensorPower_mul, spinMatrix_commutes D hu hd, tensorPower_mul,
    mul_assoc, (tensorPower_isUnitary spinMatrix_unitary n).2, mul_one]

theorem spinOnUnits_preserves_projective_eq {n : ℕ} {A B : MatUnit (GateSemantics.Bits n)}
    (h : project A = project B) : project (spinOnUnits n A) = project (spinOnUnits n B) := by
  obtain ⟨c, rfl⟩ := (project_eq_iff _ _).mp h
  refine (project_eq_iff _ _).mpr ⟨Units.map (starRingEnd ℂ).toMonoidHom c, Units.ext ?_⟩
  simp only [spinOnUnits_val, Units.val_mul, scalarHom_val, smul_mul_assoc, one_mul,
    map_star_smul, mul_smul_comm]
  rfl

theorem spinOnUnits_fixes_pauli_ray {n : ℕ} (A : MatUnit (GateSemantics.Bits n)) (p : Label n)
    (a : ℂˣ) (h : (A : Mat (GateSemantics.Bits n)) = (a : ℂ) • pauli p) :
    project (spinOnUnits n A) = project A := by
  classical
  have hs : pauliSpinSign p ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro i hi
    split <;> norm_num)
  let c := (star (a : ℂ) * pauliSpinSign p) / (a : ℂ)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by simp) hs) a.ne_zero
  refine (project_eq_iff _ _).mpr ⟨Units.mk0 c hc, Units.ext ?_⟩
  simp only [spinOnUnits_val, Units.val_mul, scalarHom_val, h, map_star_smul,
    mul_smul_comm, smul_mul_assoc, one_mul, spin_pauli, Units.val_mk0, smul_smul]
  rw [mul_comm (a : ℂ) c, show c * (a : ℂ) = star (a : ℂ) * pauliSpinSign p from
    div_mul_cancel₀ _ a.ne_zero]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {n : ℕ}

/-- In a genuine tensor Pauli frame, perfectness removes the projective phase
from spin symmetry of the lift. A representative of a Pauli ray may have
any nonzero scalar phase. -/
theorem spin_fixes_lift (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (ρ : StandardSU K n →* MatUnit (GateSemantics.Bits n))
    (D : GateSemantics.UnaryMatrix) (hu : GateSemantics.IsUnitary D) (hd : D.det = 1)
    (htr : Matrix.trace D = -1) (s : System (Labels K n) (GateSemantics.Bits n))
    (ω : Kˣ) (hω : ω ≠ 1)
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hscale : RealizesAction s (collectiveUnit D n hu)
      (linearLabelAction (scalarLinearAction (n := n) ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hu)))
    (hframe : ∀ p : Labels K n, ∃ (q : Label n) (a : ℂˣ),
      (s.representative p : Mat (GateSemantics.Bits n)) = (a : ℂ) • pauli q) :
    (spinOnUnits n).comp ρ = ρ := by
  have hfix (p : Labels K n) :
      project (spinOnUnits n (s.representative p)) = project (s.representative p) := by
    obtain ⟨q,a,h⟩ := hframe p
    exact spinOnUnits_fixes_pauli_ray _ q a h
  apply lift_eq_of_projective_eq hK hn
  intro g
  let σ := linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)
  let τ := linearLabelAction (scalarLinearAction (n := n) ω)
  have ha : RealizesAction s (spinOnUnits n (ρ g)) σ := by
    intro p
    have hp := spinOnUnits_preserves_projective_eq (hact g p)
    simp only [map_mul, map_inv, hfix] at hp ⊢
    exact hp
  have hcomm' : Commute (project (spinOnUnits n (ρ g))) (project (collectiveUnit D n hu)) := by
    have ht := commute_of_projective_commute _ _ (hcomm g) (collectiveMatrix_trace_ne_zero D n htr)
    have hmap := ht.map (spinOnUnits n)
    rw [spinOnUnits_collective D hu hd] at hmap
    exact hmap.map project
  exact commuting_lift_unique s _ _ _ σ τ ha (hact g) hscale hcomm' (hcomm g)
    (scalarLabel_fixedFree ω hω)

theorem spinAction_commutes_of_fixed {n : ℕ} (A : MatUnit (GateSemantics.Bits n))
    (hA : spinOnUnits n A = A) (x : GateSemantics.Bits n → ℂ) :
    spinAction n ((A : Mat (GateSemantics.Bits n)) *ᵥ x) =
      (A : Mat (GateSemantics.Bits n)) *ᵥ spinAction n x := by
  let C := tensorPower spinMatrix n
  let M := (A : Mat (GateSemantics.Bits n))
  have he : C * M.map (starRingEnd ℂ) = M * C := by
    have hv := congrArg (fun U : MatUnit (GateSemantics.Bits n) =>
      (U : Mat (GateSemantics.Bits n))) hA
    rw [spinOnUnits_val] at hv
    calc
      C * M.map (starRingEnd ℂ) =
          (C * M.map (starRingEnd ℂ) * C.conjTranspose) * C := by
        rw [mul_assoc, mul_assoc, (tensorPower_isUnitary spinMatrix_unitary n).1, mul_one]
      _ = _ := by rw [show C * M.map (starRingEnd ℂ) * C.conjTranspose = M from hv]
  have hm : (fun i => star ((M *ᵥ x) i)) = M.map (starRingEnd ℂ) *ᵥ
      (fun i => star (x i)) := by
    ext i
    change (starRingEnd ℂ) (∑ j, M i j * x j) =
      ∑ j, (starRingEnd ℂ) (M i j) * (starRingEnd ℂ) (x j)
    simp only [map_sum, map_mul]
  change C *ᵥ (fun i => star ((M *ᵥ x) i)) = M *ᵥ (C *ᵥ fun i => star (x i))
  rw [hm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]

theorem spinAction_collective_mem_eigenspace {n : ℕ} (D : GateSemantics.UnaryMatrix)
    (hu : GateSemantics.IsUnitary D) (hd : D.det = 1) {z : ℂ}
    {x : GateSemantics.Bits n → ℂ} (hx : x ∈ (collectiveOperator D n).eigenspace z) :
    spinAction n x ∈ (collectiveOperator D n).eigenspace (star z) := by
  apply Module.End.mem_eigenspace_iff.mpr
  have hs := spinAction_commutes_of_fixed (collectiveUnit D n hu)
    (spinOnUnits_collective D hu hd) x
  change spinAction n (collectiveOperator D n x) = collectiveOperator D n (spinAction n x) at hs
  rw [← hs, Module.End.mem_eigenspace_iff.mp hx, map_smulₛₗ]
  rfl

/-- Spin exchanges conjugate eigenvalues on the actual collective space. -/
def spinEigenspaceEquiv {n : ℕ} (hn : Even n) (D : GateSemantics.UnaryMatrix)
    (hu : GateSemantics.IsUnitary D) (hd : D.det = 1) (z : ℂ) :
    (collectiveOperator D n).eigenspace z ≃ₛₗ[starRingEnd ℂ]
      (collectiveOperator D n).eigenspace (star z) where
  toFun x := ⟨spinAction n x.val, spinAction_collective_mem_eigenspace D hu hd x.property⟩
  invFun x := ⟨spinAction n x.val, by
    simpa using spinAction_collective_mem_eigenspace D hu hd x.property⟩
  left_inv x := Subtype.ext (spinAction_involutive hn x.val)
  right_inv x := Subtype.ext (spinAction_involutive hn x.val)
  map_add' x y := Subtype.ext (map_add (spinAction n) x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ (spinAction n) c x.val)

/-- Spin is an equivariant antilinear involution for even rank. Its restrictions
therefore carry the actual action between conjugate collective eigenspaces. -/
theorem spinAction_intertwines_lift (hK : Nat.card K = 4) (hn : 4 ≤ n)
    (ρ : StandardSU K n →* MatUnit (GateSemantics.Bits n))
    (D : GateSemantics.UnaryMatrix) (hu : GateSemantics.IsUnitary D) (hd : D.det = 1)
    (htr : Matrix.trace D = -1) (s : System (Labels K n) (GateSemantics.Bits n))
    (ω : Kˣ) (hω : ω ≠ 1)
    (hact : ∀ g, RealizesAction s (ρ g)
      (linearLabelAction (naturalSUAction (unitaryInvolution K 2 1) g)))
    (hscale : RealizesAction s (collectiveUnit D n hu)
      (linearLabelAction (scalarLinearAction (n := n) ω)))
    (hcomm : ∀ g, Commute (project (ρ g)) (project (collectiveUnit D n hu)))
    (hframe : ∀ p : Labels K n, ∃ (q : Label n) (a : ℂˣ),
      (s.representative p : Mat (GateSemantics.Bits n)) = (a : ℂ) • pauli q)
    (g : StandardSU K n) (x : GateSemantics.Bits n → ℂ) :
    spinAction n (FiniteMomentCommutant.matrixRepresentation ρ g x) =
      FiniteMomentCommutant.matrixRepresentation ρ g (spinAction n x) :=
  spinAction_commutes_of_fixed (ρ g) (DFunLike.congr_fun
    (spin_fixes_lift hK hn ρ D hu hd htr s ω hω hact hscale hcomm hframe) g) x

end

end AdditiveDichotomyRebuild.NativeCanonicalWeilTypes
