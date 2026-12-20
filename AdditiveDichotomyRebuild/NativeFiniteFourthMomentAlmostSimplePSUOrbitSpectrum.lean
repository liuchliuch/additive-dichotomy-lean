import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOriginalLines
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRootBound
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFormFixedIrreducible
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineProjection

/-! Fourth moments on the original matrix source give an actual quotient
of the unitary isotropic-line permutation representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives FiniteMomentCommutant
open CFSG.Blueprint CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher Module Representation
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

theorem psu_orbit_trace_eqs {G W : Type*} {F : Type}
    [Group G] [Finite G] [Field F] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {r ε : ℕ} (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r)
    (η : G →* Equiv.Perm (UnitaryLines h r ε))
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q)
    (σ : Representation ℂ G W) [Representation.IsIrreducible σ] (hW : 1 < finrank ℂ W)
    (L : UnitaryLines h r ε → W) (h₀ : ∃ t, L t ≠ 0)
    (hL : ∀ g x, L (η g x) = σ g (L x)) :
    let x := (-2:ℤ)^(2*r+ε-2)
    let t := (finrank ℂ W : ℤ)
    3*t = 8*x^2+2*x-4 ∨ 9*t = 8*x^2+14*x-4 ∨ 9*t = 16*x^2-8*x-8 := by
  classical
  let X := UnitaryLines h r ε
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  let _ : MulAction G X :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x = x; rw [map_one]; rfl
      mul_smul := fun g k x => by change η (g*k) x = η g (η k x); rw [map_mul]; rfl }
  obtain ⟨x₀,hx₀⟩ := h₀
  have hspan := span_eq_top_of_irreducible_orbit σ hx₀ L
    (fun g => ⟨η g x₀,hL g x₀⟩)
  have hsum : ∑ x, L x = 0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    simp_rw [map_sum, ← hL]
    exact Equiv.sum_comp (η g) L)
  obtain ⟨P,hPP,hPc,hPt,hP⟩ := point_orbit_projection σ L hL hspan hsum
  have hP' (g : hypSU h r ε) (x y : X) : P (g • x) (g • y) = P x y := by
    obtain ⟨a,ha⟩ := hinner (hypProj h r ε g)
    have eq (t : X) : a • t = g • t := by
      change η a t = g • t
      rw [ha,hypProjLineAction_hypProj_apply]
    simpa only [eq] using hP a x y
  exact unitaryLine_projection_trace_eqs h hr P hP' hPP hPc hPt (by omega)

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem psu_traceFree_ne_zero [Nonempty ι] (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hρ : Function.Injective ρ) {x : G} (hx : x ∉ Subgroup.center G) :
    traceFree (ρ x).val ≠ 0 := by
  intro h
  have hs : (ρ x).val = (Matrix.trace (ρ x).val/(Fintype.card ι:ℂ)) • 1 :=
    sub_eq_zero.mp (congrArg Subtype.val h)
  apply hx
  rw [Subgroup.mem_center_iff]
  intro g
  apply hρ
  rw [map_mul,map_mul]
  apply Subtype.ext
  change (ρ g).val * (ρ x).val = (ρ x).val * (ρ g).val
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem psu_matrix_conj (ρ : G →* Matrix.unitaryGroup ι ℂ) (g x y : G)
    (he : g*x*g⁻¹ = y) :
    conjugationRepresentation (matrixUnitHom ρ) g (ρ x).val = (ρ y).val := by
  let u := matrixUnitHom ρ
  change (u g : Mat ι) * (u x : Mat ι) * (↑(u g)⁻¹ : Mat ι) = (u y : Mat ι)
  rw [← Units.val_mul, ← Units.val_mul, ← map_inv, ← map_mul, ← map_mul, he]

variable [Fintype G]

/-- The order-two isotropic transvections force the exact actual fourth
moment two degree of the large binary unitary alternative. -/
theorem psu_two_moment_two_exact_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {n : ℕ} (hn : 8 ≤ n)
    (hK : LieModel K .PSU n 2 1) :
    3 * (Fintype.card ι : ℤ) = (2:ℤ)^n-(-1)^n := by
  classical
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r,ε,hr,hε,rfl⟩ : ∃ r ε : ℕ, 2 ≤ r ∧ ε ≤ 1 ∧ n = 2*r+ε :=
    ⟨n/2,n%2,by omega,by omega,by omega⟩
  obtain ⟨F,_,_,h,T,η,hT,hG,hinner⟩ :=
    psu_two_actual_line_transvections A e (by omega : 1 ≤ r) hε hn hK
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  let σ := W.toRepresentation
  let _ : Representation.IsIrreducible σ := traceZero_irreducible ρ hd hm
  let L (x : UnitaryLines h r ε) : TraceZero ι := traceFree (ρ (T x)).val
  have hL (g : G) (x : UnitaryLines h r ε) : L (η g x) = σ g (L x) := by
    apply Subtype.ext
    change (traceFree (ρ (T (η g x))).val).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (ρ (T x)).val).val
    rw [traceFree_conjugation, psu_matrix_conj ρ g (T x) _ (hG g x)]
  obtain ⟨x₀⟩ := unitaryLines_nonempty (ε := ε) h hr
  have hdim : 1 < finrank ℂ (TraceZero ι) := by
    rw [finrank_traceZero]
    have hd' := Nat.pow_le_pow_left hd 2
    omega
  have h := psu_orbit_trace_eqs h hr η hinner σ hdim L
    ⟨x₀,psu_traceFree_ne_zero ρ hρ (hT x₀).2⟩ hL
  change let x := (-2:ℤ)^(2*r+ε-2)
    let t := (finrank ℂ (TraceZero ι) : ℤ)
    3*t = 8*x^2+2*x-4 ∨ 9*t = 8*x^2+14*x-4 ∨ 9*t = 16*x^2-8*x-8 at h
  rw [finrank_traceZero] at h
  exact unitary_line_moment_two_exact_degree (by omega : 4 ≤ 2*r+ε) (by omega) h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
