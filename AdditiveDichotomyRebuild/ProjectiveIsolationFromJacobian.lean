import AdditiveDichotomyRebuild.TensorSolutionFlows

/-!
# Isolation of native solution rays by the projective Jacobian

An injective derivative at a point isolates that point in its fiber.
This requires only differentiability there and gives no assertion of
local injectivity. Augmenting the native polynomial map by one nonzero
matrix entry fixes a projective chart. Injectivity of the chart Jacobian
then isolates the solution ray.
-/

namespace AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian

open GateSemantics ReplicaTensorEquations InvertibleTensorLinearization
open TensorSolutionFlows
open scoped Topology

open scoped Matrix.Norms.Elementwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Finite-dimensional injective derivatives are bounded below. Combining
this with the little-o remainder isolates the actual fiber at x. No local
injectivity or isolation assumption is an input. -/
theorem eventually_eq_of_hasFDerivAt_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {L : E →L[ℂ] F} {x : E}
    (hf : HasFDerivAt f L x) (hL : Function.Injective L) :
    ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hL)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have heps : (0 : ℝ) < (2 * (K : ℝ))⁻¹ := by positivity
  have hrem := hf.isLittleO.def heps
  filter_upwards [hrem] with y hy
  intro hfy
  have hupper : ‖L (y - x)‖ ≤ (2 * (K : ℝ))⁻¹ * ‖y - x‖ := by
    simpa only [hfy, sub_self, zero_sub, norm_neg] using hy
  have hlower : ‖y - x‖ ≤ (K : ℝ) * ‖L (y - x)‖ := by
    simpa only [dist_eq_norm, map_sub, ContinuousLinearMap.coe_coe] using
      hanti.le_mul_dist y x
  have hhalf : (K : ℝ) * (2 * (K : ℝ))⁻¹ = 1 / 2 := by
    field_simp [ne_of_gt hKr]
  have hle : ‖y - x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
    calc
      ‖y - x‖ ≤ (K : ℝ) * ‖L (y - x)‖ := hlower
      _ ≤ (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hupper hKr.le
      _ = (1 / 2 : ℝ) * ‖y - x‖ := by rw [← mul_assoc, hhalf]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (y - x)]

/-- The genuine native equations plus a single literal chart entry. -/
def augmentedNativeMap (G : GateLibrary) (t : ℕ) (y x : Bits t)
    (A : LocalMatrix t) : (EquationIndex G t → ℂ) × ℂ :=
  (nativeEquationMap G t A, A y x)

def augmentedNativeDerivative (G : GateLibrary) (t : ℕ) (A : LocalMatrix t)
    (y x : Bits t) : LocalMatrix t →L[ℂ] ((EquationIndex G t → ℂ) × ℂ) :=
  (nativeDerivative G t A).prod (entryCLM y x)

theorem hasFDerivAt_augmentedNativeMap (G : GateLibrary) (t : ℕ)
    (A : LocalMatrix t) (y x : Bits t) :
    HasFDerivAt (augmentedNativeMap G t y x)
      (augmentedNativeDerivative G t A y x) A :=
  (hasFDerivAt_nativeEquationMap G t A).prodMk (entryCLM y x).hasFDerivAt

/-- Restricting to the actual zero-entry tangent and then augmenting with
that same entry removes exactly the missing scalar coordinate. -/
theorem augmentedNativeDerivative_injective {G : GateLibrary} {t : ℕ}
    {A : LocalMatrix t} {y x : Bits t}
    (hJ : Function.Injective (chartJacobian G t A y x)) :
    Function.Injective (augmentedNativeDerivative G t A y x) := by
  intro H K hHK
  have hD : nativeDerivative G t A H = nativeDerivative G t A K :=
    congrArg Prod.fst hHK
  have he : H y x = K y x := congrArg Prod.snd hHK
  let W : chartTangent y x := ⟨H - K, by
    change (H - K) y x = 0
    simp only [Matrix.sub_apply, he, sub_self]⟩
  have hW : chartJacobian G t A y x W = chartJacobian G t A y x 0 := by
    change (fderiv ℂ (nativeEquationMap G t) A) (H - K) =
      (fderiv ℂ (nativeEquationMap G t) A) 0
    rw [fderiv_nativeEquationMap, map_sub, hD, sub_self, map_zero]
  have hzero : H - K = 0 := congrArg Subtype.val (hJ hW)
  exact sub_eq_zero.mp hzero

theorem nativeEquationMap_eq_zero_iff (G : GateLibrary) (t : ℕ)
    (A : LocalMatrix t) : nativeEquationMap G t A = 0 ↔ NativeTensorEquations G t A := by
  rw [nativeTensorEquations_iff_coordinates]
  exact funext_iff

/-- Actual topological projective isolation from the actual native
Jacobian, with no pre-supplied solution-neighborhood premise. -/
theorem projectivelyIsolated_of_chartJacobian_injective {G : GateLibrary}
    {t : ℕ} {A : LocalMatrix t} (hsol : NativeTensorEquations G t A)
    {y x : Bits t} (ha : A y x ≠ 0)
    (hJ : Function.Injective (chartJacobian G t A y x)) :
    ProjectivelyIsolated G t A := by
  have hev := eventually_eq_of_hasFDerivAt_injective
    (hasFDerivAt_augmentedNativeMap G t A y x) (augmentedNativeDerivative_injective hJ)
  refine ⟨y, x, ha, {B | augmentedNativeMap G t y x B =
      augmentedNativeMap G t y x A → B = A}, hev, ?_⟩
  intro B hB hsolB hentry
  apply hB
  apply Prod.ext
  · exact ((nativeEquationMap_eq_zero_iff G t B).mpr hsolB).trans
      ((nativeEquationMap_eq_zero_iff G t A).mpr hsol).symm
  · exact hentry

/-- The chart-isolation definition yields a genuine full neighborhood
where every native solution is on the same nonzero scalar ray. This is
suited to compactness arguments on the ACTUAL unitary matrices. -/
theorem eventually_scalar_of_projectivelyIsolated {G : GateLibrary}
    {t : ℕ} {A : LocalMatrix t} (hiso : ProjectivelyIsolated G t A) :
    ∀ᶠ B in 𝓝 A, NativeTensorEquations G t B →
      ∃ c : ℂ, c ≠ 0 ∧ B = c • A := by
  obtain ⟨y, x, ha, V, hV, huniq⟩ := hiso
  have hAA : projectiveChart y x A A = A := by
    simp only [projectiveChart, div_self ha, one_smul]
  have hchart : Filter.Tendsto (projectiveChart y x A) (𝓝 A) (𝓝 A) := by
    simpa only [hAA] using (continuousAt_projectiveChart A ha).tendsto
  have hnonzero : {B : LocalMatrix t | B y x ≠ 0} ∈ 𝓝 A :=
    (isOpen_ne_fun (entryCLM y x).continuous continuous_const).mem_nhds ha
  filter_upwards [hchart.eventually_mem hV, hnonzero] with B hBV hb
  intro hsol
  have he : projectiveChart y x A B = A :=
    huniq _ hBV (nativeTensorEquations_smul hsol (A y x / B y x))
      (projectiveChart_entry A hb)
  exact ⟨B y x / A y x, div_ne_zero hb ha,
    eq_smul_of_projectiveChart_eq ha hb he⟩

end

end AdditiveDichotomyRebuild.ProjectiveIsolationFromJacobian
