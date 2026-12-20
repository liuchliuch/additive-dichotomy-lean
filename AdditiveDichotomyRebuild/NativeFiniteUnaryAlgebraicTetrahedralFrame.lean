import AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicPhysicalAxes
import AdditiveDichotomyRebuild.NativeFrameSymmetryReflection
import AdditiveDichotomyRebuild.NativeTetrahedralRotationLabels
import AdditiveDichotomyRebuild.NativeTetrahedralBinaryGroup
import AdditiveDichotomyRebuild.NativeUnaryAlternatingFourCharacter

/-! The actual alternating-four unary subgroup has a single algebraic
common frame with the physical tetrahedral action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicTetrahedralFrame

open GateSemantics TensorSquareReduction UnarySymmetryGroups CollectiveConservation
open ProjectiveTower (AllWidthsProjectivelyFinite)
open NativeFrameTowerTransport NativeFrameSymmetryReflection NativeUnaryBootstrapAssembly
open NativeFiniteUnaryLift NativeFiniteUnaryAlgebraicPhysicalAxes
open NativePauliEvenToUnary (physicalZFrame)
open NativeUnaryAlternatingFourCharacter (A4)
open NativeTetrahedral (Fixed rotation rotation_mul_adjoint rotation_mul_pauli collectiveRotation
  tetrahedralHalfTurn tetrahedralThirdTurn binaryTetrahedralGroup binaryTetrahedralGenerators)
open NativeTetrahedral.BlockAlignment (cubicRotation cubicRotation_unitary)
open PauliSamplingCoordinates (unaryPauli_hermitian unaryPauli_square)
open OneSitePauliAlgebra (pauliX pauliY pauliZ)

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def evenPair (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) : A4 :=
  ⟨Equiv.swap i j * Equiv.swap k l, by
    change Equiv.Perm.sign (Equiv.swap i j * Equiv.swap k l) = 1
    simp [Equiv.Perm.sign_swap hij,Equiv.Perm.sign_swap hkl]⟩

private def doubleSwapZ : A4 := evenPair 0 1 2 3 (by decide) (by decide)
private def doubleSwapX : A4 := evenPair 0 2 1 3 (by decide) (by decide)
private def threeCycle : A4 := evenPair 1 2 2 3 (by decide) (by decide)

private theorem alternatingFour_axis_normalForms :
    ∀ u : A4, ∃ i : Fin 4, ∃ j : Fin 3, u =
      (![1,doubleSwapZ,doubleSwapX,doubleSwapZ*doubleSwapX] : Fin 4 → A4) i * threeCycle^j.val := by
  decide +kernel

private theorem doubleSwapZ_ne_one : doubleSwapZ ≠ 1 := by decide
private theorem doubleSwapX_ne_one : doubleSwapX ≠ 1 := by decide
private theorem doubleSwapZ_ne_X : doubleSwapZ ≠ doubleSwapX := by decide
private theorem doubleSwapZ_sq : doubleSwapZ^2 = 1 := by decide
private theorem doubleSwapX_sq : doubleSwapX^2 = 1 := by decide

private theorem doubleSwap_commutes : Commute doubleSwapZ doubleSwapX := by
  change doubleSwapZ * doubleSwapX = doubleSwapX * doubleSwapZ
  decide

private theorem threeCycle_conj_Z : threeCycle * doubleSwapZ * threeCycle⁻¹ = doubleSwapX := by
  decide

private theorem threeCycle_conj_X :
    threeCycle * doubleSwapX * threeCycle⁻¹ = doubleSwapZ * doubleSwapX := by
  decide

private def physicalYFrame : UnaryFrame :=
  ⟨pauliY, ⟨by rw [show pauliY.conjTranspose = pauliY from unaryPauli_hermitian 2]; exact unaryPauli_square 2,
    by rw [show pauliY.conjTranspose = pauliY from unaryPauli_hermitian 2]; exact unaryPauli_square 2⟩⟩

/-- The literal tetrahedral rotation used in the definition of `Fixed`. -/
def physicalRotationFrame : UnaryFrame :=
  ⟨rotation,⟨mul_eq_one_comm.mp rotation_mul_adjoint,rotation_mul_adjoint⟩⟩

def physicalCubicRotationFrame : UnaryFrame := ⟨cubicRotation,cubicRotation_unitary⟩

theorem projectivize_cubicRotation_eq_physicalRotation :
    projectivize (ofFrame physicalCubicRotationFrame) = projectivize (ofFrame physicalRotationFrame) := by
  apply (projectivize_eq_iff _ _).mpr
  refine ⟨-1,by norm_num,?_⟩
  change NativeTetrahedral.rotation = (-1 : ℂ) • (-NativeTetrahedral.rotation)
  simp

private abbrev zQ : PU2 := projectivize (ofFrame physicalZFrame)
private abbrev xQ : PU2 := projectivize (ofFrame physicalXFrame)
private abbrev rQ : PU2 := projectivize (ofFrame physicalRotationFrame)

private theorem physical_rotation_cycles_axes :
    rQ*zQ*rQ⁻¹ = xQ ∧ rQ*xQ*rQ⁻¹ = zQ*xQ := by
  have hz : ofFrame physicalRotationFrame * ofFrame physicalZFrame =
      ofFrame physicalXFrame * ofFrame physicalRotationFrame := by
    apply U2.ext
    exact rotation_mul_pauli 3
  have hx : ofFrame physicalRotationFrame * ofFrame physicalXFrame =
      ofFrame physicalYFrame * ofFrame physicalRotationFrame := by
    apply U2.ext
    exact rotation_mul_pauli 1
  have hy : projectivize (ofFrame physicalYFrame) = zQ*xQ := by
    rw [← map_mul]
    apply (projectivize_eq_iff _ _).mpr
    refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
    change pauliZ * pauliX = Complex.I • pauliY
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ,pauliX,pauliY,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]
  have hz' : rQ*zQ = xQ*rQ := by simpa only [map_mul] using congrArg projectivize hz
  have hx' : rQ*xQ = (zQ*xQ)*rQ := by
    simpa only [map_mul,hy] using congrArg projectivize hx
  constructor
  · rw [hz']; group
  · rw [hx']; group

private theorem projective_commute_axis_sign (U P : U2)
    (h : Commute (projectivize U) (projectivize P)) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ matrix P * matrix U = c • (matrix U * matrix P) := by
  have hq : projectivize (U*P) = projectivize (P*U) := by simpa only [map_mul] using h.eq
  obtain ⟨c,_,hc⟩ := (projectivize_eq_iff _ _).mp hq
  rw [matrix_mul,matrix_mul] at hc
  have hu : (matrix U).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp U.val.isUnit).ne_zero
  have hp : (matrix P).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P.val.isUnit).ne_zero
  have hdet := congrArg Matrix.det hc
  simp only [Matrix.det_mul,Matrix.det_smul,Bit,Fintype.card_fin] at hdet
  have hc₂ : c^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hu hp)
    rw [← hdet,one_mul,mul_comm]
  exact ⟨c,sq_eq_one_iff.mp hc₂,hc⟩

private theorem scalar_entries_of_axis_signs (M : UnaryMatrix) {c d : ℂ}
    (hx : pauliX * M = c • (M * pauliX))
    (hz : pauliZ * M = d • (M * pauliZ)) :
    M 1 0 = c * M 0 1 ∧ M 1 1 = c * M 0 0 ∧
      M 0 0 = d * M 0 0 ∧ M 0 1 = -(d * M 0 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := congrArg (fun N : UnaryMatrix => N 0 0) hx
    simpa [pauliX,Matrix.mul_apply,Fin.sum_univ_two] using h
  · have h := congrArg (fun N : UnaryMatrix => N 0 1) hx
    simpa [pauliX,Matrix.mul_apply,Fin.sum_univ_two] using h
  · have h := congrArg (fun N : UnaryMatrix => N 0 0) hz
    simpa [pauliZ,Matrix.mul_apply,Fin.sum_univ_two] using h
  · have h := congrArg (fun N : UnaryMatrix => N 0 1) hz
    simpa [pauliZ,Matrix.mul_apply,Fin.sum_univ_two] using h

private theorem eq_zero_of_eq_neg_complex {c : ℂ} (h : c = -c) : c = 0 := by
  have he : (2 : ℂ)*c = 0 := by linear_combination h
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- The joint projective centralizer of the two physical axes is
contained in every subgroup containing those axes. -/
private theorem mem_of_commuting_projective_axes (S : Subgroup PU2) (hz : zQ ∈ S) (hx : xQ ∈ S)
    {q : PU2} (hqz : Commute q zQ) (hqx : Commute q xQ) : q ∈ S := by
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective scalarUnitaries q
  let M := matrix U
  obtain ⟨c,hc,hcx⟩ := projective_commute_axis_sign U (ofFrame physicalXFrame) hqx
  obtain ⟨d,hd,hdz⟩ := projective_commute_axis_sign U (ofFrame physicalZFrame) hqz
  obtain ⟨h10,h11,h00,h01⟩ := scalar_entries_of_axis_signs M hcx hdz
  have finish (P : U2) (hp : projectivize P ∈ S) (u : ℂ) (he : M = u • matrix P) :
      projectivize U ∈ S := by
    have hu : u ≠ 0 := by
      intro he₀
      rw [he₀,zero_smul] at he
      have hunit := (matrix_unitary U).2
      change M * M.conjTranspose = 1 at hunit
      rw [he,zero_mul] at hunit
      exact zero_ne_one hunit
    exact ((projectivize_eq_iff P U).mpr ⟨u,hu,he⟩) ▸ hp
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · have h₀₁ : M 0 1 = 0 := eq_zero_of_eq_neg_complex (by simpa using h01)
    have h₁₀ : M 1 0 = 0 := by simpa [h₀₁] using h10
    have h₁₁ : M 1 1 = M 0 0 := by simpa using h11
    apply finish 1 (by rw [map_one]; exact S.one_mem) (M 0 0)
    rw [matrix_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,h₀₁,h₁₀,h₁₁]
  · have h₀₀ : M 0 0 = 0 := eq_zero_of_eq_neg_complex (by simpa using h00)
    have h₁₁ : M 1 1 = 0 := by simpa [h₀₀] using h11
    have h₁₀ : M 1 0 = M 0 1 := by simpa using h10
    apply finish (ofFrame physicalXFrame) hx (M 0 1)
    change M = M 0 1 • pauliX
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX,h₀₀,h₁₀,h₁₁]
  · have h₀₁ : M 0 1 = 0 := eq_zero_of_eq_neg_complex (by simpa using h01)
    have h₁₀ : M 1 0 = 0 := by simpa [h₀₁] using h10
    have h₁₁ : M 1 1 = -M 0 0 := by simpa using h11
    apply finish (ofFrame physicalZFrame) hz (M 0 0)
    change M = M 0 0 • pauliZ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ,h₀₁,h₁₀,h₁₁]
  · have h₀₀ : M 0 0 = 0 := eq_zero_of_eq_neg_complex (by simpa using h00)
    have h₁₁ : M 1 1 = 0 := by simpa [h₀₀] using h11
    have h₁₀ : M 1 0 = -M 0 1 := by simpa using h10
    have hXZ : projectivize (ofFrame physicalXFrame * ofFrame physicalZFrame) ∈ S := by
      rw [map_mul]
      exact mul_mem hx hz
    apply finish _ hXZ (-M 0 1)
    change M = (-M 0 1) • (pauliX * pauliZ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX,pauliZ,Matrix.mul_apply,Fin.sum_univ_two,h₀₀,h₁₀,h₁₁]

private theorem commute_tensorPower_of_exact_frame (G : GateLibrary) (A : UnaryFrame)
    (hA : projectivize (ofFrame A) ∈ K G) (g : Fin G.size) :
    Commute (tensorPower A.matrix (G.arity g)) (G.matrix g) := by
  have h := (frame_mem_K_iff G A).mp hA g
  change G.matrix g * tensorPower A.matrix (G.arity g) * (G.matrix g).conjTranspose =
    (1 : ℂ) • tensorPower A.matrix (G.arity g) at h
  rw [one_smul] at h
  have h' := congrArg (fun T : QubitMatrix (G.arity g) => T * G.matrix g) h
  change (_ * (G.matrix g).conjTranspose) * G.matrix g = _ at h'
  rw [mul_assoc,(G.unitary g).1,mul_one] at h'
  exact h'.symm

/-- The three literal physical tetrahedral generators are exact on the
library in one common algebraic frame. -/
theorem exists_algebraic_tetrahedral_image_of_actual (G : GateLibrary)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* A4)
    (hAlg : ∀ A : lift G, AlgebraicMatrix (matrix A.val)) :
    ∃ (V : UnaryFrame) (hV : AlgebraicFrame V),
      projectivize (ofFrame physicalZFrame) ∈ K (frameLibrary G V hV) ∧
      projectivize (ofFrame physicalXFrame) ∈ K (frameLibrary G V hV) ∧
      projectivize (ofFrame physicalRotationFrame) ∈ K (frameLibrary G V hV) ∧
      H (frameLibrary G V hV) ≤ binaryTetrahedralGroup.map projectivize := by
  let a := e.symm doubleSwapZ
  let b := e.symm doubleSwapX
  let t := e.symm threeCycle
  have ha : a ≠ 1 := by
    intro h
    exact doubleSwapZ_ne_one (e.symm.injective (h.trans e.symm.map_one.symm))
  have hb : b ≠ 1 := by
    intro h
    exact doubleSwapX_ne_one (e.symm.injective (h.trans e.symm.map_one.symm))
  have hab : a ≠ b := e.symm.injective.ne doubleSwapZ_ne_X
  have ha₂ : a^2 = 1 := by rw [show a = e.symm doubleSwapZ from rfl,← map_pow,doubleSwapZ_sq,map_one]
  have hb₂ : b^2 = 1 := by rw [show b = e.symm doubleSwapX from rfl,← map_pow,doubleSwapX_sq,map_one]
  have hComm : Commute a b := doubleSwap_commutes.map e.symm
  obtain ⟨V,hV,hza,hxb⟩ := exists_algebraic_physical_frame_of_actual_involutions
    G hexact hAlg a b ha hb hab ha₂ hb₂ hComm
  let J := frameLibrary G V hV
  let f : K G →* PU2 := (inUnaryFrameProjective V).toMonoidHom.comp (K G).subtype
  have hKJ : K J = (K G).map (inUnaryFrameProjective V).toMonoidHom := by
    change K (frameLibrary G V hV) = _
    rw [← H_eq_K_of_exact (hasExactUnaryCharacters_frameLibrary G V hV hexact),
      H_frameLibrary,H_eq_K_of_exact hexact] <;> rfl
  have hfMem (u : K G) : f u ∈ K J := by
    rw [hKJ]
    exact ⟨u.val,u.property,rfl⟩
  have hz : zQ ∈ K J := by
    change projectivize (ofFrame physicalZFrame) ∈ K J
    rw [← hza]
    exact hfMem a
  have hx : xQ ∈ K J := by
    change projectivize (ofFrame physicalXFrame) ∈ K J
    rw [← hxb]
    exact hfMem b
  have htZ₀ : t*a*t⁻¹ = b := by
    simpa only [a,b,t,map_mul,map_inv] using congrArg e.symm threeCycle_conj_Z
  have htX₀ : t*b*t⁻¹ = a*b := by
    simpa only [a,b,t,map_mul,map_inv] using congrArg e.symm threeCycle_conj_X
  have htZ : f t*zQ*(f t)⁻¹ = xQ := by
    have h := congrArg f htZ₀
    simpa only [map_mul,map_inv,show f a = zQ from hza,show f b = xQ from hxb] using h
  have htX : f t*xQ*(f t)⁻¹ = zQ*xQ := by
    have h := congrArg f htX₀
    simpa only [map_mul,map_inv,show f a = zQ from hza,show f b = xQ from hxb] using h
  have hCommDiff (p : PU2) (h : f t*p*(f t)⁻¹ = rQ*p*rQ⁻¹) :
      Commute (rQ⁻¹*f t) p := by
    show (rQ⁻¹*f t)*p = p*(rQ⁻¹*f t)
    calc
      _ = rQ⁻¹*(f t*p*(f t)⁻¹)*f t := by group
      _ = rQ⁻¹*(rQ*p*rQ⁻¹)*f t := by rw [h]
      _ = _ := by group
  have hDiff : rQ⁻¹*f t ∈ K J := mem_of_commuting_projective_axes (K J) hz hx
    (hCommDiff zQ (htZ.trans physical_rotation_cycles_axes.1.symm))
    (hCommDiff xQ (htX.trans physical_rotation_cycles_axes.2.symm))
  have hr : rQ ∈ K J := by
    have h := mul_mem (hfMem t) (inv_mem hDiff)
    have he : f t*(rQ⁻¹*f t)⁻¹ = rQ := by group
    exact he ▸ h
  let S := binaryTetrahedralGroup.map projectivize
  have hzS : zQ ∈ S := by
    refine ⟨tetrahedralHalfTurn 3,Subgroup.subset_closure (by simp [binaryTetrahedralGenerators]),?_⟩
    symm
    exact (projectivize_eq_iff _ _).mpr ⟨Complex.I,Complex.I_ne_zero,rfl⟩
  have hxS : xQ ∈ S := by
    refine ⟨tetrahedralHalfTurn 1,Subgroup.subset_closure (by simp [binaryTetrahedralGenerators]),?_⟩
    symm
    exact (projectivize_eq_iff _ _).mpr ⟨Complex.I,Complex.I_ne_zero,rfl⟩
  have hrS : rQ ∈ S :=
    ⟨tetrahedralThirdTurn,Subgroup.subset_closure (by simp [binaryTetrahedralGenerators]),rfl⟩
  have hdS : rQ⁻¹*f t ∈ S := mem_of_commuting_projective_axes S hzS hxS
    (hCommDiff zQ (htZ.trans physical_rotation_cycles_axes.1.symm))
    (hCommDiff xQ (htX.trans physical_rotation_cycles_axes.2.symm))
  have htS : f t ∈ S := by
    have he := S.mul_mem hrS hdS
    simpa only [←mul_assoc,mul_inv_cancel,one_mul] using he
  have hMap (u : K G) : f u ∈ S := by
    obtain ⟨i,j,hij⟩ := alternatingFour_axis_normalForms (e u)
    let f' := f.comp e.symm.toMonoidHom
    have hF := congrArg f' hij
    change f (e.symm (e u)) =
      f' ((![1,doubleSwapZ,doubleSwapX,doubleSwapZ*doubleSwapX] : Fin 4 → A4) i * threeCycle^j.val) at hF
    rw [e.symm_apply_apply,map_mul,map_pow] at hF
    have hi : f' ((![1,doubleSwapZ,doubleSwapX,doubleSwapZ*doubleSwapX] : Fin 4 → A4) i) ∈ S := by
      fin_cases i
      · change f' 1 ∈ S
        rw [map_one]
        exact S.one_mem
      · change f a ∈ S
        exact hza.symm ▸ hzS
      · change f b ∈ S
        exact hxb.symm ▸ hxS
      · change f' (doubleSwapZ*doubleSwapX) ∈ S
        rw [map_mul]
        exact S.mul_mem (hza.symm ▸ hzS) (hxb.symm ▸ hxS)
    rw [hF]
    exact S.mul_mem hi (S.pow_mem htS _)
  refine ⟨V,hV,hz,hx,hr,?_⟩
  change H J ≤ S
  rw [H_eq_K_of_exact (hasExactUnaryCharacters_frameLibrary G V hV hexact),hKJ]
  rintro q ⟨u,hu,rfl⟩
  exact hMap ⟨u,hu⟩

/-- The three literal physical tetrahedral generators are exact on the
library in one common algebraic frame. -/
theorem exists_algebraic_tetrahedral_generators_of_actual (G : GateLibrary)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* A4)
    (hAlg : ∀ A : lift G, AlgebraicMatrix (matrix A.val)) :
    ∃ (V : UnaryFrame) (hV : AlgebraicFrame V),
      projectivize (ofFrame physicalZFrame) ∈ K (frameLibrary G V hV) ∧
      projectivize (ofFrame physicalXFrame) ∈ K (frameLibrary G V hV) ∧
      projectivize (ofFrame physicalRotationFrame) ∈ K (frameLibrary G V hV) := by
  obtain ⟨V,hV,hz,hx,hr,_⟩ := exists_algebraic_tetrahedral_image_of_actual G hexact e hAlg
  exact ⟨V,hV,hz,hx,hr⟩

/-- The original finite (A_4) residual library has an algebraic
physical frame in which every native gate is tetrahedrally fixed. -/
theorem exists_algebraic_tetrahedral_frame_of_residual (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* A4) :
    ∃ (V : UnaryFrame) (hV : AlgebraicFrame V),
      ∀ g : Fin G.size, Fixed ((frameLibrary G V hV).matrix g) := by
  obtain ⟨V,hV,hz,hx,hr⟩ := exists_algebraic_tetrahedral_generators_of_actual G hexact e
    (lift_entries_algebraic hf hm hexact)
  let J := frameLibrary G V hV
  refine ⟨V,hV,fun g => ?_⟩
  exact ⟨commute_tensorPower_of_exact_frame J physicalXFrame hx g,
    commute_tensorPower_of_exact_frame J physicalZFrame hz g,
    commute_tensorPower_of_exact_frame J physicalRotationFrame hr g⟩

/-- The framed actual (A_4) source has the physical tetrahedral
commutations and the full projective upper containment. -/
theorem exists_algebraic_tetrahedral_frame_image_of_residual (G : GateLibrary)
    (hf : AllWidthsProjectivelyFinite G) (hm : ¬ SatisfiesMonomialCondition G)
    (hexact : HasExactUnaryCharacters G) (e : K G ≃* A4) :
    ∃ (V : UnaryFrame) (hV : AlgebraicFrame V),
      (∀ g : Fin G.size, Fixed ((frameLibrary G V hV).matrix g)) ∧
      H (frameLibrary G V hV) ≤ binaryTetrahedralGroup.map projectivize := by
  obtain ⟨V,hV,hz,hx,hr,hUpper⟩ := exists_algebraic_tetrahedral_image_of_actual G hexact e
    (lift_entries_algebraic hf hm hexact)
  let J := frameLibrary G V hV
  refine ⟨V,hV,fun g => ?_,hUpper⟩
  exact ⟨commute_tensorPower_of_exact_frame J physicalXFrame hx g,
    commute_tensorPower_of_exact_frame J physicalZFrame hz g,
    commute_tensorPower_of_exact_frame J physicalRotationFrame hr g⟩

end
end AdditiveDichotomyRebuild.NativeFiniteUnaryAlgebraicTetrahedralFrame
