import AdditiveDichotomyRebuild.GroupCommutatorBounds
import AdditiveDichotomyRebuild.CleanEndpointBlocks

/-! Perturbing the actual unitary factors in a group commutator gains the
distance of the other factor from identity. All finite-dimensional matrix
specializations below use the genuine Euclidean Hilbert operator norm. -/
namespace AdditiveDichotomyRebuild.UnitaryCommutatorStability
open GateSemantics
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section CStar
variable {R : Type*} [NormedRing R] [StarRing R] [CStarRing R]

/-- The four literal factors use exact adjoints of the given unitaries. -/
def commutator (U V : R) : R := U*V*star U*star V

omit [CStarRing R] in
theorem commutator_mem_unitary {U V : R} (hU : U∈unitary R) (hV : V∈unitary R) :
    commutator U V∈unitary R :=
  (unitary R).mul_mem ((unitary R).mul_mem ((unitary R).mul_mem hU hV)
    (Unitary.star_mem hU)) (Unitary.star_mem hV)

/-- Two unitary conjugations have a Lipschitz constant proportional to the
norm of the conjugated operator. There is no bound on the ambient dimension. -/
theorem conjugation_perturbation {U U' : R} (hU : U∈unitary R) (hU' : U'∈unitary R)
    (X : R) : ‖U*X*star U-U'*X*star U'‖ ≤ 2*‖U-U'‖*‖X‖ := by
  have he : U*X*star U-U'*X*star U' =
      (U-U')*X*star U + U'*(X*(star U-star U')) := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖(U-U')*X*star U‖+‖U'*(X*(star U-star U'))‖ := norm_add_le _ _
    _ = ‖(U-U')*X‖+‖X*(star U-star U')‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
        CStarRing.norm_mem_unitary_mul _ hU']
    _ ≤ ‖U-U'‖*‖X‖+‖X‖*‖U-U'‖ := by
      have hn : ‖star U-star U'‖=‖U-U'‖ := by rw [← star_sub,norm_star]
      exact add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq (by rw [hn]))
    _ = _ := by ring

/-- The identity part cancels by U U† = U' U'† = I. This is the
cancellation that removes the otherwise spurious first-order factor error. -/
theorem commutator_change_left {U U' V : R}
    (hU : U∈unitary R) (hU' : U'∈unitary R) (hV : V∈unitary R) :
    ‖commutator U V-commutator U' V‖ ≤ 2*‖U-U'‖*‖V-1‖ := by
  have hu : U*(V-1)*star U=U*V*star U-1 := by
    rw [mul_sub,sub_mul,mul_one,Unitary.mul_star_self_of_mem hU]
  have hu' : U'*(V-1)*star U'=U'*V*star U'-1 := by
    rw [mul_sub,sub_mul,mul_one,Unitary.mul_star_self_of_mem hU']
  have he : commutator U V-commutator U' V =
      (U*(V-1)*star U-U'*(V-1)*star U')*star V := by
    rw [hu,hu']
    unfold commutator
    noncomm_ring
  rw [he,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV)]
  exact conjugation_perturbation hU hU' (V-1)

theorem commutator_change_right {U V V' : R}
    (hU : U∈unitary R) (hV : V∈unitary R) (hV' : V'∈unitary R) :
    ‖commutator U V-commutator U V'‖ ≤ 2*‖V-V'‖*‖U-1‖ := by
  have hv : V*(star U-1)*star V=V*star U*star V-1 := by
    rw [mul_sub,sub_mul,mul_one,Unitary.mul_star_self_of_mem hV]
  have hv' : V'*(star U-1)*star V'=V'*star U*star V'-1 := by
    rw [mul_sub,sub_mul,mul_one,Unitary.mul_star_self_of_mem hV']
  have he : commutator U V-commutator U V' =
      U*(V*(star U-1)*star V-V'*(star U-1)*star V') := by
    rw [hv,hv']
    unfold commutator
    noncomm_ring
  have hn : ‖star U-1‖=‖U-1‖ := by
    simpa only [star_sub,star_one] using norm_star (U-1)
  rw [he,CStarRing.norm_mem_unitary_mul _ hU]
  simpa only [hn] using conjugation_perturbation hV hV' (star U-1)

/-- The requested actual-factor perturbation estimate, with explicit
constant two and the mixed second-order error term. -/
theorem commutator_perturbation {U V U' V' : R}
    (hU : U∈unitary R) (hV : V∈unitary R)
    (hU' : U'∈unitary R) (hV' : V'∈unitary R) :
    ‖commutator U V-commutator U' V'‖ ≤
      2*(‖U-U'‖*‖V-1‖ + ‖V-V'‖*‖U-1‖ + ‖U-U'‖*‖V-V'‖) := by
  have hu' : ‖U'-1‖ ≤ ‖U-U'‖+‖U-1‖ := by
    calc
      ‖U'-1‖ = ‖(U'-U)+(U-1)‖ := by congr 1; abel
      _ ≤ ‖U'-U‖+‖U-1‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev U' U]
  calc
    _ = ‖(commutator U V-commutator U' V)+(commutator U' V-commutator U' V')‖ := by
      congr 1
      abel
    _ ≤ ‖commutator U V-commutator U' V‖+‖commutator U' V-commutator U' V'‖ := norm_add_le _ _
    _ ≤ 2*‖U-U'‖*‖V-1‖ + 2*‖V-V'‖*‖U'-1‖ :=
      add_le_add (commutator_change_left hU hU' hV) (commutator_change_right hU' hV hV')
    _ ≤ 2*‖U-U'‖*‖V-1‖ + 2*‖V-V'‖*(‖U-U'‖+‖U-1‖) := by gcongr
    _ = _ := by ring

theorem commutator_perturbation_budget {U V U' V' : R}
    (hU : U∈unitary R) (hV : V∈unitary R)
    (hU' : U'∈unitary R) (hV' : V'∈unitary R)
    {eU eV rU rV : ℝ} (heU : ‖U-U'‖≤eU) (heV : ‖V-V'‖≤eV)
    (hrU : ‖U-1‖≤rU) (hrV : ‖V-1‖≤rV) :
    ‖commutator U V-commutator U' V'‖ ≤ 2*(eU*rV+eV*rU+eU*eV) := by
  apply (commutator_perturbation hU hV hU' hV').trans
  have heU0 := (norm_nonneg (U-U')).trans heU
  have heV0 := (norm_nonneg (V-V')).trans heV
  have hrU0 := (norm_nonneg (U-1)).trans hrU
  have hrV0 := (norm_nonneg (V-1)).trans hrV
  gcongr

/-- Factor accuracy δ and original factors K√δ from identity give the
Solovay–Kitaev gain δ√δ = δ^(3/2), with no perturbation oracle. -/
theorem commutator_perturbation_sqrt {U V U' V' : R}
    (hU : U∈unitary R) (hV : V∈unitary R)
    (hU' : U'∈unitary R) (hV' : V'∈unitary R)
    {δ K : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (_hK : 0≤K)
    (heU : ‖U-U'‖≤δ) (heV : ‖V-V'‖≤δ)
    (hrU : ‖U-1‖≤K*Real.sqrt δ) (hrV : ‖V-1‖≤K*Real.sqrt δ) :
    ‖commutator U V-commutator U' V'‖ ≤ (4*K+2)*δ*Real.sqrt δ := by
  have hs : δ≤Real.sqrt δ := by
    have hs0 := Real.sqrt_nonneg δ
    have hs2 := Real.sq_sqrt hδ
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  apply (commutator_perturbation_budget hU hV hU' hV' heU heV hrU hrV).trans
  have hm := mul_le_mul_of_nonneg_left hs hδ
  nlinarith

/-- An ordered finite product, including its zero-length value. -/
def orderedProduct (F : ℕ→R) : ℕ→R
  | 0 => 1
  | h+1 => orderedProduct F h * F h

omit [CStarRing R] in
theorem orderedProduct_mem_unitary (F : ℕ→R) (hF : ∀j,F j∈unitary R) (h : ℕ) :
    orderedProduct F h∈unitary R := by
  induction h with
  | zero => exact (unitary R).one_mem
  | succ h ih => exact (unitary R).mul_mem ih (hF h)

/-- Exact unitary factors telescope with unit coefficient in front of
each error; the order is the same in both literal products. -/
theorem orderedProduct_perturbation (F F' : ℕ→R)
    (hF : ∀j,F j∈unitary R) (hF' : ∀j,F' j∈unitary R) (h : ℕ) :
    ‖orderedProduct F h-orderedProduct F' h‖ ≤ ∑j∈Finset.range h,‖F j-F' j‖ := by
  induction h with
  | zero => simp [orderedProduct]
  | succ h ih =>
    have he : orderedProduct F (h+1)-orderedProduct F' (h+1) =
        (orderedProduct F h-orderedProduct F' h)*F h +
          orderedProduct F' h*(F h-F' h) := by
      simp only [orderedProduct]
      noncomm_ring
    rw [he,Finset.sum_range_succ]
    calc
      _ ≤ ‖(orderedProduct F h-orderedProduct F' h)*F h‖+
          ‖orderedProduct F' h*(F h-F' h)‖ := norm_add_le _ _
      _ = ‖orderedProduct F h-orderedProduct F' h‖+‖F h-F' h‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ (hF h),
          CStarRing.norm_mem_unitary_mul _ (orderedProduct_mem_unitary F' hF' h)]
      _ ≤ _ := add_le_add ih le_rfl

theorem commutator_product_perturbation (U V U' V' : ℕ→R)
    (hU : ∀j,U j∈unitary R) (hV : ∀j,V j∈unitary R)
    (hU' : ∀j,U' j∈unitary R) (hV' : ∀j,V' j∈unitary R) (h : ℕ) :
    ‖orderedProduct (fun j=>commutator (U j) (V j)) h-
      orderedProduct (fun j=>commutator (U' j) (V' j)) h‖ ≤
      ∑j∈Finset.range h,2*(‖U j-U' j‖*‖V j-1‖+
        ‖V j-V' j‖*‖U j-1‖+‖U j-U' j‖*‖V j-V' j‖) := by
  apply (orderedProduct_perturbation _ _ (fun j=>commutator_mem_unitary (hU j) (hV j))
    (fun j=>commutator_mem_unitary (hU' j) (hV' j)) h).trans
  exact Finset.sum_le_sum (fun j _=>commutator_perturbation (hU j) (hV j) (hU' j) (hV' j))

theorem commutator_product_perturbation_sqrt (U V U' V' : ℕ→R)
    (hU : ∀j,U j∈unitary R) (hV : ∀j,V j∈unitary R)
    (hU' : ∀j,U' j∈unitary R) (hV' : ∀j,V' j∈unitary R)
    {δ K : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hK : 0≤K)
    (heU : ∀j,‖U j-U' j‖≤δ) (heV : ∀j,‖V j-V' j‖≤δ)
    (hrU : ∀j,‖U j-1‖≤K*Real.sqrt δ) (hrV : ∀j,‖V j-1‖≤K*Real.sqrt δ) (h : ℕ) :
    ‖orderedProduct (fun j=>commutator (U j) (V j)) h-
      orderedProduct (fun j=>commutator (U' j) (V' j)) h‖ ≤
      (h:ℝ)*(4*K+2)*δ*Real.sqrt δ := by
  apply (orderedProduct_perturbation _ _ (fun j=>commutator_mem_unitary (hU j) (hV j))
    (fun j=>commutator_mem_unitary (hU' j) (hV' j)) h).trans
  calc
    _ ≤ ∑j∈Finset.range h,(4*K+2)*δ*Real.sqrt δ := Finset.sum_le_sum (fun j _=>
      commutator_perturbation_sqrt (hU j) (hV j) (hU' j) (hV' j)
        hδ hδ1 hK (heU j) (heV j) (hrU j) (hrV j))
    _ = _ := by simp; ring

end CStar

section Matrices
variable {D : Type*} [Fintype D] [DecidableEq D]

def matrixCommutator (U V : Matrix D D ℂ) : Matrix D D ℂ :=
  U*V*U.conjTranspose*V.conjTranspose

/-- Genuine L² operator norm, through the fixed Euclidean Hilbert action. -/
def l2OperatorNorm (A : Matrix D D ℂ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=D) A : WeakCompressionBounds.Operator D)‖

/-- The norm is explicitly the L² operator norm of the original matrix,
not the default entrywise matrix norm. -/
theorem matrix_commutator_perturbation {U V U' V' : Matrix D D ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) (hU' : IsUnitary U') (hV' : IsUnitary V') :
    l2OperatorNorm (matrixCommutator U V-matrixCommutator U' V') ≤
      2*(l2OperatorNorm (U-U')*l2OperatorNorm (V-1)+
        l2OperatorNorm (V-V')*l2OperatorNorm (U-1)+
        l2OperatorNorm (U-U')*l2OperatorNorm (V-V')) := by
  let Φ : Matrix D D ℂ ≃⋆ₐ[ℂ] WeakCompressionBounds.Operator D :=
    Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=D)
  have hn (A B : Matrix D D ℂ) : l2OperatorNorm (A-B)=‖Φ A-Φ B‖ := by
    change ‖Φ (A-B)‖=‖Φ A-Φ B‖
    rw [map_sub]
  have hc (A B : Matrix D D ℂ) : Φ (matrixCommutator A B)=commutator (Φ A) (Φ B) := by
    change Φ (A*B*star A*star B)=Φ A*Φ B*star (Φ A)*star (Φ B)
    rw [map_mul,map_mul,map_mul,map_star,map_star]
  have hu : Φ U∈unitary (WeakCompressionBounds.Operator D) :=
    CleanEndpointBlocks.toEuclideanCLM_mem_unitary hU
  have hv : Φ V∈unitary (WeakCompressionBounds.Operator D) :=
    CleanEndpointBlocks.toEuclideanCLM_mem_unitary hV
  have hu' : Φ U'∈unitary (WeakCompressionBounds.Operator D) :=
    CleanEndpointBlocks.toEuclideanCLM_mem_unitary hU'
  have hv' : Φ V'∈unitary (WeakCompressionBounds.Operator D) :=
    CleanEndpointBlocks.toEuclideanCLM_mem_unitary hV'
  calc
    _ = ‖commutator (Φ U) (Φ V)-commutator (Φ U') (Φ V')‖ := by rw [hn,hc,hc]
    _ ≤ 2*(‖Φ U-Φ U'‖*‖Φ V-1‖+‖Φ V-Φ V'‖*‖Φ U-1‖+‖Φ U-Φ U'‖*‖Φ V-Φ V'‖) :=
      commutator_perturbation hu hv hu' hv'
    _ = _ := by rw [hn,hn,hn,hn,map_one]

end Matrices
end
end AdditiveDichotomyRebuild.UnitaryCommutatorStability
