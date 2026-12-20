import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUWeilLocal
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUPairJordan
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSULinePair
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrbitGram
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentUnitaryLineCoefficients

/-! The bilinear trace Gram matrix fixes the product trace of two
nonorthogonal unitary transvections. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativePauliMomentOrbits NativeExtraspecialOperatorBasis NativeClassTwoOperatorSystemRepresentatives
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open Module Representation NativeResidualAlmostSimple CFSG.Blueprint
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

private theorem pair_trace_algebra {d a x s : ℂ} (hd : d ≠ 0) (hx : x ≠ 0)
    (hD : d^2-1 ≠ 0) (hparam : x=s*a) (hsign : s=1 ∨ s= -1)
    (hdegree : 3*d=4*a-s) :
    let τ := d-2*a
    let k := 1+4*(x^2+x-2)/6
    τ^2/d + (d-τ^2/d) * ((2/(3*x))*(k-x))/(d^2-1) = 3*a-2*d := by
  dsimp only
  field_simp [hd,hx,hD]
  rcases hsign with h | h
  · subst s
    have h' : d = (4*a-1)/3 := by linear_combination hdegree/3
    rw [hparam,h']
    ring
  · subst s
    have h' : d = (4*a+1)/3 := by linear_combination hdegree/3
    rw [hparam,h']
    ring

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

theorem trace_traceFree_mul [Nonempty ι] (T U : Mat ι) :
    Matrix.trace ((traceFree T).val*(traceFree U).val) =
      Matrix.trace (T*U) - T.trace*U.trace/(Fintype.card ι:ℂ) := by
  have hd : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [traceFree, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,smul_eq_mul]
  field_simp [hd]
  ring

/-- The universal Gram formula of the actual line-transvection family. -/
def psuLineGramFormula {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F)
    [DecidableEq (UnitaryLines h r ε)] (d : ℕ) :
    Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ :=
  let X := UnitaryLines h r ε
  let x := unitaryLineParameter r ε
  let v := (Nat.card X:ℂ)
  let k := 1+4*(x^2+x-2)/6
  let τ := (d:ℂ)-2*(2:ℂ)^(2*r+ε-2)
  let c := v*((d:ℂ)-τ^2/d)/((d:ℂ)^2-1)
  c • ((2/3:ℂ) • 1 - (2/(3*x)) • unitaryLineIncidence h r ε +
    ((2/(3*x))*(k-x)/v) • rankThreeAllOnes X) + (τ^2/d) • rankThreeAllOnes X

/-- Moment two fixes the entire transvection Gram matrix, including the
product trace of a nonorthogonal pair. -/
theorem psu_two_moment_two_line_gram_and_pair_trace
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r)
    [DecidableEq (UnitaryLines h r ε)]
    (hdegree : 3*(Fintype.card ι:ℤ) = (2:ℤ)^(2*r+ε)-(-1)^(2*r+ε))
    (T : UnitaryLines h r ε → G) (η : G →* Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1)
    (hTtr : ∀ L, Matrix.trace (ρ (T L)).val = (Fintype.card ι:ℂ)-2*(2:ℂ)^(2*r+ε-2))
    (hG : ∀ g L, g*T L*g⁻¹=T (η g L))
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q)
    (L M : UnitaryLines h r ε) (hLM : ¬ LineOrth h L M) :
    (fun i j => Matrix.trace ((ρ (T i)).val*(ρ (T j)).val) :
      Matrix (UnitaryLines h r ε) (UnitaryLines h r ε) ℂ) = psuLineGramFormula h (Fintype.card ι) ∧
    Matrix.trace ((ρ (T L)).val*(ρ (T M)).val) =
      3*(2:ℂ)^(2*r+ε-2)-2*(Fintype.card ι:ℂ) := by
  classical
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let X := UnitaryLines h r ε
  let _ : Nonempty X := ⟨L⟩
  let _ : Finite F := h.finite
  let _ : Fintype X := Fintype.ofFinite _
  let _ : MulAction G X :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x = x; rw [map_one]; rfl
      mul_smul := fun g y x => by change η (g*y) x = η g (η y x); rw [map_mul]; rfl }
  let d := (Fintype.card ι:ℂ)
  let n := 2*r+ε
  let a := (2:ℂ)^(n-2)
  let s := (-1:ℂ)^n
  let x := unitaryLineParameter r ε
  let k := 1+4*(x^2+x-2)/6
  let τ := d-2*a
  let v := (Fintype.card X:ℂ)
  have hd₀ : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv₀ : v ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha₀ : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hx₀ : x ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : s*s=1 := by dsimp [s]; rw [←pow_add,←two_mul,pow_mul]; norm_num
  have hsign : s=1 ∨ s= -1 := mul_self_eq_one_iff.mp hs
  have hxs : x=s*a := by
    dsimp only [x,a,s,n,unitaryLineParameter]
    rw [show (-2:ℂ)=(-1)*2 by norm_num,mul_pow]
    conv_rhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num
  have hpow : (2:ℤ)^(2*r+ε) = 4*(2:ℤ)^(2*r+ε-2) := by
    conv_lhs => rw [show 2*r+ε=2+(2*r+ε-2) by omega,pow_add]
    norm_num
  rw [hpow] at hdegree
  have hde : 3*d=4*a-s := by dsimp only [d,a,n,s]; exact_mod_cast hdegree
  have hda : d-a ≠ 0 := by
    have ha₂ : (2:ℤ) ≤ (2:ℤ)^(2*r+ε-2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show 1 ≤ 2*r+ε-2 by omega)
    have hs₂ : ((-1:ℤ)^(2*r+ε))^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    have hlt : (2:ℤ)^(2*r+ε-2) < (Fintype.card ι:ℤ) := by nlinarith
    have hne : (Fintype.card ι:ℤ)-(2:ℤ)^(2*r+ε-2) ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
    dsimp only [d,a,n]
    exact_mod_cast hne
  have hD : d^2-1 ≠ 0 := by
    have hlt : 1 < Fintype.card ι ^ 2 := by have := Nat.pow_le_pow_left hd 2; omega
    have hm : (1:ℤ) < (Fintype.card ι:ℤ)^2 := by exact_mod_cast hlt
    dsimp only [d]
    exact_mod_cast (sub_ne_zero.mpr hm.ne.symm : (Fintype.card ι:ℤ)^2-1≠0)
  have hdiag₀ : d-τ^2/d ≠ 0 := by
    have he : d-τ^2/d = 4*a*(d-a)/d := by dsimp only [τ]; field_simp [hd₀]; ring
    rw [he]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha₀) hda) hd₀
  let R (i : X) : Mat ι := (ρ (T i)).val
  have hR₂ (i : X) : (R i)^2=1 := by
    let f := (Units.coeHom (Mat ι)).comp (matrixUnitHom ρ)
    change (f (T i))^2=1
    rw [←map_pow,hT₂,map_one]
  let W := traceZeroSubrepresentation (matrixUnitHom ρ)
  let σ := W.toRepresentation
  let _ : Representation.IsIrreducible σ := traceZero_irreducible ρ hd hm
  let E (i : X) : TraceZero ι := traceFree (R i)
  let B (i : X) : TraceZero ι →ₗ[ℂ] ℂ :=
    { toFun := fun M => Matrix.trace ((E i).val*M.val)
      map_add' := fun M N => by simp [Matrix.mul_add,Matrix.trace_add]
      map_smul' := fun c M => by simp [Matrix.trace_smul] }
  have hE (g : G) (i : X) : E (g • i : X) = σ g (E i) := by
    change E (η g i) = σ g (E i)
    apply Subtype.ext
    change (traceFree (ρ (T (η g i))).val).val =
      conjugationRepresentation (matrixUnitHom ρ) g (traceFree (ρ (T i)).val).val
    rw [traceFree_conjugation,psu_matrix_conj ρ g (T i) _ (hG g i)]
  have hB (g : G) (i : X) (N : TraceZero ι) : B (g • i) (σ g N)=B i N := by
    let U := matrixUnitHom ρ g
    rw [show B (g • i) (σ g N) = Matrix.trace ((E (g • i)).val*(σ g N).val) from rfl,hE]
    change Matrix.trace (((U : Mat ι)*(E i).val*(↑U⁻¹:Mat ι))*
      ((U:Mat ι)*N.val*(↑U⁻¹:Mat ι))) = Matrix.trace ((E i).val*N.val)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑U⁻¹ : Mat ι) (U : Mat ι) (N.val*(↑U⁻¹ : Mat ι)),
      Units.inv_mul,Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using Matrix.trace_units_conj U ((E i).val*N.val)
  have hW : 1 < finrank ℂ (TraceZero ι) := by
    rw [finrank_traceZero]
    have := Nat.pow_le_pow_left hd 2
    omega
  have hsum : ∑ i, E i=0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    simp_rw [map_sum,←hE]
    exact Equiv.sum_comp (η g) E)
  let K : Matrix X X ℂ := fun i j => B i (E j)
  have hK (i j : X) : K i j = Matrix.trace (R i*R j)-τ^2/d := by
    change Matrix.trace ((traceFree (R i)).val*(traceFree (R j)).val) = _
    rw [trace_traceFree_mul,show (R i).trace=τ from hTtr i,show (R j).trace=τ from hTtr j,pow_two]
  have hdiag (i : X) : K i i=d-τ^2/d := by rw [hK,←pow_two,hR₂,Matrix.trace_one]
  have htrace : K.trace=v*(d-τ^2/d) := by
    simp only [Matrix.trace,Matrix.diag,hdiag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v]
  obtain ⟨c,hc,htr,hPP,hPJ,hPt,hP⟩ := orbitGram_projection σ E B hE hB hsum
    (show K.trace ≠ 0 by rw [htrace]; exact mul_ne_zero hv₀ hdiag₀)
  have hdim : (finrank ℂ (TraceZero ι):ℂ)=d^2-1 := by
    rw [finrank_traceZero,Nat.cast_sub (by have := Nat.pow_le_pow_left hd 2; omega)]
    simp [d]
  let P : Matrix X X ℂ := c⁻¹ • K
  have hP' (g : hypSU h r ε) (i j : X) : P (g • i) (g • j)=P i j := by
    obtain ⟨y,hy⟩ := hinner (hypProj h r ε g)
    have he (t : X) : (y • t : X) = g • t := by
      change η y t = g • t
      rw [hy,hypProjLineAction_hypProj_apply]
    have hh : P (y • i : X) (y • j : X) = P i j := hP y i j
    rw [he,he] at hh
    exact hh
  have hp : P L M = (2/(3*x))*(k-x)/v :=
    unitaryLine_projection_nonorthogonal_entry h hr P hP' hPP hPJ hd (hPt.trans hdim) L M hLM
  have hc' : c=v*(d-τ^2/d)/(d^2-1) := by
    apply (eq_div_iff hD).mpr
    calc
      c*(d^2-1) = K.trace := by
        rw [←hdim]
        exact (show K.trace=c*(finrank ℂ (TraceZero ι):ℂ) from htr).symm
      _ = v*(d-τ^2/d) := htrace
  have hGram : (fun i j => Matrix.trace (R i * R j) : Matrix X X ℂ) =
      psuLineGramFormula h (Fintype.card ι) := by
    have hPf := unitaryLine_projection_moment_two_formula h hr P hP' hPP hPJ hd
      (hPt.trans hdim) L M hLM
    have hK' : K = c • P := by
      change K=c • (c⁻¹ • K)
      rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
    have hraw : (fun i j => Matrix.trace (R i*R j) : Matrix X X ℂ) =
        K+(τ^2/d) • rankThreeAllOnes X := by
      ext i j
      change Matrix.trace (R i*R j)=K i j+(τ^2/d)*1
      rw [hK]
      ring
    have hvNat : v=(Nat.card X:ℂ) := by rw [Nat.card_eq_fintype_card]
    rw [hraw,hK',hPf,hc']
    dsimp only [psuLineGramFormula]
    rw [show (Nat.card (UnitaryLines h r ε):ℂ) = (Fintype.card X:ℂ) from hvNat.symm]
  refine ⟨hGram,?_⟩
  have hg : K L M = (d-τ^2/d)*((2/(3*x))*(k-x))/(d^2-1) := by
    change c⁻¹ * K L M = _ at hp
    have hg' := congrArg (fun z : ℂ => c*z) hp
    change c*(c⁻¹*K L M)=c*((2/(3*x))*(k-x)/v) at hg'
    rw [←mul_assoc,mul_inv_cancel₀ hc,one_mul,hc'] at hg'
    rw [hg']
    field_simp [hv₀,hD,hx₀]
  have he := pair_trace_algebra hd₀ hx₀ hD hxs hsign hde
  change τ^2/d + (d-τ^2/d)*((2/(3*x))*(k-x))/(d^2-1) = 3*a-2*d at he
  have hKL := hK L M
  rw [hg] at hKL
  change (R L*R M).trace=3*a-2*d
  linear_combination he - hKL

/-- An equivariant family of actual unitary transvection lifts with the
radical trace has its nonorthogonal pair trace forced by moment two. -/
theorem psu_two_moment_two_nonorthogonal_pair_trace
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    {F : Type} [Field F] {r ε : ℕ} (h : UnitaryFieldData 2 1 F) (hr : 2 ≤ r)
    (hdegree : 3*(Fintype.card ι:ℤ) = (2:ℤ)^(2*r+ε)-(-1)^(2*r+ε))
    (T : UnitaryLines h r ε → G) (η : G →* Equiv.Perm (UnitaryLines h r ε))
    (hT₂ : ∀ L, T L^2=1)
    (hTtr : ∀ L, Matrix.trace (ρ (T L)).val = (Fintype.card ι:ℂ)-2*(2:ℂ)^(2*r+ε-2))
    (hG : ∀ g L, g*T L*g⁻¹=T (η g L))
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q)
    (L M : UnitaryLines h r ε) (hLM : ¬ LineOrth h L M) :
    Matrix.trace ((ρ (T L)).val*(ρ (T M)).val) =
      3*(2:ℂ)^(2*r+ε-2)-2*(Fintype.card ι:ℂ) := by
  classical
  exact (psu_two_moment_two_line_gram_and_pair_trace ρ hd hm h hr hdegree
    T η hT₂ hTtr hG hinner L M hLM).2

/-- For the actual lifts provided by the simple unitary socle, the full
nonorthogonal Jordan relation holds on the original matrix source. -/
theorem psu_two_moment_two_actual_nonorthogonal_jordan
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 2 ≤ Fintype.card ι) (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) = 2)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {r ε : ℕ} (hε : ε ≤ 1)
    (hn : 8 ≤ 2*r+ε) (hK : LieModel K .PSU (2*r+ε) 2 1) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (h : UnitaryFieldData 2 1 F),
      ∃ (u : A.simpleSubgroup ≃* hypPSU h r ε) (T : UnitaryLines h r ε → socleLift A),
        (∀ L, T L^2=1 ∧ u (socleLiftProjection A (T L)) =
          hypProjectiveLineTransvection h (by omega : 3 ≤ 2*r+ε) L) ∧
        ∀ L M, ¬ LineOrth h L M →
          let t := (ρ (T L).val).val
          let z := (ρ (T M).val).val
          t*z+z*t = -(1:Mat ι)-t-z-t*z*t := by
  obtain ⟨F,_,_,h,u,T,η,hT,hG,hinner⟩ :=
    psu_two_actual_line_transvections_with_lift A e (by omega : 1 ≤ r) hε hn hK
  have hdegree := psu_two_moment_two_exact_degree ρ hρ hd hm A e hn hK
  let f := (socleLift A).subtype
  have hT₂ (L : UnitaryLines h r ε) : (T L).val^2=1 := congrArg Subtype.val (hT L).1
  have htrace (L : UnitaryLines h r ε) :
      Matrix.trace (ρ (T L).val).val = (Fintype.card ι:ℂ)-2*(2:ℂ)^(2*r+ε-2) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩ :=
      psu_two_moment_two_radical_trace ρ hρ hd hm A e h hn hK u L (T L) (hT L).1 (hT L).2.2
    exact he
  refine ⟨F,inferInstance,inferInstance,h,u,T,fun L => ⟨(hT L).1,(hT L).2.2⟩,?_⟩
  intro L M hLM
  have hpair := psu_two_moment_two_nonorthogonal_pair_trace ρ hd hm h (by omega)
    hdegree (fun L => (T L).val) η hT₂ htrace hG hinner L M hLM
  have hcube := psu_two_lifted_linePair_cube A e h hn hK u hLM
    (hT L).1 (hT M).1 (hT L).2.2 (hT M).2.2
  let ψ := (Units.coeHom (Mat ι)).comp ((matrixUnitHom ρ).comp f)
  have hcv (L : UnitaryLines h r ε) : ψ (T L) = (ρ (T L).val).val := rfl
  have hsq (L : UnitaryLines h r ε) : ψ (T L)*ψ (T L)=1 := by
    rw [←map_mul,←pow_two,(hT L).1,map_one]
  have hc : (ψ (T L)*ψ (T M))^3=1 := by rw [←map_mul,←map_pow,hcube,map_one]
  simpa only [hcv] using unitary_pair_jordan_of_traces (ψ (T L)) (ψ (T M)) (hsq L) (hsq M) hc
    ((2:ℂ)^(2*r+ε-2)) (htrace L) (htrace M) hpair

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
