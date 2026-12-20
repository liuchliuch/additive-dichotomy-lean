import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigher
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherAugmentation

/-! The field-three polar trace equations on the original represented constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives
open CFSG.Blueprint CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.LieType.BorelTits CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

private theorem field_three_trace_of_stabilized_vector
    {G W : Type*} [Group G] [Finite G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {F : Type} [Field F] {p f r ε : ℕ} (h : UnitaryFieldData p f F)
    (hr : 2 ≤ r) (hq : p^f=3) (σ : Representation ℂ G W) [IsIrreducible σ]
    (hW : 1 < finrank ℂ W) (L₀ : hypIsotropicLines h r ε)
    (η : G →* Equiv.Perm (hypIsotropicLines h r ε)) (v : W) (hv : v≠0)
    (hfix : ∀ g : G, η g L₀=L₀ → σ g v=v)
    (hnormalizer : ∀ g : G, η g ∈ lineNormalizer h r ε)
    (hinner : ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q) :
    let n := 2*r+ε
    let a := (3 : ℤ)^(n-2)
    let e := (-1 : ℤ)^n
    let N := (Nat.card (hypIsotropicLines h r ε) : ℤ)
    let D := (finrank ℂ W : ℤ)
    8*N=27*a^2+6*e*a-1 ∧
      (4*D=N-1+9*e*a ∨ 4*D=3*(N-1)-9*e*a) := by
  classical
  let I := hypIsotropicLines h r ε
  letI : Finite F := h.finite
  letI : Fintype I := Fintype.ofFinite _
  letI : Nonempty I := ⟨L₀⟩
  letI : MulAction G I :=
    { smul := fun g x => η g x
      one_smul := fun x => by change η 1 x=x; rw [map_one]; rfl
      mul_smul := fun g k x => by change η (g*k) x = η g (η k x); rw [map_mul]; rfl }
  have htrans (L : I) : ∃ g : G, η g L₀=L := by
    obtain ⟨M₀,hM₀⟩ := exists_nonorthogonal_unitary_line h hr L₀
    obtain ⟨M,hM⟩ := exists_nonorthogonal_unitary_line h hr L
    have hne₀ : L₀≠M₀ := fun he => hM₀ (he ▸ lineOrth_self h L₀)
    have hne : L≠M := fun he => hM (he ▸ lineOrth_self h L)
    obtain ⟨u,hu,-⟩ := (hyp_pair_orbits h hne₀ hne).mpr (iff_of_false hM₀ hM)
    obtain ⟨g,hg⟩ := hinner (hypProj h r ε u)
    exact ⟨g,by rwa [hg,hypProjLineAction_hypProj_apply]⟩
  choose a ha using htrans
  let T : I → W := fun L => σ (a L) v
  have hT (g : G) (L : I) : T (η g L)=σ g (T L) := by
    let k := a (η g L)
    let b := g*a L
    have hs : η (k⁻¹*b) L₀ = L₀ := by
      rw [map_mul,map_inv]
      change (η k)⁻¹ (η b L₀)=L₀
      have hh : η b L₀ = η k L₀ := by
        change η (g*a L) L₀ = η (a (η g L)) L₀
        rw [map_mul]
        change η g (η (a L) L₀) = η (a (η g L)) L₀
        rw [ha,ha]
      rw [hh]
      exact (η k).symm_apply_apply _
    have hf := hfix _ hs
    change σ k v=σ g (σ (a L) v)
    calc
      σ k v = σ k (σ (k⁻¹*b) v) := by rw [hf]
      _ = σ (k*(k⁻¹*b)) v :=
        (congrArg (fun T : Module.End ℂ W => T v) (map_mul σ k (k⁻¹*b))).symm
      _ = σ b v := by rw [mul_inv_cancel_left]
      _ = σ g (σ (a L) v) := by rw [show b=g*a L from rfl,map_mul]; rfl
  have hT₀ : T L₀=v := hfix _ (ha L₀)
  have hTv : T L₀≠0 := hT₀.symm ▸ hv
  have hspan := span_eq_top_of_irreducible_orbit σ hTv T
    (fun g => ⟨η g L₀,hT g L₀⟩)
  have hsum : ∑ L : I, T L=0 := invariant_eq_zero_of_irreducible σ hW _ (by
    intro g
    simp_rw [map_sum,← hT]
    exact Equiv.sum_comp (η g) T)
  obtain ⟨P,hPP,hPc,hPt,hP⟩ := point_orbit_projection σ T hT hspan hsum
  have hP' (g : hypSU h r ε) (x y : I) : P (g • x) (g • y)=P x y := by
    obtain ⟨u,hu⟩ := hinner (hypProj h r ε g)
    have he (L : I) : η u L=g • L := by
      rw [hu,hypProjLineAction_hypProj_apply]
    have hPu := hP u x y
    change P (η u x) (η u y)=P x y at hPu
    simpa only [he] using hPu
  obtain ⟨hN,hcases⟩ := field_three_polar_projection_eqs h hr hq P hP' hPP hPc hPt (by omega)
  have hcols : ∃ x y z : I, y≠x ∧ z≠x ∧ polarIncidence h y x=1 ∧ polarIncidence h z x=0 := by
    obtain ⟨x,y,hxy,hy⟩ :=
      (polarIncidence_field_three (r := r) (ε := ε) h hr hq).2.2.2.2.1
    obtain ⟨z,hz⟩ := exists_nonorthogonal_unitary_line h hr x
    refine ⟨x,y,z,hxy.symm,fun he => hz (he.symm ▸ lineOrth_self h x),?_,?_⟩
    · rwa [polarIncidence_swap h y x]
    · rw [polarIncidence_swap h z x]
      simp [polarIncidence,hz]
  have hA (g : G) (x y : I) : polarIncidence h (η g x) (η g y)=polarIncidence h x y := by
    have he := (unitary_normalizer_preserves_orthogonality.{0} h hr).1
      (η g) (hnormalizer g) x y
    change polarIncidence h (η g x) (η g y)=_
    simp [polarIncidence,← he]
  have hnotenough := finrank_ne_full_polar_augmentation σ T hT hspan hsum
    (polarIncidence h) _ hA (polarIncidence_sum_row h hr) hcols
  simpa only [Fintype.card_eq_nat_card] using And.intro hN (hcases.resolve_left hnotenough)

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The actual invariant form in fourth moment three yields the exact
field-three polar dimensions on the same represented socle. -/
theorem actual_psu_field_three_moment_three_spectrum
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp2 : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hodd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) :
    let a := (3 : ℤ)^m
    let e := (-1 : ℤ)^(m+2)
    let d := (Fintype.card ι : ℤ)
    2*3^m ≤ Fintype.card ι ∧
      ∃ N D s : ℤ, (s=1 ∨ s = -1) ∧ B.transpose=(s : ℂ) • B ∧ 2*(D+1)=d*(d+s) ∧
        8*N=27*a^2+6*e*a-1 ∧
        (4*D=N-1+9*e*a ∨ 4*D=3*(N-1)-9*e*a) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨u,rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hM
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s = -1) ∧ (u : Mat ι).transpose = (s : ℂ) • (u : Mat ι) := by
    rcases hsgn with hs | hs
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hs⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hs⟩
  have hsC : (s : ℂ)=1 ∨ (s : ℂ) = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC2 : (s : ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  let W := formFixedTracelessSubrep (matrixUnitHom ρ) u hB
  have : IsIrreducible W.toRepresentation :=
    formFixedTraceless_irreducible_of_moment_three ρ hd u hsC hsB hB hM
  have hD : 2*((finrank ℂ W.toSubmodule : ℤ)+1) =
      (Fintype.card ι : ℤ)*((Fintype.card ι : ℤ)+s) := by
    apply Int.cast_injective (α := ℂ)
    push_cast
    change (2 : ℂ) * ((finrank ℂ (formFixedTraceless u) : ℂ)+1) =
      (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ)+(s : ℂ))
    rw [finrank_formFixedTraceless u hsC2 hsB]
    ring
  have hW : 1 < finrank ℂ W.toSubmodule := by
    have hh : (3:ℤ)≤Fintype.card ι := by exact_mod_cast hd
    have hpos := mul_nonneg (show 0 ≤ (Fintype.card ι : ℤ)-3 by omega)
      (show 0 ≤ (Fintype.card ι : ℤ)+2 by omega)
    have hh' : (1 : ℤ) < finrank ℂ W.toSubmodule := by
      rcases hs with rfl | rfl <;> nlinarith
    exact_mod_cast hh'
  obtain ⟨⟨hp,hf,-,-⟩,F,hField,hFin,hF,⟨e⟩⟩ := hK.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  let : Finite F := hFin
  let : Fintype F := Fintype.ofFinite F
  let : Fact p.Prime := ⟨hp⟩
  let : CharP F p := charP_of_card_eq_prime_pow (f := f*2)
    (by rw [← Nat.card_eq_fintype_card,hF,← pow_mul])
  let h : UnitaryFieldData p f F := ⟨hp,hf,by rw [hF,← pow_mul,mul_comm f 2]⟩
  let r := (m+2)/2
  let ε := (m+2)%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hε : ε≤1 := by dsimp [ε]; omega
  obtain ⟨j,L,hL⟩ := exists_projective_unitary_center_line hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover hF A e hf hp2 (by omega)
    (fun he => by have := congrArg Prod.fst he; omega)
  let Z := center0 (unitaryInvolution F p f) (unitaryInvolution_involutive hF) (m := m)
  have hbase : Set.range (fun z : Z => (e.trans j) (socleLiftProjection A (b z.val))) =
      lineRootElements h L := by
    change Set.range (fun z : Z => j ((e.toMonoidHom.comp ((socleLiftProjection A).comp b)) z.val)) = _
    rw [hb]
    exact hL
  obtain ⟨hdeg,η,v,hv,hfix,hnormalizer,hinner⟩ := actual_unitary_component_stabilizer hF h ρ hρ A e
    (e.trans j) L b hbs hb hbase hf hp2 (by omega) (by omega) hε (by omega) hodd W (by
      letI : Fintype Z := Fintype.ofFinite _
      apply (mem_formFixedTraceless u _).mpr
      refine ⟨(traceFree _).property,?_⟩
      let M := representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))
      change formAdjoint u (M-(Matrix.trace M / (Fintype.card ι : ℂ)) • 1) = _
      rw [map_sub,map_smul,formAdjoint_one,show formAdjoint u M=M from
        representedRootAverage_formAdjoint ρ _ u hB]
      rfl)
  obtain ⟨hN,htrace⟩ := field_three_trace_of_stabilized_vector h hr hq W.toRepresentation hW
    L η v hv hfix hnormalizer hinner
  rw [hq] at hdeg
  refine ⟨by simpa using hdeg,Nat.card (hypIsotropicLines h r ε),finrank ℂ W.toSubmodule,s,
    hs,hsB,hD,?_,?_⟩
  · simpa only [← hdim,show m+2-2=m by omega] using hN
  · simpa only [← hdim,show m+2-2=m by omega] using htrace

/-- The actual field-three moment-three spectrum leaves a single exact
degree equation, with the sign coming from the original invariant form. -/
theorem actual_psu_field_three_moment_three_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp2 : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hodd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) :
    ∃ s : ℤ, (s=1 ∨ s = -1) ∧ B.transpose=(s : ℂ) • B ∧
      (4 : ℤ)*(Fintype.card ι : ℤ)=3^(m+2)-3*(-1)^(m+2)-2*s := by
  obtain ⟨hlow,N,D,s,hs,hsB,hD,hN,hsp⟩ :=
    actual_psu_field_three_moment_three_spectrum ρ hρ hd B hB0 hB hM A hm hp2 hq hK hodd
  have ha : (9 : ℤ) ≤ 3^m := by
    exact_mod_cast ((by decide : (9:ℕ)≤3^2).trans (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ m)))
  have he2 : (((-1 : ℤ)^(m+2))^2)=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have he : (-1 : ℤ)^(m+2)=1 ∨ (-1 : ℤ)^(m+2) = -1 := by
    exact mul_self_eq_one_iff.mp (by simpa only [pow_two] using he2)
  have heq := field_three_degree_of_line_spectrum ha (by exact_mod_cast hlow)
    he hs hN hD hsp
  exact ⟨s,hs,hsB,by rw [pow_add]; norm_num; nlinarith [heq]⟩

/-- A symmetric field-three degree is necessarily odd. The modulo-eight
comparison works in both parities of the natural unitary dimension. -/
theorem field_three_symmetric_degree_odd {n d : ℕ}
    (hd : (4 : ℤ)*(d : ℤ)=3^n-3*(-1)^n-2) : Odd d := by
  have hpow (k : ℕ) : ((-1 : ℤ)^k = 1 ∧ (3 : ℤ)^k % 8 = 1) ∨
      ((-1 : ℤ)^k = -1 ∧ (3 : ℤ)^k % 8 = 3) := by
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rcases ih with ⟨hs,hv⟩ | ⟨hs,hv⟩
      · right
        constructor
        · rw [pow_succ,hs]; norm_num
        · rw [pow_succ,Int.mul_emod,hv]; norm_num
      · left
        constructor
        · rw [pow_succ,hs]; norm_num
        · rw [pow_succ,Int.mul_emod,hv]; norm_num
  rcases Nat.even_or_odd d with ⟨k,hk⟩ | ho
  · exfalso
    have hk' : (d : ℤ) = 2*(k : ℤ) := by exact_mod_cast (by omega : d=2*k)
    have hzero : ((4 : ℤ)*(d : ℤ))%8=0 := by
      rw [hk',← mul_assoc,show (4:ℤ)*2=8 by norm_num,Int.mul_emod]
      norm_num
    have hmod := congrArg (fun x : ℤ => x%8) hd
    change ((4 : ℤ)*(d : ℤ))%8=(3^n-3*(-1)^n-2)%8 at hmod
    rw [hzero,Int.sub_emod,Int.sub_emod (3^n)] at hmod
    rcases hpow n with ⟨he,hv⟩ | ⟨he,hv⟩ <;> norm_num [he,hv] at hmod
  · exact ho

/-- The symmetric actual field-three form has odd degree whenever the
long-root average is nonscalar. -/
theorem actual_psu_field_three_symmetric_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hSym : B.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp2 : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (hodd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) :
    (4 : ℤ)*(Fintype.card ι : ℤ)=3^(m+2)-3*(-1)^(m+2)-2 := by
  obtain ⟨s,hs,hsB,hdegree⟩ :=
    actual_psu_field_three_moment_three_degree ρ hρ hd B hB0 hB hM A hm hp2 hq hK hodd
  have hse : (s : ℂ)=1 := smul_left_injective ℂ hB0 (by
    change (s : ℂ) • B=(1 : ℂ) • B
    rw [← hsB,hSym,one_smul])
  have hse' : s=1 := by exact_mod_cast hse
  rw [hse'] at hdegree
  linarith

theorem no_psu_field_three_symmetric_dyadic
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 2 ≤ j) (hd : Fintype.card ι=2^j)
    (B : Mat ι) (hB0 : B≠0) (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hSym : B.transpose=B) (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp2 : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) : False := by
  have hnd : ¬ (p^f)^m ∣ Fintype.card ι := by
    rw [hq,hd]
    intro hdiv
    have he := Nat.prime_three.dvd_of_dvd_pow
      ((dvd_pow_self 3 (by omega : m≠0)).trans hdiv)
    norm_num at he
  have hd₀ : 3 ≤ Fintype.card ι := by
    rw [hd]
    exact (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hj)
  have hdegree := actual_psu_field_three_symmetric_degree ρ hρ hd₀ B hB0 hB hSym hM A
    hm hp2 hq hK (Or.inr hnd)
  have he : Even (Fintype.card ι) := by
    rw [hd,even_iff_two_dvd]
    exact dvd_pow_self _ (by omega)
  exact (Nat.not_odd_iff_even.mpr he) (field_three_symmetric_degree_odd hdegree)

theorem no_psu_field_three_odd_rank_unary_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (hodd : Odd (Fintype.card ι)) {k : ℕ}
    (hsector : 3*Fintype.card ι=2^k+1)
    (B : Mat ι) (hB0 : B≠0) (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hSym : B.transpose=B) (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hn : Odd (m+2)) (hp2 : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) : False := by
  have he := actual_psu_field_three_symmetric_degree ρ hρ hd B hB0 hB hSym hM A
    hm hp2 hq hK (Or.inl hodd)
  rw [hn.neg_one_pow] at he
  have hd' : (4 : ℤ)*(Fintype.card ι : ℤ)=3^(m+2)+1 := by linarith
  exact field_three_weil_shaped_degree_not_odd_unary (by omega) hn (by exact_mod_cast hd') hsector

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
