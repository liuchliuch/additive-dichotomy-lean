import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedRootLift
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedPolar
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedArithmetic

/-! The signed field-three polar spectrum on the original negative form constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits
open NativeExtraspecialOperatorBasis (Mat MatUnit)
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher Matrix Module
open scoped BigOperators Classical Matrix Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option autoImplicit false

variable {F : Type} [Field F] [Fintype F] (h : UnitaryFieldData 3 1 F) {r ε : ℕ}
local notation "I" => hypIsotropicLines h r ε
local notation "V" => (HypIndex r ε → F)
local notation "B₀" => hypForm h r ε

private theorem inner_linePerm (hr : 1 ≤ r) (hε : ε≤1) (q : hypPSU h r ε) :
    linePerm h hr hε (MulAut.conj q)=hypProjLineAction h r ε q := by
  symm
  letI : MulAction (hypPSU h r ε) I := hypProjLineMulAction (r := r) (ε := ε) h
  apply (eq_linePerm_iff h hr hε (MulAut.conj q) (hypProjLineAction h r ε q)).mpr
  intro L
  rw [← stabilizer_hypProjLine,← stabilizer_hypProjLine]
  exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj q L).symm

private theorem inverse_ne_of_order_three {G : Type*} [Group G] {g : G}
    (hg : g^3=1) (hg₀ : g≠1) : g⁻¹≠g := by
  intro he
  have h₂ : g^2=1 := by
    rw [pow_two]
    exact (congrArg (fun x => x*g) he).symm.trans (inv_mul_cancel g)
  apply hg₀
  rwa [show (3:ℕ)=2+1 by decide,pow_add,h₂,pow_one,one_mul] at hg

private theorem exists_normalized_line_representatives (hr : 2 ≤ r) (L : I) :
    ∃ (M : I) (v : I → V),
      (∀ T : I, v T≠0) ∧ (∀ T : I, B₀ (v T) (v T)=0) ∧
      (∀ T : I, (T : Submodule F V)=F ∙ v T) ∧ B₀ (v L) (v M)=1 := by
  classical
  obtain ⟨M,hM⟩ := exists_nonorthogonal_unitary_line h hr L
  have hne : L≠M := by
    intro he
    apply hM
    rw [← he]
    exact lineOrth_self h L
  choose u hu₀ huI huS using fun T : I =>
    exists_eq_span_of_mem_hypIsotropicLines (r := r) (ε := ε) h
      (L := (T : Submodule F V)) T.property
  let c : F := B₀ (u L) (u M)
  have hc : c≠0 := by
    intro he
    apply hM
    change SubOrtho B₀ (L : Submodule F V) (M : Submodule F V)
    rw [huS L,huS M]
    exact (orth_span_iff (B := B₀) (u L) (u M)).mpr he
  let v (T : I) : V := if T=M then c⁻¹ • u T else u T
  refine ⟨M,v,?_,?_,?_,?_⟩
  · intro T
    by_cases he : T=M <;> simp [v,he,hc,hu₀]
  · intro T
    by_cases he : T=M <;> simp [v,he,huI]
  · intro T
    by_cases he : T=M
    · change (T : Submodule F V)=F ∙ (if T=M then c⁻¹ • u T else u T)
      rw [huS T,if_pos he]
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hc)) _).symm
    · simpa [v,he] using huS T
  · change B₀ (if L=M then c⁻¹ • u L else u L) (if M=M then c⁻¹ • u M else u M)=1
    rw [if_neg hne,if_pos rfl,(B₀ (u L)).map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hc

/-- The sign of two central root lifts is already forced by their quotient images. -/
private theorem root_lift_sign {E Q R Γ : Type*} [Group E] [Group Q] [Group R]
    (π : E →* Q) (u : Q ≃* R) (hcentral : π.ker ≤ Subgroup.center E)
    (hc : Nat.Coprime 3 (Nat.card π.ker)) (emb : E → Γ) (hemb : Function.Injective emb)
    (x y : E) (hx : x^3=1) (hy : y^3=1) (hy₀ : y≠1)
    (positive : Prop) [Decidable positive]
    (hproj : u (π x) = if positive then u (π y) else (u (π y))⁻¹) :
    (if emb x=emb y then (1:ℂ) else -1) = (if positive then (1:ℂ) else -1) := by
  by_cases hpos : positive
  · have hxy : π x=π y := u.injective (by simpa only [if_pos hpos] using hproj)
    have hxy' : x=y := unique_pow_lift hcentral hc hxy hx hy
    rw [if_pos (congrArg emb hxy'),if_pos hpos]
  · have hxy : π x=π (y⁻¹) := u.injective (by simpa only [if_neg hpos,map_inv] using hproj)
    have hy' : (y⁻¹)^3=1 := by rw [inv_pow,hy,inv_one]
    have hxy' : x=y⁻¹ := unique_pow_lift hcentral hc hxy hx hy'
    have hne : emb x≠emb y := fun he =>
      inverse_ne_of_order_three hy hy₀ (hxy'.symm.trans (hemb he))
    rw [if_neg hne,if_neg hpos]

section Projection

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The negative constituent of the actual form action has the signed
unitary line spectrum. Its root orientation is determined by conjugation
of the unique lifts, with no choice of signs from the representation. -/
theorem actual_psu_field_three_negative_projection
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose=(B : Mat ι))
    {s : ℂ} (hs : s=1 ∨ s = -1) (hsB : (B : Mat ι).transpose=s • (B : Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* hypPSU h r ε)
    (hc : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker)) [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (hε : ε≤1) (hn : 5≤2*r+ε) (L : I) :
    ∃ (M : I) (v : I → V) (hv₀ : ∀ T : I, v T≠0)
      (hv : ∀ T : I, B₀ (v T) (v T)=0)
      (hvS : ∀ T : I, (T : Submodule F V)=F ∙ v T)
      (ζ : h.traceZero) (α : G →* MulAut (hypPSU h r ε)) (t : I → socleLift A)
      (P : Matrix I I ℂ),
      (ζ:F)≠0 ∧ B₀ (v L) (v M)=1 ∧
      (∀ T : I, (t T)^3=1 ∧ u (socleLiftProjection A (t T))=
        hypProj h r ε (hypUnitaryRoot h (hv T) ζ)) ∧
      let η : G →* Equiv.Perm I := (linePerm h (show 1≤r by omega) hε).comp α
      let c (g : G) (x : I) : ℂ := if g*(t x).val*g⁻¹=(t (η g x)).val then 1 else -1
      (∀ (g : G) (T : I), g*(t T).val*g⁻¹=(t (η g T)).val ∨
        g*(t T).val*g⁻¹=(t (η g T)).val⁻¹) ∧
      (∀ x : socleLift A, α x.val=MulAut.conj (u (socleLiftProjection A x))) ∧
      (∀ k : hypSU h r ε, ∃ g : G, ∀ T : I, η g T=k • T) ∧
      (∀ (g : G) (k : hypSU h r ε), α g=MulAut.conj (hypProj h r ε k) →
        ∀ T : I, η g T=k • T ∧ c g T=signedUnitaryPointScale h v hv₀ hvS k T) ∧
      P*P=P ∧ P.trace=(Fintype.card ι : ℂ)*((Fintype.card ι:ℂ)-s)/2 ∧
      IsSignedInvariant (signedUnitaryPointScale h v hv₀ hvS) P ∧
      ∀ g : G, LinearMap.trace ℂ (formAntiFixed B)
        ((formAntiFixedSubrep (matrixUnitHom ρ) B hB).toRepresentation g)=
        ∑ x : I, c g (η g⁻¹ x)*P (η g⁻¹ x) x := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty I := ⟨L⟩
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : (socleLift A).Normal := inferInstance
  obtain ⟨M,v,hv₀,hv,hvS,hpair⟩ := exists_normalized_line_representatives h hr L
  obtain ⟨x,hx⟩ := h.exists_bar_ne
  let ζ : h.traceZero := ⟨x-h.bar x,by
    apply (h.mem_traceZero).mpr
    unfold UnitaryFieldData.trace
    rw [map_sub,h.bar_bar]
    ring⟩
  have hζ : (ζ:F)≠0 := sub_ne_zero.mpr hx.symm
  have hr₁ : 1 ≤ r := by omega
  have hn₃ : 3 ≤ 2*r+ε := by omega
  obtain ⟨α,t,ht,hmove,hinner,hact,hInner⟩ := exists_actual_psu_three_root_lifts_with_inner
    h A u hc hr₁ hε hn₃ v hv₀ hv hvS ζ hζ
  let π : socleLift A →* A.simpleSubgroup := socleLiftProjection A
  let η : G →* Equiv.Perm I := (linePerm h hr₁ hε).comp α
  let t₀ (x : I) : G := (t x).val
  let c (g : G) (x : I) : ℂ := if g*t₀ x*g⁻¹=t₀ (η g x) then 1 else -1
  have htProj (T : I) : u (π (t T)) = hypProj h r ε (hypUnitaryRoot h (hv T) ζ) :=
    (ht T).2
  have ht₀ (x : I) : (t₀ x)^3=1 ∧ t₀ x≠1 := by
    refine ⟨congrArg (fun y : socleLift A => (y : G)) (ht x).1,fun he => ?_⟩
    apply hypProjectiveUnitaryRoot_ne_one h (hv₀ x) (hv x) ζ hζ
    have hh : t x=1 := Subtype.ext he
    rw [← htProj x,hh,map_one,map_one]
  have hMove (g : G) (T : I) :
      g*t₀ T*g⁻¹=t₀ (η g T) ∨ g*t₀ T*g⁻¹=(t₀ (η g T))⁻¹ := hmove g T
  obtain ⟨P,hPP,htr,hP,hTrace⟩ := actual_root_difference_signed_projection_with_trace
    ρ B hρ hd hB (s := s) hs hsB hM η t₀ ht₀ hMove
  have hTransport (g : G) (k : hypSU h r ε) (hg : α g=MulAut.conj (hypProj h r ε k)) :
      ∀ T : I, η g T=k • T ∧ c g T=signedUnitaryPointScale h v hv₀ hvS k T := by
    have hgL (T : I) : η g T=k • T := by
      change linePerm h hr₁ hε (α g) T=k • T
      rw [hg,inner_linePerm h hr₁ hε,hypProjLineAction_hypProj_apply]
    intro T
    refine ⟨hgL T,?_⟩
    let M : I := k • T
    let a : F := unitaryPointScale h v hv₀ hvS k T
    let z : socleLift A := MulAut.conjNormal (H := socleLift A) g (t T)
    have hPow : z^3=1 := by dsimp only [z]; rw [← map_pow,(ht T).1,map_one]
    have hGeom : k • v T = a • v M := (unitaryPointScale_spec h v hv₀ hvS k T).2
    have ha : a≠0 := (unitaryPointScale_spec h v hv₀ hvS k T).1
    have hConj : u (π z)=α g (u (π (t T))) := hact g (t T)
    have hImage : u (π z) = if h.norm a=1 then u (π (t M)) else (u (π (t M)))⁻¹ := by
      rw [hConj,hg,htProj T,htProj M]
      exact hypProjectiveUnitaryRoot_inner_sign h (hv T) (hv M) k ha hGeom ζ
    have hNontrivial : t M≠1 := fun he =>
      (ht₀ M).2 (congrArg (fun x : socleLift A => (x : G)) he)
    change (if (z : G)=(t (η g T)).val then (1:ℂ) else -1) =
      (if h.norm a=1 then (1:ℂ) else -1)
    rw [hgL T]
    exact root_lift_sign π u (socleLiftProjection_ker_central A) hc
      (fun x : socleLift A => (x : G)) Subtype.val_injective z (t M) hPow (ht M).1
      hNontrivial (h.norm a=1) hImage
  have hOrbit (k : hypSU h r ε) : ∃ g : G, ∀ T : I, η g T=k • T := by
    obtain ⟨g,hg⟩ := hinner (hypProj h r ε k)
    exact ⟨g,fun T => (hTransport g k hg T).1⟩
  have hP' : IsSignedInvariant (signedUnitaryPointScale h v hv₀ hvS) P := by
    intro k x y
    obtain ⟨g,hg⟩ := hinner (hypProj h r ε k)
    have hx := hTransport g k hg x
    have hy := hTransport g k hg y
    have he : P (η g x) (η g y)=(c g x*c g y)*P x y := hP g x y
    rw [hx.2,hy.2,hx.1,hy.1] at he
    exact he
  refine ⟨M,v,hv₀,hv,hvS,ζ,α,t,P,hζ,hpair,ht,?_⟩
  exact ⟨hMove,hInner,hOrbit,hTransport,hPP,htr,hP',hTrace⟩

/-- The negative constituent of the actual form action has the signed unitary line spectrum. -/
theorem actual_psu_field_three_negative_spectrum
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : MatUnit ι)
    (hB : ∀ g, (ρ g).val*(B : Mat ι)*(ρ g).val.transpose=(B : Mat ι))
    {s : ℂ} (hs : s=1 ∨ s = -1) (hsB : (B : Mat ι).transpose=s • (B : Mat ι))
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (u : A.simpleSubgroup ≃* hypPSU h r ε)
    (hc : Nat.Coprime 3 (Nat.card (socleLiftProjection A).ker))
    (hr : 2 ≤ r) (hε : ε≤1) (hn : 5≤2*r+ε) (L : I) :
    let d := (Fintype.card ι : ℂ)
    let D := d*(d-s)/2
    let N := (Nat.card I : ℂ)
    D=N ∨ 4*D=N ∨ 4*D=3*N := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  letI : Nonempty I := ⟨L⟩
  obtain ⟨M,v,hv₀,_,hvS,_,_,_,P,_,hpair,_,_,_,_,_,hPP,htr,hP,_⟩ :=
    actual_psu_field_three_negative_projection (r := r) (ε := ε) h ρ hρ hd B hB
      (s := s) hs hsB hM A u hc hr hε hn L
  have htr₀ : P.trace≠0 := by
    have hd₀ : (Fintype.card ι : ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    rw [htr]
    apply div_ne_zero (mul_ne_zero hd₀ ?_) (by norm_num)
    rcases hs with rfl | rfl
    · exact sub_ne_zero.mpr (by exact_mod_cast (show Fintype.card ι≠1 by omega))
    · intro he
      have hc : (Fintype.card ι : ℂ)+1=0 := by linear_combination he
      exact (show (Fintype.card ι+1 : ℕ)≠0 by omega) (by exact_mod_cast hc)
  have hcases := unitary_signed_polar_projection_trace (r := r) (ε := ε) h
    v hv₀ hvS hr hε hn L M hpair P hPP htr₀ hP
  rw [htr,Fintype.card_eq_nat_card (α := I)] at hcases
  exact hcases

end Projection

/-- The three signed multiplicities each obstruct divisibility of the
original degree by the defining power. -/
private theorem not_dvd_of_signed_projection {a d N D e s : ℤ}
    (ha : 27≤a) (hN : 8*N=27*a^2+6*e*a-1) (hD : 2*D=d*(d-s))
    (hCases : D=N ∨ 4*D=N ∨ 4*D=3*N) : ¬ a ∣ d := by
  intro hdv
  have hdd : a∣2*D := by rw [hD]; exact hdv.mul_right (d-s)
  have hNot (j : ℤ) (hj₀ : 0<j) (hj₁ : j<a) : ¬ a∣j*(8*N) := by
    intro hj
    have hm : a∣a*(j*(27*a+6*e)) := dvd_mul_right _ _
    have heq : a*(j*(27*a+6*e))-j*(8*N)=j := by linear_combination -j*hN
    have hdv' := dvd_sub hm hj
    rw [heq] at hdv'
    have hz := Int.emod_eq_zero_of_dvd hdv'
    rw [Int.emod_eq_of_lt hj₀.le hj₁] at hz
    omega
  rcases hCases with hCase | hCase | hCase
  · apply hNot 1 (by norm_num) (by omega)
    rw [show 1*(8*N)=4*(2*D) by linear_combination -8*hCase]
    exact hdd.mul_left 4
  · apply hNot 1 (by norm_num) (by omega)
    rw [show 1*(8*N)=16*(2*D) by linear_combination -8*hCase]
    exact hdd.mul_left 16
  · apply hNot 3 (by norm_num) (by omega)
    rw [show 3*(8*N)=16*(2*D) by linear_combination -8*hCase]
    exact hdd.mul_left 16

section WeilDegree

open CFSG.Blueprint
variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Both actual form-adjoint constituents together select the only
possible field-three degree and the sign of the original invariant form. -/
theorem actual_psu_field_three_moment_three_arbitrary_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp₂ : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) :
    B.transpose = (-( (-1 : ℂ)^(m+2))) • B ∧
      (4 : ℤ)*(Fintype.card ι : ℤ)=3^(m+2)-(-1)^(m+2) := by
  classical
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hp₃ : p=3 := by
    have hpp : p≤p^f := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf
    have := hp.two_le
    omega
  subst p
  have hf₁ : f=1 := by
    by_contra he
    have hpow : 3^2≤3^f := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst f
  obtain ⟨⟨B',rfl⟩,hsgn⟩ := moment_three_actual_form_unit_and_sign ρ (by omega) B hB0 hB hM
  obtain ⟨s,hs,hsB⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (B' : Mat ι).transpose=(s:ℂ) • (B' : Mat ι) := by
    rcases hsgn with hh | hh
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one,one_smul] using hh⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul] using hh⟩
  let a := (3:ℤ)^m
  let e := (-1:ℤ)^(m+2)
  have ha : 27≤a := by
    change (27:ℤ) ≤ (3:ℤ)^m
    exact_mod_cast ((by decide : (27:ℕ)≤3^3).trans (Nat.pow_le_pow_right (by decide) hm))
  have he₂ : e^2=1 := by dsimp [e]; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have he : e=1 ∨ e= -1 := mul_self_eq_one_iff.mp (by simpa only [pow_two] using he₂)
  let r := (m+2)/2
  let ε := (m+2)%2
  have hdim : m+2=2*r+ε := by dsimp [r,ε]; omega
  have hr : 2≤r := by dsimp [r]; omega
  have hε : ε≤1 := by dsimp [ε]; omega
  have hn : 5≤2*r+ε := by omega
  obtain ⟨-,F,hField,hFin,hF,⟨j⟩⟩ := hK.statedClassicalModel_of_ne_zero (by omega)
  let : Field F := hField
  letI : Finite F := hFin
  letI : Fintype F := Fintype.ofFinite _
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : CharP F 3 := charP_of_card_eq_prime_pow (f := 2)
    (by rw [← Nat.card_eq_fintype_card,hF]; norm_num)
  let h : UnitaryFieldData 3 1 F := ⟨Nat.prime_three,by decide,by rw [hF]; norm_num⟩
  obtain ⟨u,L,-⟩ := exists_projective_unitary_center_line
    (r := r) (ε := ε) hF h hdim (by omega)
  obtain ⟨b,hbs,hb⟩ := exists_actual_unitary_cover hF A j (by decide) (by decide)
    (by omega) (fun hEq => by have := congrArg Prod.fst hEq; omega)
  have hc := actual_unitary_cover_kernel_coprime hF A j (by decide) b hbs hb
  have hsC : (s : ℂ)=1 ∨ (s : ℂ)= -1 := by rcases hs with rfl | rfl <;> norm_num
  have hsC₂ : (s : ℂ)^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hneg := actual_psu_field_three_negative_spectrum (r := r) (ε := ε) h ρ hρ hd
    B' hB (s := (s : ℂ)) hsC hsB hM A (j.trans u) hc hr hε hn L
  let D' := (finrank ℂ (formAntiFixed B') : ℤ)
  have hD'C : (finrank ℂ (formAntiFixed B') : ℂ)=
      (Fintype.card ι : ℂ)*((Fintype.card ι : ℂ)-(s : ℂ))/2 :=
    finrank_formAntiFixed B' hsC₂ hsB
  have hD' : 2*D'=(Fintype.card ι : ℤ)*((Fintype.card ι : ℤ)-s) := by
    apply Int.cast_injective (α := ℂ)
    dsimp only [D']
    push_cast
    linear_combination 2*hD'C
  letI : Fintype (hypIsotropicLines h r ε) := Fintype.ofFinite _
  letI : Nonempty (hypIsotropicLines h r ε) := ⟨L⟩
  let N := (Nat.card (hypIsotropicLines h r ε) : ℤ)
  have hN : 8*N=27*a^2+6*e*a-1 := by
    have hh := (polarIncidence_field_three (r := r) (ε := ε) h hr (by decide)).1
    rw [Fintype.card_eq_nat_card (α := hypIsotropicLines h r ε),← hdim,
      show m+2-2=m by omega] at hh
    dsimp only [N,a,e]
    exact_mod_cast hh
  have hNC : (Nat.card (hypIsotropicLines h r ε) : ℂ)=(N : ℂ) := by simp [N]
  have hCases : D'=N ∨ 4*D'=N ∨ 4*D'=3*N := by
    dsimp only at hneg
    rw [← hD'C,hNC] at hneg
    dsimp only [D']
    rcases hneg with hh | hh | hh
    · exact Or.inl (by exact_mod_cast hh)
    · exact Or.inr (Or.inl (by exact_mod_cast hh))
    · exact Or.inr (Or.inr (by exact_mod_cast hh))
  have hnd : ¬ (3^1)^m ∣ Fintype.card ι := by
    intro hdv
    apply not_dvd_of_signed_projection ha hN hD' hCases
    have hpowDvd : 3^m ∣ Fintype.card ι := by simpa only [pow_one] using hdv
    dsimp only [a]
    exact_mod_cast hpowDvd
  obtain ⟨s',_,hsB',hDegreePos⟩ :=
    actual_psu_field_three_moment_three_degree ρ hρ hd B' B'.ne_zero hB hM A
      hm (by decide) (by decide) hK (Or.inr hnd)
  have hss : s'=s := by
    apply Int.cast_injective (α := ℂ)
    exact smul_left_injective ℂ B'.ne_zero (hsB'.symm.trans hsB)
  have hpow : (3 : ℤ)^(m+2)=9*a := by
    dsimp only [a]
    rw [pow_add,show (3:ℤ)^2=9 by norm_num,mul_comm]
  have hdEq : (4 : ℤ)*(Fintype.card ι : ℤ)=9*a-3*e-2*s := by
    rw [hss,hpow] at hDegreePos
    exact hDegreePos
  obtain ⟨hSign,hDegree⟩ := field_three_weil_degree_of_signed_spectrum ha he hs hN hdEq hD' hCases
  have hSignC : (s:ℂ) = -((-1:ℂ)^(m+2)) := by exact_mod_cast hSign
  exact ⟨hsB.trans (by rw [hSignC]),by rw [hpow]; exact hDegree⟩

theorem actual_psu_field_three_moment_three_weil_shaped_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3 ≤ Fintype.card ι) (B : Mat ι) (hB0 : B≠0)
    (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp₂ : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f)
    (_hd₂ : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι) :
    B.transpose = (-( (-1 : ℂ)^(m+2))) • B ∧
      (4 : ℤ)*(Fintype.card ι : ℤ)=3^(m+2)-(-1)^(m+2) := by
  exact actual_psu_field_three_moment_three_arbitrary_degree ρ hρ hd B hB0 hB hM A
    hm hp₂ hq hK

/-- The field-three odd unitary socle is excluded in every actual dyadic
fourth-moment-three form action, including the alternating form. -/
theorem no_psu_field_three_of_dyadic_moment_three
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    {j : ℕ} (hj : 2≤j) (hd : Fintype.card ι=2^j)
    (B : Mat ι) (hB0 : B≠0) (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp₂ : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) : False := by
  have hnd : ¬ (p^f)^m ∣ Fintype.card ι := by
    rw [hd,hq]
    intro hdiv
    have he := Nat.prime_three.dvd_of_dvd_pow
      ((dvd_pow_self 3 (by omega : m≠0)).trans hdiv)
    norm_num at he
  have hd₀ : 3≤Fintype.card ι := by
    rw [hd]
    exact (by decide : 3≤(2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hj)
  obtain ⟨_,hD⟩ := actual_psu_field_three_moment_three_weil_shaped_degree ρ hρ hd₀ B hB0
    hB hM A hm hp₂ hq hK (Or.inr hnd)
  rw [hd,Nat.cast_pow,Nat.cast_ofNat] at hD
  exact field_three_weil_degree_not_dyadic (n := m+2) (j := j)
    (by omega) (by omega) hD

/-- Both original odd dihedral dimension residues exclude field order
three in the actual symmetric form constituent. -/
theorem no_psu_field_three_symmetric_of_dihedral_degree
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (hd : 3≤Fintype.card ι) (hOdd : Odd (Fintype.card ι)) {k : ℕ}
    (hsector : 3*Fintype.card ι=2^k+1 ∨ 3*Fintype.card ι+1=2^k)
    (B : Mat ι) (hB0 : B≠0) (hB : ∀ g, (ρ g).val*B*(ρ g).val.transpose=B)
    (hSym : B.transpose=B) (hM : FiniteMoment.fourthMoment (fun g => (ρ g).val)=3)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {m p f : ℕ} (hm : 3 ≤ m) (hp₂ : p≠2) (hq : p^f=3)
    (hK : LieModel A.simpleSubgroup .PSU (m+2) p f) : False := by
  obtain ⟨hs,hD⟩ := actual_psu_field_three_moment_three_weil_shaped_degree ρ hρ hd B hB0
    hB hM A hm hp₂ hq hK (Or.inl hOdd)
  have hnOdd : Odd (m+2) := by
    rcases Nat.even_or_odd (m+2) with he | ho
    · exfalso
      have he' : -((-1:ℂ)^(m+2))=1 := smul_left_injective ℂ hB0 (by
        change (-((-1:ℂ)^(m+2))) • B = (1:ℂ) • B
        rw [← hs,hSym,one_smul])
      rw [he.neg_one_pow] at he'
      norm_num at he'
    · exact ho
  rw [hnOdd.neg_one_pow] at hD
  have hD' : 4*Fintype.card ι=3^(m+2)+1 := by exact_mod_cast (by linarith :
    (4:ℤ)*(Fintype.card ι : ℤ)=3^(m+2)+1)
  exact field_three_weil_degree_not_dihedral (n := m+2) (k := k) (d := Fintype.card ι)
    (by omega) hnOdd hD' hsector

end WeilDegree

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
