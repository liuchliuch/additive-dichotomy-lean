import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinarySignedGram
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSpBinaryTransvectionPairs

/-! The actual binary symplectic long-root Gram obstruction at degree
equal to two to the natural rank. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.Open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open NativeClassTwoOperatorSystemRepresentatives NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- An actual irreducible small form constituent cannot contain the
literal binary root averages at degree 2^a. -/
theorem no_binary_psp_at_same_rank_dyadic_degree
    {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (hW : 1 < finrank ℂ W.toSubmodule)
    (hWBound : 2*(finrank ℂ W.toSubmodule+1) ≤ Fintype.card ι*(Fintype.card ι+1))
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {a : ℕ}
      (β : StatedSp a F →* G) (v : LongRootSpace a F),
      (traceFree (rootAverage ρ β v)).val ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {a : ℕ} (ha : 4 ≤ a)
    (hd : Fintype.card ι=2^a) (hK : LieModel A.simpleSubgroup .PSp a 2 1) : False := by
  classical
  have hQ := psp_binary_actual_projective_eq_socle A (MulEquiv.refl _) (by omega) hK
  obtain ⟨F,_,_,hF,u,b,hb,hqinj⟩ :=
    psp_even_actual_perfect_lift A (MulEquiv.refl _) (by omega) le_rfl (by omega) hK
  have : CharP F 2 := finite_field_prime_power_characteristic Nat.prime_two le_rfl hF
  rw [pow_one] at hF
  let : Fintype F := Fintype.ofFinite F
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let β := (socleLift A).subtype.comp b.toMonoidHom
  let π := QuotientGroup.mk' (Subgroup.center G)
  let η := ρ.comp β
  let τ := MultiplicityBellForms.representation η
  let r (x : X) := binaryPointRoot x
  let R (x : X) : Mat ι := (η (r x)).val
  let D := Fintype.card ι
  have hD16 : 16 ≤ D := by
    rw [show D=2^a from hd]
    exact (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) ha)
  have hD0 : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchar (s : StatedSp a F) : τ.character s=Matrix.trace (η s).val := by
    change LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' (η s).val) = _
    rw [Matrix.trace_toLin'_eq]
  have hTracePair (s t : X) : Matrix.trace (R s*R t)=τ.character (r s*r t) := by
    rw [hchar,map_mul η]
    rfl
  have hproj (s : StatedSp a F) : (socleLiftProjection A (b s)).val=π (β s) := rfl
  have hβ_noncentral (s : StatedSp a F) (hs : s ≠ 1) : β s ∉ Subgroup.center G := by
    intro hc
    have hp : socleLiftProjection A (b s)=1 := by
      apply Subtype.ext
      rw [hproj]
      exact (QuotientGroup.eq_one_iff _).mpr hc
    have hq : QuotientGroup.mk' (spScalars a F) s=1 := by
      rw [←hb]
      change u (socleLiftProjection A (b s))=1
      rw [hp,map_one]
    exact hs (hqinj (hq.trans (map_one _).symm))
  have hNonScalar (s : StatedSp a F) (hs : s ≠ 1) (z : ℂ) :
      (η s).val ≠ z • (1:Mat ι) := by
    intro h
    apply hβ_noncentral s hs
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply hρ
    rw [map_mul,map_mul]
    apply Subtype.ext
    change (ρ g).val*(η s).val=(η s).val*(ρ g).val
    rw [h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  have hDet (s : StatedSp a F) : (η s).val.det=1 := by
    let : Group.IsPerfect (socleLift A) := socleLift_perfect A
    let L := (Unitary.toUnits.comp ρ).comp (socleLift A).subtype
    let C : socleLift A →* ℂˣ := Matrix.GeneralLinearGroup.det.comp L
    have hC : C (b s) = 1 := MonoidHom.mem_ker.mp
      (Abelianization.commutator_subset_ker C (by
        rw [Group.IsPerfect.commutator_eq_top]
        exact Subgroup.mem_top _))
    exact congrArg Units.val hC
  obtain ⟨x₀,y₀,hxy,hOrth,hp₂,hpne⟩ := exists_binary_point_orthogonal_involution_pair hF (by omega : 2 ≤ a)
  let : Nonempty X := ⟨x₀⟩
  obtain ⟨_,⟨x₁,y₁,hx₁y₁,hOpp⟩⟩ := (symplectic_projective_orbits (r:=a) (K:=F)).2.2.2 (by omega)
  let s₀ := r x₀*r y₀
  let m := τ s₀
  have hm₂ : m^2=1 := by change τ s₀^2=1; rw [←map_pow,hp₂,map_one]
  have hm_det : m.det=1 := by
    change (Matrix.toLin' (η s₀).val).det=1
    rw [LinearMap.det_toLin',hDet]
  have hm_neq (z : ℂ) : m ≠ z • (1:Module.End ℂ (ι → ℂ)) := by
    intro he
    change Matrix.toLin' (η s₀).val = z • (1 : Module.End ℂ (ι → ℂ)) at he
    apply hNonScalar s₀ hpne z
    apply Matrix.toLin'.injective
    simpa only [map_smul,Matrix.toLin'_one,←Module.End.one_eq_id] using he
  obtain ⟨c₂,hc₂,hc₂pos,hc₂lt,hc₂mod⟩ := det_one_involution_integral_trace m hm₂ hm_det
    (by simpa only [one_smul] using hm_neq 1)
    (by
      intro he
      apply hm_neq (-1)
      rw [he]
      apply LinearMap.ext
      intro v
      funext i
      change -(v i) = (-1 : ℂ) * v i
      exact (neg_one_mul (v i)).symm)
  rw [Module.finrank_fintype_fun_eq_card] at hc₂pos hc₂lt hc₂mod
  let c₃ := τ.character (r x₁*r y₁)
  have hr₂ (x : X) : (r x)^2=1 := longRoot_pow_prime _ _
  have hrt₂ : (τ (r x₀))^2=1 := by rw [←map_pow,hr₂,map_one]
  let t : ℤ := (D:ℤ)-2*(finrank ℂ (Module.End.eigenspace (τ (r x₀)) (-1)):ℤ)
  have ht0 : τ.character (r x₀)=(t:ℂ) := by
    change LinearMap.trace ℂ (ι → ℂ) (τ (r x₀)) = (t : ℂ)
    simpa only [t,D,Module.finrank_fintype_fun_eq_card,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_ofNat] using trace_sub_twice_finrank_negative hrt₂
  have hsRoot (s : StatedSp a F) (x : X) : r (s • x)=s*r x*s⁻¹ := binaryPointRoot_smul hF s x
  have htr (x : X) : Matrix.trace (R x)=(t:ℂ) := by
    obtain ⟨s,hs⟩ := exists_smul_eq_point x₀ x
    rw [←hs,show Matrix.trace (R (s • x₀))=τ.character (r (s • x₀)) from (hchar _).symm,
      hsRoot,τ.char_conj,ht0]
  have hPair (x y : X) : Matrix.trace (R x*R y)=
      ((D:ℂ)-(c₂:ℂ))*(if x=y then 1 else 0)+((c₂:ℂ)-c₃)*pointIncidence a F x y+c₃ := by
    have hcov (s : StatedSp a F) (x y : X) :
        Matrix.trace (R (s • x)*R (s • y))=Matrix.trace (R x*R y) := by
      rw [hTracePair,hTracePair,hsRoot,hsRoot,
        show (s*r x*s⁻¹)*(s*r y*s⁻¹)=s*(r x*r y)*s⁻¹ by group,τ.char_conj]
    by_cases hxy' : x=y
    · subst y
      rw [hTracePair,←pow_two,hr₂,τ.char_one,Module.finrank_fintype_fun_eq_card,
        pointIncidence_diag,if_pos rfl,mul_one,mul_one]
      ring
    rw [if_neg hxy',mul_zero,zero_add,pointIncidence_row_apply]
    by_cases hO : SpOrth x y
    · obtain ⟨s,hs₁,hs₂⟩ := ((symplectic_projective_orbits (r:=a) (K:=F)).2.1
        x₀ y₀ x y hxy hxy').mpr ⟨fun _ => hO,fun _ => hOrth⟩
      rw [if_pos hO,mul_one,sub_add_cancel,←hs₁,←hs₂,hcov,hTracePair]
      exact hc₂
    · obtain ⟨s,hs₁,hs₂⟩ := ((symplectic_projective_orbits (r:=a) (K:=F)).2.1
        x₁ y₁ x y hx₁y₁ hxy').mpr ⟨fun h => (hOpp h).elim,fun h => (hO h).elim⟩
      rw [if_neg hO,mul_zero,zero_add,←hs₁,←hs₂,hcov,hTracePair]
  let L (x : X) : W.toSubmodule :=
    (2:ℂ) • ⟨(traceFree (rootAverage ρ β (pointRep x))).val,hmem β (pointRep x)⟩
  have hL (x : X) : (L x).val=R x-((t:ℂ)/(D:ℂ)) • 1 := by
    change (2:ℂ) • (traceFree (rootAverage ρ β (pointRep x))).val = _
    rw [binaryRootAverage_eq_half_one_add hF]
    change (2:ℂ) • ((2:ℂ)⁻¹ • (1+R x) -
      (Matrix.trace ((2:ℂ)⁻¹ • (1+R x))/(D:ℂ)) • 1) = _
    rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,htr]
    simp only [smul_eq_mul,smul_sub,smul_smul,show (2:ℂ)*2⁻¹=1 by norm_num,one_smul]
    have he : (2:ℂ)*(2⁻¹*((D:ℂ)+(t:ℂ))/(D:ℂ)) = 1+(t:ℂ)/(D:ℂ) := by
      field_simp [hD0]
      <;> ring
    rw [he,add_smul,one_smul]
    abel
  have hfor (g : G) : ∃ s : StatedSp a F, π (β s)=π g := by
    have hg : π g ∈ A.simpleSubgroup := hQ.symm ▸ Subgroup.mem_top _
    obtain ⟨y,hy⟩ := socleLiftProjection_surjective A ⟨π g,hg⟩
    obtain ⟨s,rfl⟩ := b.surjective y
    exact ⟨s,(hproj s).symm.trans (congrArg Subtype.val hy)⟩
  have hG (g : G) (s : StatedSp a F) (hg : π (β s)=π g) (x : X) :
      W.toRepresentation g (L x)=L (s • x) := by
    let z := (β s)⁻¹*g
    have hz : z ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp (by
      change π ((β s)⁻¹*g)=1
      rw [map_mul,map_inv,hg,inv_mul_cancel])
    have he : g=β s*z := by dsimp [z]; group
    have hz' : z*β (r x)=β (r x)*z := (Subgroup.mem_center_iff.mp hz (β (r x))).symm
    have h := congrArg (matrixUnitHom ρ) (show g*β (r x)*g⁻¹=β (r (s • x)) by
      rw [hsRoot,map_mul,map_mul,map_inv,he,mul_inv_rev,mul_assoc (β s) z (β (r x)),hz']
      group)
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (L x).val = (L (s • x)).val
    rw [hL,hL,map_sub,map_smul]
    have hOne : conjugationRepresentation (matrixUnitHom ρ) g (1:Mat ι)=1 := by
      change (matrixUnitHom ρ g:Mat ι)*1*(↑(matrixUnitHom ρ g)⁻¹:Mat ι)=1
      rw [mul_one,←Units.val_mul,mul_inv_cancel,Units.val_one]
    rw [hOne]
    congr 1
    have hh := congrArg Units.val h
    change (matrixUnitHom ρ g : Mat ι) * (matrixUnitHom ρ (β (r x)) : Mat ι) *
        (↑(matrixUnitHom ρ g)⁻¹ : Mat ι) =
      (matrixUnitHom ρ (β (r (s • x))) : Mat ι)
    simpa only [map_mul,map_inv,Units.val_mul] using hh
  have hSum : ∑ x, L x=0 := invariant_eq_zero_of_irreducible W.toRepresentation hW _ (by
    intro g
    obtain ⟨s,hs⟩ := hfor g
    rw [map_sum]
    simp only [hG g s hs]
    exact (MulAction.toPerm s).bijective.sum_comp L)
  have hdC : (D:ℂ)=(2:ℂ)^a := by exact_mod_cast hd
  have hcount (k : ℕ) : pointCount F k=(2:ℂ)^k-1 := by
    rw [pointCount,hF,Nat.cast_ofNat,show (2:ℂ)-1=1 by norm_num,div_one]
  have hCard : (Fintype.card X:ℂ)=(D:ℂ)^2-1 := by
    rw [Fintype.card_eq_nat_card,pointCount_all,hcount,show 2*a=a*2 by omega,pow_mul,hdC]
  have hCardN : Fintype.card X=D^2-1 := by
    have hsub : 1 ≤ D^2 := by
      have hpos := pow_pos (by omega : 0 < D) 2
      omega
    exact_mod_cast (show (Fintype.card X:ℂ)=((D^2-1:ℕ):ℂ) by
      rw [Nat.cast_sub hsub,Nat.cast_pow,Nat.cast_one]
      exact hCard)
  have hWsmall : finrank ℂ W.toSubmodule < Fintype.card X-1 := by
    rw [hCardN]
    have hd₂ : 2 ≤ D := by omega
    have hp := Nat.pow_le_pow_left hd₂ 2
    have hl : D*(D+1) < 2*(D^2-1) := by
      have hsub : 1 ≤ D^2 := by omega
      have haux := Nat.sub_add_cancel hsub
      nlinarith
    have he := hWBound.trans_lt hl
    omega
  have hPow (k : ℕ) (hk : k ≤ 2*a) : (2:ℂ)^(2*a-k)=(D:ℂ)^2/(2:ℂ)^k := by
    rw [hdC,←pow_mul,show a*2=(2*a-k)+k by omega,pow_add]
    field_simp
  have hA : pointIncidence a F * pointIncidence a F =
      ((D:ℂ)/2)^2 • (1:Matrix X X ℂ)+((D:ℂ)^2/4-1) • rankThreeAllOnes X := by
    have he := pointIncidence_mul_self (r:=a) (K:=F) (by omega)
    rw [hF,Nat.cast_ofNat,hcount,hPow 2 (by omega)] at he
    rw [show pointAllOnes a F = rankThreeAllOnes X from rfl] at he
    simpa only [show (2:ℂ)^2=4 by norm_num,show ((D:ℂ)/2)^2=(D:ℂ)^2/4 by ring] using he
  have hRow (x : X) : ∑ y, pointIncidence a F x y=(D:ℂ)^2/2-1 := by
    rw [pointIncidence_sum_row,hcount,hPow 1 (by omega),pow_one]
  obtain ⟨⟨ε,hε,hEig⟩,hRowEq⟩ := binary_psp_gram_trace_equations
    (pointIncidence a F) (D:ℂ) hD0 hCard rfl hA hRow W.toSubmodule L hWsmall hSum R _
    _ _ htr hL hPair
  have h8 : (8:ℤ) ∣ (D:ℤ) := by
    rw [show D=2^a from hd,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_dvd_pow 2 (by omega : 3 ≤ a)
  rcases hε with rfl|rfl
  · exact binary_psp_signed_trace_congruence_impossible (D:ℤ) t c₂ c₃ 1
      (by omega) h8 (Or.inl rfl) hc₂pos hc₂lt hc₂mod (by simpa using hEig) (by simpa using hRowEq)
  · exact binary_psp_signed_trace_congruence_impossible (D:ℤ) t c₂ c₃ (-1)
      (by omega) h8 (Or.inr rfl) hc₂pos hc₂lt hc₂mod (by simpa using hEig) (by simpa using hRowEq)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
