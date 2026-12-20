import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitiveWeightedRoot
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpPrimitivePointCommute
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedExclusion
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The actual weighted long-root orbit has full projective point dimension
in odd prime fields of order at least seven. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 5300000
set_option backward.isDefEq.respectTransparency false

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The scalar commutant forces the genuine primitive weighted orbit to
have its entire point permutation dimension. -/
theorem psp_primitive_weighted_full_trace_of_component [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation] (T : Module.End ℂ (Mat ι))
    (hT : ∀ g M, conjugationRepresentation (matrixUnitHom ρ) g (T M) =
      T (conjugationRepresentation (matrixUnitHom ρ) g M))
    (hT0 : ∀ M : Mat ι, (∀ z : ℂ, M ≠ z • 1) → T M ≠ 0)
    (hmem : ∀ {F : Type} [Field F] [Fintype F] {r : ℕ}
      (η : MulChar F ℂ) (_ : η (-1) = -1)
      (β : StatedSp r F →* G) (v : LongRootSpace r F),
      T (primitiveWeightedRoot η ρ β v) ∈ W.toSubmodule)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) {K : Type} [Group K]
    (e : A.simpleSubgroup ≃* K) {a p : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (h7 : 7 ≤ p) (hK : LieModel K .PSp a p 1) :
    (finrank ℂ W.toSubmodule : ℂ) = (((p : ℂ)^a)^2-1)/((p : ℂ)-1) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F,_,_,hF,u,b,_,hb,_,_,htr⟩ :=
    psp_prime_field_original_long_root_transport_with_action A e ha hp hp2 (by omega) hK
  let : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = p := Fintype.card_eq_nat_card.trans hF
  have : CharP F p := finite_field_prime_power_characteristic hp (k := 1) le_rfl (by simpa using hF)
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have he := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) he
    omega
  obtain ⟨η,hη,hη1,hηneg,hηκ⟩ := exists_primitive_root_parameter_character (hFc.symm ▸ h7) h2
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let β := (socleLift A).subtype.comp b
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let σ := W.toRepresentation
  let L (x : X) : W.toSubmodule := ⟨T (primitiveWeightedRoot η ρ β (pointRep x)),
    hmem η hηneg β _⟩
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0,by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  let x₀ : X := SpPoint.ofVec v hv
  have hne : L x₀ ≠ 0 := by
    intro h
    have hval : T (primitiveWeightedRoot η ρ β (pointRep x₀)) = 0 := congrArg Subtype.val h
    apply hT0 _ ?_ hval
    exact primitiveWeightedRoot_not_scalar η hη hη1 ψ hψ ρ hρ β _
      (odd_long_root_noncentral hp hp2 (by omega) A u b hb (pointRep_ne_zero x₀))
  have hG (g : G) (x : X) : ∃ (k : ℂ) (y : X), σ g (L x) = k • L y := by
    obtain ⟨D,_,hD⟩ := htr g
    let w := gspNatural D (pointRep x)
    have hw : w ≠ 0 := by
      intro h
      exact pointRep_ne_zero x ((gspNatural D).injective (h.trans (map_zero _).symm))
    let y := SpPoint.ofVec w hw
    obtain ⟨c,hc⟩ := exists_point_scale w y (by
      change w ∈ (SpPoint.ofVec w hw).line
      rw [line_ofVec]
      exact Submodule.mem_span_singleton_self _)
    have hc0 : c ≠ 0 := fun h => hw (hc.trans (h.symm ▸ zero_smul F _))
    let s : Fˣ := Units.mk0 c hc0
    let m := (multiplier a F D)⁻¹
    refine ⟨(η m)⁻¹ * (squareParameterCharacter η s : ℂ)⁻¹,y,Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) g
      (T (primitiveWeightedRoot η ρ β (pointRep x))) = _ • T (primitiveWeightedRoot η ρ β (pointRep y))
    have hc' : w = (s : F) • pointRep y := hc
    rw [hT, primitiveWeightedRoot_conjugates η ρ β g (pointRep x) w m (hD _),
      hc', primitiveWeightedRoot_smul η ρ β _ s, map_smul, map_smul, smul_smul]
  let U : Subrepresentation σ := ⟨Submodule.span ℂ (Set.range L), by
    intro g z hz
    refine Submodule.span_induction (p := fun z _ => σ g z ∈ Submodule.span ℂ (Set.range L)) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun k _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ k ha) hz
    rintro _ ⟨x,rfl⟩
    obtain ⟨k,y,h⟩ := hG g x
    rw [h]
    exact Submodule.smul_mem _ k (Submodule.subset_span ⟨y,rfl⟩)⟩
  have hU : U ≠ ⊥ := by
    intro h
    apply hne
    have hx : L x₀ ∈ U := Submodule.subset_span ⟨x₀,rfl⟩
    rw [h] at hx
    change L x₀ ∈ (⊥ : Submodule ℂ W.toSubmodule) at hx
    simpa using hx
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hU)
  let c (g : StatedSp a F) (x : X) : Fˣ := Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
  have hc (g : StatedSp a F) (x : X) : spAct g (pointRep x) = (c g x : F) • pointRep (g • x) :=
    spPointScale_spec g x
  have hc1 (x : X) : c 1 x = 1 := Units.ext (spPointScale_one x)
  have hcmul (g h : StatedSp a F) (x : X) : c (g*h) x = c g (h • x)*c h x :=
    Units.ext (spPointScale_mul g h x)
  let k : Fˣ →* ℂˣ := (squareParameterCharacter η)⁻¹
  have hk : ∃ s, (k s)^2 ≠ 1 := by
    obtain ⟨s,hs⟩ := hηκ
    refine ⟨s,?_⟩
    intro he
    change ((squareParameterCharacter η s)⁻¹)^2 = 1 at he
    rw [inv_pow] at he
    exact hs (inv_eq_one.mp he)
  let d (g : StatedSp a F) (x : X) : ℂ := (k (c g x) : ℂ)
  have hd1 (x : X) : d 1 x = 1 := by simp only [d,hc1,map_one,Units.val_one]
  have hdmul (g h : StatedSp a F) (x : X) : d (g*h) x = d g (h • x) * d h x := by
    simp only [d,hcmul,map_mul,Units.val_mul]
  have hd0 (g : StatedSp a F) (x : X) : d g x ≠ 0 := (k (c g x)).ne_zero
  have hS (g : StatedSp a F) (x : X) : σ (β g) (L x) = d g x • L (g • x) := by
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) (β g)
      (T (primitiveWeightedRoot η ρ β (pointRep x))) = d g x • T (primitiveWeightedRoot η ρ β (pointRep (g • x)))
    have ht (t : F) : β g * β (spTransvection (pointRep x) t) * (β g)⁻¹ =
        β (spTransvection (spAct g (pointRep x)) ((1 : Fˣ).val*t)) := by
      rw [show spAct g (pointRep x) = spEnd g (pointRep x) from rfl]
      have he := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj g (pointRep x) t)
      simpa only [map_mul,map_inv,Units.val_one,one_mul] using he
    rw [hT,primitiveWeightedRoot_conjugates η ρ β (β g) _ _ 1 ht, hc,
      primitiveWeightedRoot_smul η ρ β _ (c g x), Units.val_one,map_one,inv_one,one_smul,
      map_smul]
    simp only [d, k, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  obtain ⟨P,hPP,htrP,hPc⟩ := weighted_point_orbit_projection (σ.comp β) L d hd1 hdmul hd0 hS hspan
  obtain ⟨u,hP⟩ := spPoint_primitive_matrix_scalar (by omega : 2 ≤ a) k hk c hc P hPc
  have hu0 : u ≠ 0 := by
    intro h
    have he : P=0 := by rw [hP,h,zero_smul]
    rw [he,Matrix.trace_zero] at htrP
    have hn : (finrank ℂ W.toSubmodule : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨L x₀,hne⟩).ne'
    exact hn htrP.symm
  have hu : u=1 := by
    rw [hP,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] at hPP
    have he := congrArg (fun M : Matrix X X ℂ => M x₀ x₀) hPP
    have hh : u*u=u := by simpa using he
    exact mul_right_cancel₀ hu0 (hh.trans (one_mul u).symm)
  have hCX : (Fintype.card (SpPoint a F) : ℂ) = (((p : ℂ)^a)^2-1)/((p : ℂ)-1) := by
    rw [Fintype.card_eq_nat_card,pointCount_all,pointCount,hF,show 2*a=a*2 by omega,pow_mul]
  rw [hP,hu,one_smul,Matrix.trace_one,hCX] at htrP
  exact htrP.symm

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
