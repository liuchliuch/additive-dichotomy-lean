import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpFieldWeightedDegree
import CFSG.FeitThompson.Representations.DirectSumOfSubrepresentations

/-! The field automorphisms permute the twists of the primitive root
weight. Every irreducible coordinate of their span over the symplectic
group has the full projective-point dimension. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.Classical CFSG.RankThree.PartOne.KCSpFull
open NativeResidualAlmostSimple NativePauliMomentOrbits NativeExtraspecialOperatorBasis
open NativeClassTwoOperatorSystemRepresentatives Representation Module
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

private theorem span_eq_top_of_irreducible_scaled_images {S I V : Type*} [Group S]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ S V) [IsIrreducible σ]
    (L : I → V) {x₀ : I} (hne : L x₀ ≠ 0)
    (hL : ∀ g x, ∃ (c : ℂ) (y : I), σ g (L x) = c • L y) :
    Submodule.span ℂ (Set.range L) = ⊤ := by
  let U : Subrepresentation σ := ⟨Submodule.span ℂ (Set.range L), by
    intro g z hz
    refine Submodule.span_induction (p := fun z _ => σ g z ∈ Submodule.span ℂ (Set.range L)) ?_
      (by simp) (fun _ _ _ _ ha hb => by simpa only [map_add] using add_mem ha hb)
      (fun k _ _ ha => by simpa only [map_smul] using Submodule.smul_mem _ k ha) hz
    rintro _ ⟨x,rfl⟩
    obtain ⟨k,y,h⟩ := hL g x
    rw [h]
    exact Submodule.smul_mem _ k (Submodule.subset_span ⟨y,rfl⟩)⟩
  have hU : U ≠ ⊥ := by
    intro h
    apply hne
    have hx : L x₀ ∈ U := Submodule.subset_span ⟨x₀,rfl⟩
    rw [h] at hx
    change L x₀ ∈ (⊥ : Submodule ℂ V) at hx
    simpa using hx
  exact congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hU)

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- The dimension of an actual component reached by all primitive
long-root weights is a positive multiple of the point count. The
multiplicity is bounded by the degree of the defining field. -/
theorem psp_odd_field_weighted_trace_multiple [Nonempty ι]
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
    (e : A.simpleSubgroup ≃* K) {a p f : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : 1 ≤ f)
    (h7 : 7 ≤ p^f) (hK : LieModel K .PSp a p f) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ f ∧
      (finrank ℂ W.toSubmodule : ℂ) =
        (m : ℂ) * ((((p^f : ℕ) : ℂ)^a)^2-1)/(((p^f : ℕ) : ℂ)-1) := by
  classical
  have : NeZero a := ⟨by omega⟩
  obtain ⟨F,_,_,hF,u,b,_,hb,_,_,htr⟩ :=
    psp_odd_field_original_long_root_transport_with_action A e ha hp hp2 hf (by omega) hK
  let : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = p^f := Fintype.card_eq_nat_card.trans hF
  have : CharP F p := finite_field_prime_power_characteristic hp hf hF
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  obtain ⟨η,hη,hη1,hηneg,hηκ⟩ :=
    exists_primitive_root_parameter_character (hFc.symm ▸ h7) h2
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨-, -, -, -, hAut, -⟩ :=
    finite_field_automorphism_fixed_field_cardinality hp hf hF
  have : Finite (F ≃+* F) := Nat.finite_of_card_ne_zero (by rw [hAut]; omega)
  let : Fintype (F ≃+* F) := Fintype.ofFinite _
  let β := (socleLift A).subtype.comp b
  let X := SpPoint a F
  let : Fintype X := Fintype.ofFinite X
  let Y := (F ≃+* F) × X
  let σ := W.toRepresentation
  let δ := σ.comp β
  let χ (τ : F ≃+* F) := rootParameterTwist η τ
  have hχneg (τ : F ≃+* F) : χ τ (-1) = -1 := by
    simpa only [χ,rootParameterTwist_apply,map_neg,map_one] using hηneg
  let L (y : Y) : W.toSubmodule :=
    ⟨T (primitiveWeightedRoot (χ y.1) ρ β (pointRep y.2)),
      hmem (χ y.1) (hχneg y.1) β _⟩
  let i : Fin a ⊕ Fin a := Sum.inl ⟨0,by omega⟩
  let v : LongRootSpace a F := Pi.single i 1
  have hv : v ≠ 0 := by
    intro h
    have he := congrFun h i
    simp [v] at he
  let x₀ : X := SpPoint.ofVec v hv
  let y₀ : Y := (1,x₀)
  have hne : L y₀ ≠ 0 := by
    intro h
    have he : χ 1 = η := MulChar.ext fun _ => rfl
    have hval : T (primitiveWeightedRoot (χ 1) ρ β (pointRep x₀)) = 0 :=
      congrArg Subtype.val h
    rw [he] at hval
    apply hT0 _ ?_ hval
    exact primitiveWeightedRoot_not_scalar η hη hη1 ψ hψ ρ hρ β _
      (odd_long_root_noncentral hp hp2 (by omega) A u b hb (pointRep_ne_zero x₀))
  have hG (g : G) (y : Y) : ∃ k : ℂ, ∃ z : Y, σ g (L y) = k • L z := by
    obtain ⟨D,α,_,hD⟩ := htr g
    let w := gspNatural D (α ∘ pointRep y.2)
    have hw : w ≠ 0 := by
      intro h
      apply pointRep_ne_zero y.2
      have he := (gspNatural D).injective (h.trans (map_zero _).symm)
      ext j
      apply α.injective
      simpa only [Function.comp_apply,Pi.zero_apply,map_zero] using congrFun he j
    let x := SpPoint.ofVec w hw
    obtain ⟨c,hc⟩ := exists_point_scale w x (by
      change w ∈ (SpPoint.ofVec w hw).line
      rw [line_ofVec]
      exact Submodule.mem_span_singleton_self _)
    have hc0 : c ≠ 0 := fun h => hw (hc.trans (h.symm ▸ zero_smul F _))
    let s : Fˣ := Units.mk0 c hc0
    let j := (multiplier a F D)⁻¹
    let τ := y.1 * α.symm
    refine ⟨(χ τ j)⁻¹ * (squareParameterCharacter (χ τ) s : ℂ)⁻¹,
      (τ,x),Subtype.ext ?_⟩
    change conjugationRepresentation (matrixUnitHom ρ) g
      (T (primitiveWeightedRoot (χ y.1) ρ β (pointRep y.2))) = _ •
        T (primitiveWeightedRoot (χ τ) ρ β (pointRep x))
    have hc' : w = (s : F) • pointRep x := hc
    rw [hT, primitiveWeightedRoot_conjugates_semilinear (χ y.1) ρ β g
      (pointRep y.2) w α j (hD _)]
    rw [show rootParameterTwist (χ y.1) α.symm = χ τ from rootParameterTwist_comp η _ _,
      hc', primitiveWeightedRoot_smul (χ τ) ρ β _ s, map_smul, map_smul, smul_smul]
  have hspan : Submodule.span ℂ (Set.range L) = ⊤ :=
    span_eq_top_of_irreducible_scaled_images σ L hne hG
  let c (g : StatedSp a F) (x : X) : Fˣ := Units.mk0 (spPointScale g x) (spPointScale_ne_zero g x)
  let k (τ : F ≃+* F) : Fˣ →* ℂˣ := (squareParameterCharacter (χ τ))⁻¹
  have hk (τ : F ≃+* F) : ∃ s, (k τ s)^2 ≠ 1 := by
    obtain ⟨s,hs⟩ := squareParameterCharacter_twist_nonsquare η hηκ τ
    refine ⟨s,?_⟩
    intro he
    change ((squareParameterCharacter (χ τ) s)⁻¹)^2 = 1 at he
    rw [inv_pow] at he
    exact hs (inv_eq_one.mp he)
  have hSp (g : StatedSp a F) (τ : F ≃+* F) (x : X) :
      δ g (L (τ,x)) = (k τ (c g x) : ℂ) • L (τ,g • x) := by
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) (β g)
      (T (primitiveWeightedRoot (χ τ) ρ β (pointRep x))) =
        (k τ (c g x) : ℂ) • T (primitiveWeightedRoot (χ τ) ρ β (pointRep (g • x)))
    have ht (t : F) : β g * β (spTransvection (pointRep x) t) * (β g)⁻¹ =
        β (spTransvection (spAct g (pointRep x)) ((1 : Fˣ).val*t)) := by
      rw [show spAct g (pointRep x) = spEnd g (pointRep x) from rfl]
      have he := congrArg β (CFSG.RankThree.PartOne.CTP.spTransvection_conj g (pointRep x) t)
      simpa only [map_mul,map_inv,Units.val_one,one_mul] using he
    have hc : spAct g (pointRep x) = (c g x : F) • pointRep (g • x) := spPointScale_spec g x
    rw [hT,primitiveWeightedRoot_conjugates (χ τ) ρ β (β g) _ _ 1 ht,hc,
      primitiveWeightedRoot_smul (χ τ) ρ β _ (c g x), Units.val_one,map_one,inv_one,one_smul,
      map_smul]
    simp only [k, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  obtain ⟨m,S,hbij,hS⟩ := CFSG.FeitThompson.exists_bijective_coeLinearMap_isIrreducible
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') δ
  let ε := (CFSG.FeitThompson.equivOfIsInternal S hbij).symm
  have hSdim (i : Fin m) : finrank ℂ (S i).toSubmodule = Fintype.card X := by
    let proj : W.toSubmodule →ₗ[ℂ] (S i).toSubmodule :=
      (DirectSum.component ℂ (Fin m) (fun j => (S j).toSubmodule) i).comp ε.toLinearEquiv.toLinearMap
    have hproj_surj : Function.Surjective proj := by
      intro z
      refine ⟨ε.symm (DirectSum.lof ℂ (Fin m) (fun j => (S j).toSubmodule) i z),?_⟩
      change (ε (ε.symm _)) i = z
      rw [ε.apply_symm_apply]
      simp [DirectSum.lof_eq_of]
    have hproj (g : StatedSp a F) (x : W.toSubmodule) :
        proj (δ g x) = (S i).toRepresentation g (proj x) := by
      change ε (δ g x) i = (S i).toRepresentation g (ε x i)
      have he := Representation.IntertwiningMap.isIntertwining _ _ ε.toIntertwiningMap g x
      change ε (δ g x) = (Representation.directSum fun j => (S j).toRepresentation) g (ε x) at he
      exact congrArg (fun z : DirectSum (Fin m) (fun j => (S j).toSubmodule) => z i) he
    haveI := hS i
    have hseed : ∃ y : Y, proj (L y) ≠ 0 := by
      by_contra! hn
      have hker : Submodule.span ℂ (Set.range L) ≤ LinearMap.ker proj :=
        Submodule.span_le.mpr (by rintro _ ⟨y,rfl⟩; exact LinearMap.mem_ker.mpr (hn y))
      rw [hspan] at hker
      have := CFSG.FeitThompson.Representation.nontrivial_of_isIrreducible _ (hS i)
      obtain ⟨z,hz⟩ := exists_ne (0 : (S i).toSubmodule)
      obtain ⟨x,rfl⟩ := hproj_surj z
      exact hz (LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := x))))
    obtain ⟨⟨τ,x⟩,hx⟩ := hseed
    let L' (x : X) := proj (L (τ,x))
    have hact (g : StatedSp a F) (x : X) :
        (S i).toRepresentation g (L' x) = (k τ (c g x) : ℂ) • L' (g • x) := by
      change (S i).toRepresentation g (proj (L (τ,x))) = _ • proj (L (τ,g • x))
      rw [← hproj, hSp, map_smul]
    have hspan' := span_eq_top_of_irreducible_scaled_images (S i).toRepresentation L' hx
      (fun g x => ⟨_,_,hact g x⟩)
    exact primitive_weighted_point_orbit_finrank ha (k τ) (hk τ) (S i).toRepresentation
      L' hact hspan' hx
  have hdim : finrank ℂ W.toSubmodule = m * Fintype.card X := by
    have h := ε.toLinearEquiv.finrank_eq
    rw [Module.finrank_directSum] at h
    simpa only [hSdim, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using h
  have hm : 1 ≤ m := by
    by_contra! hm
    have hpos : 0 < finrank ℂ W.toSubmodule :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨L y₀,hne⟩
    have hz : m = 0 := by omega
    rw [hdim,hz,zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ L) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hspan]
  have hbound := LinearMap.finrank_le_finrank_of_surjective hsurj
  have hY : Fintype.card Y = f * Fintype.card X := by
    rw [Fintype.card_prod, Fintype.card_eq_nat_card (α := F ≃+* F),hAut]
  rw [Module.finrank_fintype_fun_eq_card,hY,hdim] at hbound
  have hposX : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  refine ⟨m,hm,Nat.le_of_mul_le_mul_right hbound hposX,?_⟩
  have hCX : (Fintype.card X : ℂ) =
      ((((p^f : ℕ) : ℂ)^a)^2-1)/(((p^f : ℕ) : ℂ)-1) := by
    rw [Fintype.card_eq_nat_card,pointCount_all,pointCount,hF,show 2*a=a*2 by omega,pow_mul]
  rw [hdim,Nat.cast_mul,hCX,mul_div_assoc]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
