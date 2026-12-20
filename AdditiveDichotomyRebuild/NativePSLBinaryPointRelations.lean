import AdditiveDichotomyRebuild.NativePSLRootAverageOrbit

/-! Two disjoint relations among binary root averages come from two
distinct point radicals. Each relation removes a dimension in the flag
permutation module on the original conjugation constituent. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag CFSG.LargeExtraspecial.A2Mod
open CFSG.RankThree.GF2n.Stroth80 CFSG.Open.StatedAPI CFSG.LieType.SpecialLinear
open NativeExtraspecialOperatorBasis NativePauliMomentOrbits
open NativeClassTwoOperatorSystemRepresentatives NativePSLRootFlagGeometry
open Matrix Module Representation
open scoped MatrixGroups BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

private theorem finrank_add_two_of_disjoint_relations
    {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (z : I → V) (hz : Submodule.span ℂ (Set.range z) = ⊤)
    (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t)
    (hsum : ∑ x ∈ s, z x = 0) (htsum : ∑ x ∈ t, z x = 0) :
    finrank ℂ V + 2 ≤ Fintype.card I := by
  classical
  let F := Fintype.linearCombination ℂ z
  have hRange : F.range = ⊤ := by rw [Fintype.range_linearCombination,hz]
  let fs : I → ℂ := fun i => if i∈s then 1 else 0
  let ft : I → ℂ := fun i => if i∈t then 1 else 0
  have hKer (u : Finset I) (hu : ∑ i ∈ u, z i = 0) :
      (fun i => if i∈u then (1:ℂ) else 0) ∈ F.ker := by
    change F _ = 0
    rw [Fintype.linearCombination_apply]
    simp_rw [ite_smul,one_smul,zero_smul]
    rw [← Finset.sum_filter]
    simpa using hu
  let xs : F.ker := ⟨fs,hKer s hsum⟩
  let xt : F.ker := ⟨ft,hKer t htsum⟩
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hi' : i ∉ t := fun h => Finset.disjoint_left.mp hd hi h
  have hLI : LinearIndependent ℂ (![xs,xt] : Fin 2 → F.ker) := by
    apply linearIndependent_fin2.mpr
    refine ⟨fun he => ?_, fun c he => ?_⟩
    · have h := congrFun (congrArg Subtype.val he) j
      simpa [xt,ft,hj] using h
    · have h := congrFun (congrArg Subtype.val he) i
      change c*ft i = fs i at h
      simp [fs,ft,hi,hi'] at h
  have hTwo := hLI.fintype_card_le_finrank
  rw [Fintype.card_fin] at hTwo
  have hD := F.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,hRange,finrank_top] at hD
  omega

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

private def rowPoint : Fin (m+2) → F := Pi.single 0 1

private def rowDual (w : LineRow m F) : Fin (m+2) → F := Fin.cases 0 w

private theorem rowDual_injective : Function.Injective (rowDual (m := m) (F := F)) :=
  fun x y h => funext fun i => congrFun h i.succ

private def rowRoot (w : {w : LineRow m F // w ≠ 0}) : RootPair F (m+2) where
  point := rowPoint
  dual := rowDual w.val
  point_ne_zero := Pi.single_ne_zero_iff.mpr one_ne_zero
  dual_ne_zero := fun h => w.property (funext fun i => congrFun h i.succ)
  incident := by rw [rowPoint,_root_.dotProduct_single,show rowDual w.val 0=0 from rfl,zero_mul]

private theorem rowRoot_injective : Function.Injective (rowRoot (m := m) (F := F)) :=
  fun x y h => Subtype.ext (rowDual_injective (congrArg RootPair.dual h))

private theorem rowRoot_one (w : {w : LineRow m F // w ≠ 0}) :
    (rowRoot w).root 1 = slRowTranslation w.val := by
  apply Subtype.ext
  rw [RootPair.root,coe_tv ((rowRoot w).root_dot 1)]
  change 1 + vecMulVec (rowPoint (m := m)) (1 • rowDual w.val) =
    fromBlocksFirst m F 1 _ 0 1
  rw [one_smul]
  ext a b
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · rw [fromBlocksFirst_apply_zero_zero]
      simp [rowPoint,rowDual,Matrix.add_apply,Matrix.vecMulVec_apply]
    · rw [fromBlocksFirst_apply_zero_succ]
      simp [rowPoint,rowDual,Matrix.add_apply,Matrix.vecMulVec_apply,
        Matrix.one_apply,Fin.succ_ne_zero b,Ne.symm (Fin.succ_ne_zero b)] <;> rfl
  · refine Fin.cases ?_ (fun b => ?_) b
    · rw [fromBlocksFirst_apply_succ_zero]
      simp [rowPoint,Matrix.add_apply,Matrix.vecMulVec_apply,
        Matrix.one_apply,Fin.succ_ne_zero a]
    · rw [fromBlocksFirst_apply_succ_succ]
      have h : a.succ = b.succ ↔ a = b := ⟨fun h => Fin.succ_injective _ h,congrArg Fin.succ⟩
      simp [rowPoint,Matrix.add_apply,Matrix.vecMulVec_apply,
        Matrix.one_apply,Fin.succ_ne_zero a,h]

private def movedRoot (g : SL(m+2,F)) (X : RootPair F (m+2)) : RootPair F (m+2) where
  point := (g : Matrix _ _ _) *ᵥ X.point
  dual := contra g X.dual
  point_ne_zero := fun h => X.point_ne_zero
    ((sl_mulVec_eq_zero_iff g).mp h)
  dual_ne_zero := by
    intro h
    have he := congrArg (contra g⁻¹) h
    rw [← contra_mul,inv_mul_cancel,contra_one,contra_zero] at he
    exact X.dual_ne_zero he
  incident := (contra_dotProduct_mulVec g X.dual X.point).trans X.incident

private theorem movedRoot_injective (g : SL(m+2,F)) : Function.Injective (movedRoot g) := by
  intro X Y he
  have hP : X.point = Y.point := by
    have hh := congrArg RootPair.point he
    change (g : Matrix (Fin (m+2)) (Fin (m+2)) F) *ᵥ X.point =
      (g : Matrix (Fin (m+2)) (Fin (m+2)) F) *ᵥ Y.point at hh
    have hh' := congrArg
      (fun x => ((g⁻¹ : SL(m+2,F)) : Matrix (Fin (m+2)) (Fin (m+2)) F) *ᵥ x) hh
    simpa only [sl_inv_mulVec_mulVec] using hh'
  have hD := congrArg (fun R : RootPair F (m+2) => contra g⁻¹ R.dual) he
  dsimp only [movedRoot] at hD
  simp only [← contra_mul,inv_mul_cancel,contra_one] at hD
  cases X
  cases Y
  subst_vars
  rfl

private theorem movedRoot_one (g : SL(m+2,F)) (X : RootPair F (m+2)) :
    (movedRoot g X).root 1 = g*X.root 1*g⁻¹ := by
  simpa only [RootPair.root,one_smul,movedRoot] using (conj_tv g X.point X.dual).symm

private def rootPairEquiv (F : Type) [Field F] (n : ℕ) :
    RootPair F n ≃
      Σ p : {p : Fin n → F // p ≠ 0},
        {f : dotOrth (F ∙ p.val) // f ≠ 0} where
  toFun X :=
    let hp : X.dual ∈ dotOrth (F ∙ X.point) := by
      apply mem_dotOrth.mpr
      intro v hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [_root_.dotProduct_smul,X.incident,smul_zero]
    ⟨⟨X.point,X.point_ne_zero⟩,⟨⟨X.dual,hp⟩,fun h => X.dual_ne_zero (congrArg Subtype.val h)⟩⟩
  invFun y :=
    ⟨y.1.val,y.2.val.val,y.1.property,
      fun h => y.2.property (Subtype.ext h),
      (mem_dotOrth.mp y.2.val.property) _ (Submodule.mem_span_singleton_self _)⟩
  left_inv X := by cases X; rfl
  right_inv y := by rcases y with ⟨⟨p,hp⟩,⟨⟨q,hq⟩,hq₀⟩⟩; rfl

private theorem card_binary_rootPair {n : ℕ} (hq : Fintype.card F = 2) :
    Nat.card (RootPair F n) = (2^n-1)*(2^(n-1)-1) := by
  classical
  let P := {p : Fin n → F // p ≠ 0}
  let L (p : P) := dotOrth (F ∙ p.val)
  let : (p : P) → Fintype (L p) := fun _ => Fintype.ofFinite _
  have ht (p : P) : Fintype.card (L p) = 2^(n-1) := by
    have hD : finrank F (L p) = n-1 := by rw [finrank_dotOrth,finrank_span_singleton p.property]
    rw [Fintype.card_congr (Module.finBasisOfFinrankEq F (L p) hD).equivFun.toEquiv]
    simp [hq]
  have hBase : Fintype.card P = 2^n-1 := by
    change Fintype.card {p : Fin n → F // ¬ p=0} = _
    rw [Fintype.card_subtype_compl]
    simp [hq]
  rw [Nat.card_congr (rootPairEquiv F n),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hC (p : P) : Fintype.card {f : L p // f ≠ 0} = 2^(n-1)-1 := by
    rw [Fintype.card_subtype_compl]
    simp [ht]
  change (∑ p : P, Fintype.card {f : L p // f ≠ 0}) = (2^n-1)*(2^(n-1)-1)
  simp only [hC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,hBase]

private theorem binary_field_cases (hq : Fintype.card F = 2) (x : F) : x=0 ∨ x=1 := by
  let e : F ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (by rw [hq,ZMod.card])
  rcases (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) (e x) with h | h
  · exact Or.inl (e.injective (h.trans e.map_zero.symm))
  · exact Or.inr (e.injective (h.trans e.map_one.symm))

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def rootTraceFree : Mat ι →ₗ[ℂ] TraceZero ι where
  toFun := traceFree
  map_add' x y := by
    apply Subtype.ext
    change x+y-(Matrix.trace (x+y)/(Fintype.card ι:ℂ)) • 1 =
      x-(Matrix.trace x/(Fintype.card ι:ℂ)) • 1 +
        (y-(Matrix.trace y/(Fintype.card ι:ℂ)) • 1)
    rw [Matrix.trace_add,add_div,add_smul]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change c • x-(Matrix.trace (c • x)/(Fintype.card ι:ℂ)) • 1 =
      c • (x-(Matrix.trace x/(Fintype.card ι:ℂ)) • 1)
    rw [Matrix.trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]

private theorem rootTraceFree_one : rootTraceFree (1 : Mat ι) = 0 := by
  apply Subtype.ext
  change 1 - (Matrix.trace (1 : Mat ι) / (Fintype.card ι:ℂ)) • 1 = 0
  rw [Matrix.trace_one,div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul,sub_self]

private theorem binary_traceFree_root_average
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (β : SL(m+2,F) →* G)
    (hq : Fintype.card F = 2) (X : RootPair F (m+2)) :
    (traceFree (rootAverageMat ρ β X)).val =
      (1/2:ℂ) • (traceFree (ρ (β (X.root 1))).val).val := by
  classical
  have hU : (Finset.univ : Finset F) = {0,1} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact binary_field_cases hq x
  change (rootTraceFree (rootAverageMat ρ β X)).val = _
  unfold rootAverageMat
  rw [hq,hU,Finset.sum_pair zero_ne_one,X.root_zero,map_one,map_one]
  change (rootTraceFree ((2:ℂ)⁻¹ • (1+(ρ (β (X.root 1))).val))).val = _
  rw [map_smul,map_add,rootTraceFree_one,zero_add,one_div]
  rfl

/-- The two zero-sum point fibres strengthen the binary flag bound.
They use actual conjugates of the standard represented row radical. -/
theorem psl_binary_component_flag_bound_of_zero_row
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [IsIrreducible W.toRepresentation]
    (hm : 1 ≤ m) (hq : Fintype.card F = 2)
    (β : SL(m+2,F) →* G)
    (hMove : ∀ (g : G) (X : RootPair F (m+2)), ∃ (Y : RootPair F (m+2)) (e : Equiv.Perm F),
      ∀ t, g*β (X.root t)*g⁻¹ = β (Y.root (e t)))
    (hNon : ∃ t : LineRow m F,
      ((MultiplicityBellForms.representation ρ).comp β) (slRowTranslation t) ≠ 1)
    (hAvg : slRowAverage ((MultiplicityBellForms.representation ρ).comp β) = 0)
    (hRoot : ∀ X : RootPair F (m+2), (traceFree (rootAverageMat ρ β X)).val ∈ W.toSubmodule) :
    finrank ℂ W.toSubmodule + 2 ≤ (2^(m+2)-1)*(2^(m+1)-1) := by
  classical
  have htoLin (g : G) : MultiplicityBellForms.representation ρ g =
      Matrix.toLin' (ρ g).val := rfl
  let R := RootPair F (m+2)
  let J := {w : LineRow m F // w ≠ 0}
  let z (X : R) : W.toSubmodule := ⟨(traceFree (rootAverageMat ρ β X)).val,hRoot X⟩
  have hAct (g : G) (X Y : R) (e : Equiv.Perm F)
      (he : ∀ t, g*β (X.root t)*g⁻¹ = β (Y.root (e t))) :
      W.toRepresentation g (z X) = z Y := by
    let u := matrixUnitHom ρ
    have hConj (t : F) : conjugationRepresentation u g (ρ (β (X.root t))).val =
        (ρ (β (Y.root (e t)))).val := by
      change (u g : Mat ι)*(u (β (X.root t)) : Mat ι)*(↑(u g)⁻¹ : Mat ι) = _
      rw [← Units.val_mul,← Units.val_mul,← map_inv,← map_mul,← map_mul,he]
      rfl
    have hA : conjugationRepresentation u g (rootAverageMat ρ β X) = rootAverageMat ρ β Y := by
      simp only [rootAverageMat,map_smul,map_sum,hConj]
      exact congrArg ((Fintype.card F : ℂ)⁻¹ • ·)
        (e.bijective.sum_comp (fun t : F => (ρ (β (Y.root t))).val))
    apply Subtype.ext
    exact (traceFree_conjugation ρ g (rootAverageMat ρ β X)).trans (congrArg
      (fun M : Mat ι => (traceFree M).val) hA)
  let X := standardLineRoot (K := F) (⟨0,by omega⟩ : Fin (m+1))
  have hX : z X ≠ 0 := by
    intro hx
    let M := rootAverageMat ρ β X
    have he : (traceFree M).val = 0 := congrArg Subtype.val hx
    have hSc : M = (Matrix.trace M / (Fintype.card ι : ℂ)) • 1 := sub_eq_zero.mp he
    have hh := congrArg Matrix.toLin' hSc
    apply (slRootAverage_nonscalar_of_row_action hm _ hNon
      (⟨0,by omega⟩ : Fin (m+1)) (Matrix.trace M / (Fintype.card ι : ℂ)))
    simpa only [M,rootAverageMat,slRootAverage,X,standardLineRoot_root,
      map_smul,map_sum,Matrix.toLin'_one,Module.End.one_eq_id,
      MonoidHom.comp_apply,htoLin] using hh
  have hSpan : Submodule.span ℂ (Set.range z) = ⊤ := by
    apply span_eq_top_of_irreducible_orbit W.toRepresentation hX z
    intro g
    obtain ⟨Y,e,he⟩ := hMove g X
    exact ⟨Y,(hAct g X Y e he).symm⟩
  let E := rowRoot (m := m) (F := F)
  have hE : Function.Injective E := rowRoot_injective
  have hRow : ∑ w : J, z (E w) = 0 := by
    let σ := (MultiplicityBellForms.representation ρ).comp β
    have hA : slRowAverageMat ρ β = 0 := by
      apply Matrix.toLin'.injective
      simpa only [slRowAverageMat,slRowAverage,σ,map_smul,map_sum,map_zero,
        MonoidHom.comp_apply,htoLin] using hAvg
    have hS : ∑ w : LineRow m F, (ρ (β (slRowTranslation w))).val = 0 := by
      change (Fintype.card (LineRow m F) : ℂ)⁻¹ •
        (∑ w : LineRow m F, (ρ (β (slRowTranslation w))).val) = 0 at hA
      exact (smul_eq_zero.mp hA).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    have hAll : ∑ w : LineRow m F, rootTraceFree (ρ (β (slRowTranslation w))).val = 0 := by
      rw [← map_sum,hS,map_zero]
    have hNZ : ∑ w : J, rootTraceFree (ρ (β (slRowTranslation w.val))).val = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : LineRow m F)] at hAll
      simpa only [J,
        slRowTranslation_zero,map_one,map_one,show (1 : Matrix.unitaryGroup ι ℂ).val = 1 from rfl,
        rootTraceFree_one,zero_add] using hAll
    apply Subtype.ext
    change (W.toSubmodule.subtype) (∑ w : J, z (E w)) = 0
    rw [map_sum]
    change (∑ w : J, (traceFree (rootAverageMat ρ β (E w))).val) = 0
    simp_rw [binary_traceFree_root_average ρ β hq,show ∀ w : J, (E w).root 1 =
      slRowTranslation w.val from fun w => rowRoot_one w]
    rw [← Finset.smul_sum]
    change (1/2:ℂ) • (∑ w : J, (TraceZero ι).subtype
      (rootTraceFree (ρ (β (slRowTranslation w.val))).val)) = 0
    rw [← map_sum,hNZ,map_zero,smul_zero]
  let p₀ : Fin (m+2) → F := rowPoint
  let p₁ : Fin (m+2) → F := Pi.single (1 : Fin (m+2)) 1
  have hp₀ : p₀ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hp₁ : p₁ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have hp : p₀ ≠ p₁ := by
    intro he
    have h := congrFun he 0
    simpa [p₀,p₁,rowPoint] using h
  obtain ⟨g,hg,hgp⟩ := exists_statedSL_mulVec_eq_of_ne_zero
    (by omega : 2 ≤ m+2) hp₀ hp₁
  let g' : SL(m+2,F) := ⟨g.val,det_of_mem_statedSL hg⟩
  let E' : J → R := (movedRoot g').comp E
  have hE' : Function.Injective E' := (movedRoot_injective g').comp hE
  have hpt (w : J) : (E' w).point = p₁ := by
    change (g : Matrix (Fin (m+2)) (Fin (m+2)) F) *ᵥ p₀ = p₁
    exact hgp
  have hPv (w : J) : (E w).point = p₀ := rfl
  have hRow' : ∑ w : J, z (E' w) = 0 := by
    have he (w : J) : z (E' w) = W.toRepresentation (β g') (z (E w)) := by
      symm
      apply hAct (β g') (E w) (E' w) (Equiv.refl _)
      intro t
      change β g' * β ((E w).root t) * (β g')⁻¹ = β ((E' w).root t)
      rcases binary_field_cases hq t with rfl | rfl
      · simp
      · rw [← map_inv,← map_mul,← map_mul,show (E' w).root 1 =
          g'*(E w).root 1*g'⁻¹ from movedRoot_one g' (E w)]
    simp_rw [he]
    rw [← map_sum,hRow,map_zero]
  let s : Finset R := (Finset.univ : Finset J).image E
  let t : Finset R := (Finset.univ : Finset J).image E'
  have hJ : Nonempty J := ⟨⟨Pi.single ⟨0,by omega⟩ 1,Pi.single_ne_zero_iff.mpr one_ne_zero⟩⟩
  let : Fintype R := Fintype.ofEquiv _ (rootPairEquiv F (m+2)).symm
  have hST : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hy
    exact hp ((hPv u).symm.trans ((congrArg RootPair.point (hu.trans hv.symm)).trans (hpt v)))
  have hS : ∑ x ∈ s, z x = 0 := by
    change (∑ x ∈ (Finset.univ : Finset J).image E, z x) = 0
    rw [Finset.sum_image (f := z) (g := E) (s := Finset.univ) hE.injOn]
    exact hRow
  have hT : ∑ x ∈ t, z x = 0 := by
    change (∑ x ∈ (Finset.univ : Finset J).image E', z x) = 0
    rw [Finset.sum_image (f := z) (g := E') (s := Finset.univ) hE'.injOn]
    exact hRow'
  obtain ⟨w⟩ := hJ
  have h := finrank_add_two_of_disjoint_relations z hSpan s t
    ⟨E w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩
    ⟨E' w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩ hST hS hT
  rwa [Fintype.card_eq_nat_card,card_binary_rootPair hq,show m+2-1=m+1 by omega] at h

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
