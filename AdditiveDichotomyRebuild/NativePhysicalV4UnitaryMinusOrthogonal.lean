import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryEvenClassicalParameters
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreLowerOmega

/-! The actual orbit of nonzero labels excludes the full-degree minus
orthogonal model through its defining-characteristic parabolic indices. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParitySymplecticRefinements NativePauliTransitiveCore
open NativePauliRankThreeCore NativeCentralFittingResidualSocle NativeSocleSimpleFactorsProduct
open QuadraticMap Module
open CFSG.Blueprint CFSG.Open CFSG.Assembly.LowTwoRank
open CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ComponentClassification.CatalogueBOrthogonalPointIsometry
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open scoped BigOperators Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem minus_tail_index_not_dvd_full_orbit {d f r j index : ℕ}
    (hd : 16 ≤ d) (hf : 0 < f) (hr : 3 ≤ r) (hfr : f*(r+1) = d)
    (hj : 1 ≤ j) (hjr : j ≤ r)
    (hIndex : (index : ℚ) =
      (∏ t ∈ Finset.range j, (((2 : ℚ)^f)^(r-t)-1)*(((2 : ℚ)^f)^(r+1-t)+1)) /
        ∏ i ∈ Finset.Icc 1 j, (((2 : ℚ)^f)^i-1)) :
    ¬ index ∣ 2^(2*d)-1 := by
  let m := f*r
  have hm : 6 < m := by
    have h₁ : 3*f ≤ m := by simpa [m,Nat.mul_comm] using Nat.mul_le_mul_left f hr
    have h₂ : m+f = d := by simpa [m,Nat.mul_add] using hfr
    omega
  have hM : ¬ m ∣ 2*d := by
    intro h
    have he : 2*d = f*(2*(r+1)) := by rw [← hfr]; ring
    rw [he] at h
    have hrDiv : r ∣ 2*(r+1) := (Nat.mul_dvd_mul_iff_left hf).mp h
    have hTwo := Nat.dvd_sub hrDiv (dvd_mul_left r 2)
    rw [show 2*(r+1)-2*r = 2 by omega] at hTwo
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < r)) hTwo
  let numerator : ℕ := ∏ t ∈ Finset.range j, (2^(f*(r-t))-1)*(2^(f*(r+1-t))+1)
  let denominator : ℕ := ∏ i ∈ Finset.Icc 1 j, (2^(f*i)-1)
  have hDenPos : 0 < denominator := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.mul_ne_zero hf.ne'
      (by have := (Finset.mem_Icc.mp hi).1; omega)))
  have hNumCast : (numerator : ℚ) =
      ∏ t ∈ Finset.range j, (((2 : ℚ)^f)^(r-t)-1)*(((2 : ℚ)^f)^(r+1-t)+1) := by
    unfold numerator
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    simp only [pow_mul]
  have hDenCast : (denominator : ℚ) = ∏ i ∈ Finset.Icc 1 j, (((2 : ℚ)^f)^i-1) := by
    unfold denominator
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    simp only [pow_mul]
  rw [← hNumCast,← hDenCast] at hIndex
  have hIndexNat : index * denominator = numerator := by
    have hDen : (denominator : ℚ) ≠ 0 := by exact_mod_cast hDenPos.ne'
    exact_mod_cast (eq_div_iff hDen).mp hIndex
  have hNo {p e : ℕ} (hp : IsPrimitivePrimeDivisor p e) (he : 0 < e) (hm₁ : m ∣ e) :
      ¬ p ∣ 2^(2*d)-1 := fun h => hM (hm₁.trans ((hp.dvd_sub_one_iff he _).mp h))
  intro hI
  by_cases hJ : j = 1
  · subst j
    obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := m) (by omega) (by omega)
    have hNum : p ∣ numerator := by
      have h := Finset.dvd_prod_of_mem
        (fun t => (2^(f*(r-t))-1)*(2^(f*(r+1-t))+1))
        (show 0 ∈ Finset.range 1 by simp)
      exact (dvd_mul_of_dvd_left (by simpa only [m,Nat.sub_zero] using hp.dvd) _).trans h
    have hDen : ¬ p ∣ denominator := by
      simpa only [denominator,Finset.Icc_self,Finset.prod_singleton,mul_one] using
        hp.2.2 f hf (by
          change f < f*r
          have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) hf
          simpa using h₁)
    rw [← hIndexNat] at hNum
    exact hNo hp (by omega) (dvd_refl m) (((hp.prime.dvd_mul.mp hNum).resolve_right hDen).trans hI)
  · obtain ⟨p,hp⟩ := exists_isPrimitivePrimeDivisor (k := 2*m) (by omega) (by omega)
    have hF : p ∣ 2^m+1 := (hp.dvd_add_one_iff (by omega) _).mpr
      ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hNum : p ∣ numerator := by
      have h := Finset.dvd_prod_of_mem
        (fun t => (2^(f*(r-t))-1)*(2^(f*(r+1-t))+1))
        (show 1 ∈ Finset.range j by simp only [Finset.mem_range]; omega)
      exact (dvd_mul_of_dvd_right (by simpa only [m,Nat.add_sub_cancel] using hF) _).trans h
    have hDen : ¬ p ∣ denominator := by
      intro h
      obtain ⟨i,hi,hiD⟩ := (hp.prime.prime.dvd_finsetProd_iff _).mp h
      have hi' := Finset.mem_Icc.mp hi
      have hL : f*i ≤ m := Nat.mul_le_mul_left f (hi'.2.trans hjr)
      have hP : 0 < f*i := Nat.mul_pos hf (by omega)
      exact hp.2.2 _ hP (by omega) hiD
    rw [← hIndexNat] at hNum
    exact hNo hp (by omega) (dvd_mul_left m 2) (((hp.prime.dvd_mul.mp hNum).resolve_right hDen).trans hI)

/-- A defining-characteristic two-subgroup fixes a point of an odd
coset action. Its stabilizer has the same index as the original subgroup. -/
theorem exists_proper_coset_stabilizer_containing_two_subgroup {H : Type*} [Group H]
    (G U : Subgroup H) (hU : U ≤ G) (h₂ : IsPGroup 2 (U.subgroupOf G))
    (S : Subgroup G) (hOdd : ¬ 2 ∣ S.index) (hS1 : S.index ≠ 1) :
    ∃ R : Subgroup G, R.index = S.index ∧ U ≤ R.map G.subtype ∧
      R.map G.subtype ≠ G := by
  let X := G ⧸ S
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x,hx⟩ := h₂.nonempty_fixed_point_of_prime_not_dvd_card X hOdd
  let R := MulAction.stabilizer G x
  let M := R.map G.subtype
  have hR : R.index = S.index := by
    rw [MulAction.index_stabilizer,MulAction.orbit_eq_univ]
    exact Nat.card_congr (Equiv.Set.univ X)
  have hUM : U ≤ M := by
    intro u hu
    let uG : G := ⟨u,hU hu⟩
    let uU : U.subgroupOf G := ⟨uG,hu⟩
    exact ⟨uG,MulAction.mem_stabilizer_iff.2 (MulAction.mem_fixedPoints.1 hx uU),rfl⟩
  have hne : M ≠ G := by
    intro he
    have htop : R = ⊤ := by
      rw [← Subgroup.comap_map_eq_self_of_injective G.subtype_injective R]
      change M.comap G.subtype = ⊤
      rw [he]
      exact Subgroup.subgroupOf_self G
    rw [htop,Subgroup.index_top] at hR
    exact hS1 hR.symm
  exact ⟨R,hR,hUM,hne⟩

/-- The size of the nonzero binary orbit is odd. -/
theorem two_not_dvd_full_binary_orbit {d : ℕ} (hd : 0 < d) :
    ¬ 2 ∣ 2^(2*d)-1 := fun h => Nat.prime_two.not_dvd_one (by
  have ht := Nat.dvd_sub (dvd_pow_self 2 (by omega : 2*d ≠ 0)) h
  rw [show 2^(2*d)-(2^(2*d)-1) = 1 by have := Nat.one_le_two_pow (n := 2*d); omega] at ht
  exact ht)

private theorem minus_tail_group_no_full_orbit_index
    {K A : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    {d f r : ℕ} (hd : 16 ≤ d) (hf : 0 < f) (hr : 3 ≤ r) (hfr : f*(r+1) = d)
    (hK : Nat.card K = 2^f)
    {qA : QuadraticForm K A} (hani : qA.Anisotropic) (hreg : (polarBilin qA).Nondegenerate)
    (hdim : finrank K A = 2) {S : Subgroup (orthElementaryGroup (quadTail r qA))}
    (hS : S.index ∣ 2^(2*d)-1) (hS1 : S.index ≠ 1) : False := by
  let G := orthElementaryGroup (quadTail r qA)
  obtain ⟨R,hR,hUM,hne⟩ := exists_proper_coset_stabilizer_containing_two_subgroup
    G (tailUnipotent r qA) tailUnipotent_le (isPGroup_tailUnipotent hani (r := r) (p := 2))
    S (fun h => two_not_dvd_full_binary_orbit (by omega : 0 < d) (h.trans hS)) hS1
  let M := R.map G.subtype
  have hMG : M ≤ G := Subgroup.map_subtype_le R
  obtain ⟨a₀,ha₀⟩ : ∃ a : A, a ≠ 0 := by
    let : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K A)
    exact exists_ne 0
  obtain ⟨j,hj,hjr,hMP⟩ := stabilizes_tailFlag_of_tailUnipotent_le hani ha₀ hMG hUM hne
  have hRP : R ≤ MulAction.stabilizer G (tailFlag K A r j) := by
    intro g hg
    exact MulAction.mem_stabilizer_iff.2 (MulAction.mem_stabilizer_iff.1 (hMP ⟨g,hg,rfl⟩))
  have hW : tailFlag K A r j ∈ singularSubspaces (quadTail r qA) j :=
    ⟨finrank_tailFlag hjr, fun _ hx => quadTail_eq_zero_of_mem_tailFlag hx⟩
  have hGeo := (orthogonal_geometry_tail_geometric_stabilizer_indices
    (by omega) hani hreg ⟨a₀,ha₀⟩).1 j hj hjr _ hW
  rw [index_stabP,hdim,hK] at hGeo
  have hExp (t : ℕ) : r+2-t-1 = r+1-t := by omega
  have hIndex := Subgroup.index_dvd_of_le hRP
  rw [hR] at hIndex
  exact minus_tail_index_not_dvd_full_orbit hd hf hr hfr hj hjr
    (by simpa only [hExp,Nat.cast_pow,Nat.cast_ofNat] using hGeo) (hIndex.trans hS)

private theorem minus_orthogonal_model_no_full_orbit_index {N : Type} [Group N]
    {d a f : ℕ} (hd : 16 ≤ d) (hfa : f*a = d)
    (hmodel : LieModel N .POmegaMinus a 2 f) {S : Subgroup N}
    (hS : S.index ∣ 2^(2*d)-1) (hS1 : S.index ≠ 1) : False := by
  have ⟨hf,ha⟩ := hmodel.admissible.2
  obtain ⟨⟨-, -, hRank⟩,K,_,_,hK,b,c,hirr,⟨e⟩⟩ :=
    hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : CharP K 2 := ringChar_eq_of_card_eq Nat.prime_two hf hK ▸ ringChar.charP K
  have hScalar := CFSG.SectionRank.EvenCover.statedScalars_subgroupOf_statedOmega_eq_bot
    (coe_quadMinus a K b c) (exists_map_ne_zero_of_hypPair _ (minusPair K b c ⟨0,by omega⟩))
  let eOmega := ((QuotientGroup.quotientMulEquivOfEq hScalar).trans QuotientGroup.quotientBot).trans
    (statedOmegaEquiv (coe_quadMinus a K b c) (commutator_orthogonalGroup_quadMinus hRank hirr))
  let eTail : N ≃* orthElementaryGroup (quadTail (a-1) (minusTailForm K b c)) :=
    (e.trans eOmega).trans (elementaryIsometryEquiv (minusTailIsometry a K b c)).symm
  let T := S.map eTail.toMonoidHom
  have hIndex : T.index = S.index := S.index_map_equiv eTail
  have hfr : f*(a-1+1) = d := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  exact minus_tail_group_no_full_orbit_index hd hf (by omega) hfr hK
    (anisotropic_minusTailForm hirr) (nondegenerate_minusTailForm hirr) finrank_fin_two_fun
    (by rwa [hIndex]) (by rwa [hIndex])

theorem relIndex_dvd_index_of_right_normal {Q : Type*} [Group Q] [Finite Q]
    (T N : Subgroup Q) [N.Normal] : T.relIndex N ∣ T.index := by
  have hMul : T.relIndex N * N.index = N.relIndex T * T.index := calc
    _ = (T ⊓ N).index := by
      rw [← Subgroup.inf_relIndex_right]
      exact Subgroup.relIndex_mul_index inf_le_right
    _ = _ := by
      rw [inf_comm,← Subgroup.inf_relIndex_right]
      exact (Subgroup.relIndex_mul_index inf_le_right).symm
  obtain ⟨u,hu⟩ := Subgroup.relIndex_dvd_index_of_normal (H := N) T
  have he : N.relIndex T * (T.relIndex N*u) = N.relIndex T*T.index := calc
    _ = T.relIndex N*(N.relIndex T*u) := by ac_rfl
    _ = _ := by rw [← hu]; exact hMul
  have hpos : 0 < N.relIndex T := Nat.pos_of_ne_zero (N.subgroupOf T).index_ne_zero_of_finite
  exact ⟨u,(Nat.eq_of_mul_eq_mul_left hpos he).symm⟩

/-- Every nontrivial normal subgroup in the faithful transitive action
has a proper stabilizer whose index divides the full nonzero orbit. -/
theorem exists_normal_subgroup_stabilizer_index_dvd_full_orbit {d : ℕ}
    (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Nontrivial N] :
    ∃ S : Subgroup N, S.index ∣ 2^(2*d)-1 ∧ S.index ≠ 1 := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d)) DFunLike.coe_injective
  let : MulAction Q (HyperbolicSpace d) :=
    { smul := fun g v => g.val v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨n,hn⟩ := exists_ne (1 : N)
  obtain ⟨x,hx⟩ : ∃ x : HyperbolicSpace d, n.val.val x ≠ x := by
    by_contra! h
    apply hn
    apply N.subtype_injective
    apply Q.subtype_injective
    apply LinearEquiv.ext
    intro v
    change n.val.val v = v
    exact h v
  have hx₀ : x ≠ 0 := by rintro rfl; exact hx (map_zero n.val.val)
  have hOrbit : MulAction.orbit Q x = {y | y ≠ 0} := by
    ext y
    change (∃ g : Q, g.val x = y) ↔ y ≠ 0
    exact ⟨fun ⟨g,hg⟩ h => hx₀ (g.val.injective (hg.trans
      (h.trans (map_zero g.val).symm))),fun h => hT x y hx₀ h⟩
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let T := MulAction.stabilizer Q x
  have hIndex : T.index = 2^(2*d)-1 := by
    rw [MulAction.index_stabilizer,hOrbit]
    have hSet : {y : HyperbolicSpace d | y ≠ 0} = (((Finset.univ.erase 0 :
        Finset (HyperbolicSpace d))) : Set (HyperbolicSpace d)) := by ext y; simp
    rw [hSet,Set.ncard_coe_finset,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      ← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hDim]
  have hDiv : (T.subgroupOf N).index ∣ 2^(2*d)-1 :=
    (relIndex_dvd_index_of_right_normal T N).trans (dvd_of_eq hIndex)
  have hProper : (T.subgroupOf N).index ≠ 1 := by
    intro h
    have hNT : N ≤ T := Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp h)
    exact hx (MulAction.mem_stabilizer_iff.mp (hNT n.property))
  exact ⟨T.subgroupOf N,hDiv,hProper⟩

/-- The actual dyadic transitive action cannot contain a full-degree
even minus orthogonal model as a nontrivial normal subgroup. -/
theorem no_even_minus_orthogonal_normal_of_full_orbit {d a f : ℕ}
    (hd : 16 ≤ d) (hfa : f*a = d) (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Nontrivial N] (hM : LieModel N .POmegaMinus a 2 f) : False := by
  obtain ⟨S,hDiv,hS⟩ := exists_normal_subgroup_stabilizer_index_dvd_full_orbit Q hT N
  exact minus_orthogonal_model_no_full_orbit_index hd hfa hM hDiv hS


/-- The primitive period in an actual minus orthogonal factor forces the
perfect minimal normal subgroup to equal that factor. The orbit
obstruction then applies on the original carrier. -/
theorem no_even_minus_orthogonal_factor_of_full_orbit {d a f q : ℕ}
    (hd : 16 ≤ d) (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hMin : MinimalNormal N)
    (i : Factor N) (hM : LieModel i.val .POmegaMinus a 2 f)
    (hq : IsPrimitivePrimeDivisor q (2*d)) (hAut : q ∣ Nat.card (MulAut i.val))
    (hSp : Nat.card i.val ∣ Nat.card (StatedSp d (ZMod 2))) : False := by
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d)) DFunLike.coe_injective
  have hfa : f*a = d := even_orthogonal_rank_field_of_full_period (split := false) hd hM hq hAut hSp
  have hqi := rank_three_orthogonal_primitive_dvd_card (split := false) hd hM hSp (by omega) hq hAut
  have hqN := hqi.trans (Subgroup.card_dvd_of_injective i.val.subtype i.val.subtype_injective)
  let : IsSimpleGroup N := simple_of_perfect_minimal_normal_of_primitive_period (by omega)
    hq Q N hMin.2.1 hMin.2.2 hqN
  let : Nontrivial N := IsSimpleGroup.toNontrivial
  let : i.val.Normal := i.property.1
  have hi : i.val = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal i.val).resolve_left i.property.2.1
  let e : N ≃* i.val := Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hi).symm
  have hModel : LieModel N .POmegaMinus a 2 f := LieModel.of_mulEquiv e.symm hM
  exact no_even_minus_orthogonal_normal_of_full_orbit hd hfa Q hT N hModel

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
