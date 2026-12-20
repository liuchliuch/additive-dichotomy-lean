import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryWeightSpaces
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-! The two adjacent point radicals give a joint tail weight in the
positive sector of their common long root. Large ordered-pair orbits
exclude rank two. A shear moves the remaining weight into the
one-dimensional sector of a full point radical. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open NativeFiniteFourthMomentEvenOrthogonalWeights
open scoped Classical commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K T E M : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [Group E] [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  {Q : QuadraticForm K T}

def positiveRootSpace (σ : Representation ℂ E M) (z : E) : Submodule ℂ M :=
  LinearMap.ker (σ z - 1)

theorem mem_positiveRootSpace {σ : Representation ℂ E M} {z : E} {v : M} :
    v ∈ positiveRootSpace σ z ↔ σ z v = v := by
  change ((σ z - 1) v = 0) ↔ _
  rw [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]

private theorem acted_ne_zero (σ : Representation ℂ E M) (g : E) {v : M}
    (hv : v ≠ 0) : σ g v ≠ 0 := by
  intro h
  have he := congrArg (σ g⁻¹) h
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at he
  exact hv he

private theorem acting_preserves_positive (σ : Representation ℂ E M) {z g : E}
    (hg : Commute z g) {v : M} (hv : v ∈ positiveRootSpace σ z) :
    σ g v ∈ positiveRootSpace σ z := by
  apply mem_positiveRootSpace.mpr
  rw [← Module.End.mul_apply,← map_mul,hg.eq,map_mul,Module.End.mul_apply,
    mem_positiveRootSpace.mp hv]

private theorem polarCharacter_sq (Q : QuadraticForm K T) (x t : T) :
    polarCharacter Q x t * polarCharacter Q x t = 1 := by
  rw [← AddChar.map_add_eq_mul,← two_smul K t,CharTwo.two_eq_zero,zero_smul,
    AddChar.map_zero_eq_one]

/-- The two simultaneous polar labels distinguish the full family of
joint eigenvectors. The argument works on the ambient module. -/
theorem linearIndependent_of_joint_polarWeights
    (hQ : (polarBilin Q).Nondegenerate) (A B : Representation ℂ (Multiplicative T) M)
    {I : Type} (p : I → T × T) (hp : Function.Injective p) (v : I → M) (hv : ∀ i, v i ≠ 0)
    (hA : ∀ i, v i ∈ polarWeightSpace A Q (p i).1)
    (hB : ∀ i, v i ∈ polarWeightSpace B Q (p i).2) : LinearIndependent ℂ v := by
  let D : T ⊕ T → Module.End ℂ M :=
    Sum.elim (fun t => A (Multiplicative.ofAdd t)) (fun t => B (Multiplicative.ofAdd t))
  let χ (i : I) : T ⊕ T → ℂ :=
    Sum.elim (polarCharacter Q (p i).1) (polarCharacter Q (p i).2)
  have hi : Function.Injective χ := by
    intro i j he
    apply hp
    apply Prod.ext
    · exact polarCharacter_injective hQ (DFunLike.ext _ _ fun t => congrFun he (Sum.inl t))
    · exact polarCharacter_injective hQ (DFunLike.ext _ _ fun t => congrFun he (Sum.inr t))
  refine ((TauCeti.iSupIndep_iInf_eigenspace D).comp hi).linearIndependent _ (fun i => ?_) hv
  apply (Submodule.mem_iInf _).mpr
  intro a
  apply Module.End.mem_eigenspace_iff.mpr
  cases a with
  | inl t => exact mem_polarWeightSpace.mp (hA i) t
  | inr t => exact mem_polarWeightSpace.mp (hB i) t

/-- An actual orthogonal tail transporting both axes transports their
joint labels by its diagonal natural action. -/
theorem transport_joint_polar_weight
    (σ : Representation ℂ E M) (A B : Multiplicative T →* E) (z : E)
    (g : Gom Q) (t : E) (hZ : Commute z t)
    (hA : ∀ u : T, t*A (Multiplicative.ofAdd u)*t⁻¹ = A (Multiplicative.ofAdd (g.app u)))
    (hB : ∀ u : T, t*B (Multiplicative.ofAdd u)*t⁻¹ = B (Multiplicative.ofAdd (g.app u)))
    {x y : T} {v : M} (hv : v ≠ 0) (hvZ : v ∈ positiveRootSpace σ z)
    (hvA : v ∈ polarWeightSpace (σ.comp A) Q x)
    (hvB : v ∈ polarWeightSpace (σ.comp B) Q y) :
    σ t v ≠ 0 ∧ σ t v ∈ positiveRootSpace σ z ∧
      σ t v ∈ polarWeightSpace (σ.comp A) Q (g.app x) ∧
      σ t v ∈ polarWeightSpace (σ.comp B) Q (g.app y) := by
  have hAct (U : Multiplicative T →* E) (w : T)
      (hU : ∀ u : T, t*U (Multiplicative.ofAdd u)*t⁻¹ = U (Multiplicative.ofAdd (g.app u)))
      (hw : v ∈ polarWeightSpace (σ.comp U) Q w) :
      σ t v ∈ polarWeightSpace (σ.comp U) Q (g.app w) := by
    apply mem_polarWeightSpace.mpr
    intro u
    let u' := g⁻¹.app u
    have hu' : g.app u' = u := Gom.app_app_inv g u
    have ht := hU u'
    rw [hu'] at ht
    have hEq : U (Multiplicative.ofAdd u)*t = t*U (Multiplicative.ofAdd u') := by
      rw [← ht]
      group
    have hp : polar Q w u' = polar Q (g.app w) u := by rw [← hu',Gom.polar_app]
    have hWeight : σ (U (Multiplicative.ofAdd u')) v = polarCharacter Q w u' • v :=
      (mem_polarWeightSpace.mp hw) u'
    change σ (U (Multiplicative.ofAdd u)) (σ t v) = _
    rw [← Module.End.mul_apply,← map_mul,hEq,map_mul,Module.End.mul_apply,
      hWeight,map_smul]
    change AddChar.FiniteField.primitiveChar_to_Complex K (polar Q w u') • σ t v =
      AddChar.FiniteField.primitiveChar_to_Complex K (polar Q (g.app w) u) • σ t v
    rw [hp]
  exact ⟨acted_ne_zero σ t hv,acting_preserves_positive σ hZ hvZ,hAct A x hA hvA,hAct B y hB hvB⟩

/-- A nonzero first-tail weight in the positive sector contradicts the
rank-two orbit bound and the rank-one bound from the other point radical. -/
theorem no_binary_adjacent_polar_weights
    (hK : Nat.card K = 2) (hQ : (polarBilin Q).Nondegenerate)
    (hn : 5 ≤ finrank K T) {P R : HypPair Q} (hPR : P.Orth R)
    (σ : Representation ℂ E M) (A B : Multiplicative T →* E) (z s : E)
    (hBsq : ∀ u : T, B (Multiplicative.ofAdd u)^2 = 1)
    (hBZ : ∀ u, Commute z (B (Multiplicative.ofAdd u)))
    (hAB : ∀ u w : T, ∀ v : M, v ∈ positiveRootSpace σ z →
      σ (A (Multiplicative.ofAdd u)) (σ (B (Multiplicative.ofAdd w)) v) =
        σ (B (Multiplicative.ofAdd w)) (σ (A (Multiplicative.ofAdd u)) v))
    (hTail : ∀ g : Gom Q, ∃ t : E, Commute z t ∧
      (∀ u : T, t*A (Multiplicative.ofAdd u)*t⁻¹ = A (Multiplicative.ofAdd (g.app u))) ∧
      (∀ u : T, t*B (Multiplicative.ofAdd u)*t⁻¹ = B (Multiplicative.ofAdd (g.app u))))
    (hsZ : Commute z s)
    (hsA : ∀ u, Commute s (A (Multiplicative.ofAdd u)))
    (hsB : ∀ u : T, s*B (Multiplicative.ofAdd u)*s⁻¹ =
      A (Multiplicative.ofAdd u)*B (Multiplicative.ofAdd u)*(if Q u = 0 then 1 else z))
    (hRare : finrank ℂ
      ↥(positiveRootSpace σ z ⊓ polarWeightSpace (σ.comp B) Q 0 : Submodule ℂ M) ≤ 1)
    (hDim : finrank ℂ M < 2^(2*finrank K T-5))
    {x : T} (hx : x ≠ 0) {v : M} (hv : v ≠ 0) (hvZ : v ∈ positiveRootSpace σ z)
    (hvA : v ∈ polarWeightSpace (σ.comp A) Q x) : False := by
  classical
  let I := positiveRootSpace σ z ⊓ polarWeightSpace (σ.comp A) Q x
  let b (u : T) := σ (B (Multiplicative.ofAdd u))
  letI : Finite T := Module.finite_of_finite K
  letI : Fintype T := Fintype.ofFinite T
  have hComm (u w : T) : Commute (b u) (b w) :=
    (Commute.all (Multiplicative.ofAdd u) (Multiplicative.ofAdd w)).map (σ.comp B)
  have hSq (u : T) : b u*b u = 1 := by
    change σ (B (Multiplicative.ofAdd u))*σ (B (Multiplicative.ofAdd u)) = 1
    rw [← map_mul,← pow_two,hBsq,map_one]
  have hI (u : T) (w : M) (hw : w ∈ I) : b u w ∈ I := by
    refine ⟨acting_preserves_positive σ (hBZ u) hw.1,mem_polarWeightSpace.mpr ?_⟩
    intro t
    have hWeight : σ (A (Multiplicative.ofAdd t)) w = polarCharacter Q x t • w :=
      (mem_polarWeightSpace.mp hw.2) t
    change σ (A (Multiplicative.ofAdd t)) (σ (B (Multiplicative.ofAdd u)) w) = _
    rw [hAB t u w hw.1,hWeight,map_smul] <;> rfl
  obtain ⟨w,hwI,hw,c,hc⟩ := exists_common_eigenvector b hComm hSq I hI
    (show v ∈ I from ⟨hvZ,hvA⟩) hv Finset.univ
  have hW (u : T) : b u w = c u • w := hc u (Finset.mem_univ _)
  have h₁ : c 0 = 1 := smul_left_injective ℂ hw (by
    change c 0 • w = (1 : ℂ) • w
    rw [← hW,show b 0 = 1 from (σ.comp B).map_one,Module.End.one_apply,one_smul])
  have hmul (u t : T) : c (u+t) = c u*c t := smul_left_injective ℂ hw (by
    change c (u+t) • w = (c u*c t) • w
    rw [← hW,show b (u+t) = b u*b t from (σ.comp B).map_mul _ _,Module.End.mul_apply,
      hW,map_smul,hW,smul_smul,mul_comm])
  let χ : AddChar T ℂ := ⟨c,h₁,hmul⟩
  obtain ⟨y,hy⟩ := polarUnitCharacter_surjective hQ χ.toMonoidHom.toHomUnits
  have hwB : w ∈ polarWeightSpace (σ.comp B) Q y := by
    apply mem_polarWeightSpace.mpr
    intro u
    have he := congrArg (fun f : Multiplicative T →* ℂˣ => (f (Multiplicative.ofAdd u) : ℂ)) hy
    change polarCharacter Q y u = c u at he
    rw [he]
    exact hW u
  have hZeroImpossible {w' : M} (hw' : w' ≠ 0)
      (hw'Z : w' ∈ positiveRootSpace σ z)
      (hw'A : w' ∈ polarWeightSpace (σ.comp A) Q x)
      (hw'B : w' ∈ polarWeightSpace (σ.comp B) Q 0) : False := by
    let p (a : P.perp) := levelPatch Q P (Q x) (1,a)
    have hp0 (a : P.perp) : p a ≠ 0 := by
      intro h
      have hh := polar_levelPatch Q P (Q x) (1,a)
      change polar Q P.f (p a) = 1 at hh
      rw [h,polar_zero_right] at hh
      exact zero_ne_one hh
    have hpI : Function.Injective p := fun a b he =>
      congrArg Prod.snd (levelPatch_injective Q P (Q x) he)
    have hdim : 0 < finrank K P.perp := by have := P.finrank_perp_add_two_of_polar; omega
    letI : Nontrivial P.perp := Module.nontrivial_of_finrank_pos hdim
    obtain ⟨a,ha⟩ := exists_ne (0 : P.perp)
    have hChoice : ∃ x' : T, x' ≠ 0 ∧ x' ≠ x ∧ Q x' = Q x := by
      by_cases h : p 0 = x
      · refine ⟨p a,hp0 a,fun he => ha (hpI (he.trans h.symm)),levelPatch_value Q P (Q x) (1,a)⟩
      · exact ⟨p 0,hp0 0,h,levelPatch_value Q P (Q x) (1,0)⟩
    obtain ⟨x',hx',hxx',hval⟩ := hChoice
    obtain ⟨g,hg,hgx⟩ := exists_mem_elementaryGroup_apply_eq hQ hPR hx hx' hval.symm
    let g' : Gom Q := ⟨g,hg⟩
    obtain ⟨t,htZ,htA,htB⟩ := hTail g'
    obtain ⟨hu,huZ,huA,huB⟩ :=
      transport_joint_polar_weight σ A B z g' t htZ htA htB hw' hw'Z hw'A hw'B
    have hX : g'.app x = x' := hgx
    rw [hX] at huA
    rw [Gom.app_zero] at huB
    let W := positiveRootSpace σ z ⊓ polarWeightSpace (σ.comp B) Q 0
    let w₀ : W := ⟨w',hw'Z,hw'B⟩
    let w₁ : W := ⟨σ t w',huZ,huB⟩
    have hi : LinearIndependent ℂ ![w',σ t w'] := by
      apply linearIndependent_of_joint_polarWeights hQ (σ.comp A) (σ.comp B)
        (fun i : Fin 2 => (![x,x'] i,0))
      · intro i j he
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hxx' (congrArg Prod.fst he).symm).elim
        · exact (hxx' (congrArg Prod.fst he)).elim
        · rfl
      · intro i
        fin_cases i
        · exact hw'
        · exact hu
      · intro i
        fin_cases i
        · exact hw'A
        · exact huA
      · intro i
        fin_cases i
        · exact hw'B
        · exact huB
    have hi' : LinearIndependent ℂ ![w₀,w₁] := by
      apply LinearIndependent.of_comp W.subtype
      convert hi using 1
      funext i
      fin_cases i <;> rfl
    have h2 := hi'.fintype_card_le_finrank
    rw [Fintype.card_fin] at h2
    change finrank ℂ W ≤ 1 at hRare
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (h2.trans hRare)
  by_cases hy0 : y = 0
  · exact hZeroImpossible hw hwI.1 hwI.2 (hy0 ▸ hwB)
  by_cases hxy : x = y
  · subst y
    let u := σ s⁻¹ w
    have hWeightA (q : T) : σ (A (Multiplicative.ofAdd q)) w = polarCharacter Q x q • w :=
      (mem_polarWeightSpace.mp hwI.2) q
    have hWeightB (q : T) : σ (B (Multiplicative.ofAdd q)) w = polarCharacter Q x q • w :=
      (mem_polarWeightSpace.mp hwB) q
    have huZ : u ∈ positiveRootSpace σ z := acting_preserves_positive σ hsZ.inv_right hwI.1
    have huA : u ∈ polarWeightSpace (σ.comp A) Q x := by
      apply mem_polarWeightSpace.mpr
      intro q
      change σ (A (Multiplicative.ofAdd q)) (σ s⁻¹ w) = _
      rw [← Module.End.mul_apply,← map_mul,(hsA q).inv_left.symm.eq,map_mul,Module.End.mul_apply,
        hWeightA q,map_smul] <;> rfl
    have huB : u ∈ polarWeightSpace (σ.comp B) Q 0 := by
      apply mem_polarWeightSpace.mpr
      intro q
      have he : B (Multiplicative.ofAdd q)*s⁻¹ =
          s⁻¹*(A (Multiplicative.ofAdd q)*B (Multiplicative.ofAdd q)*(if Q q = 0 then 1 else z)) := by
        rw [← hsB q]
        group
      have hc' : σ (if Q q = 0 then 1 else z) w = w := by
        split
        · rw [map_one,Module.End.one_apply]
        · exact mem_positiveRootSpace.mp hwI.1
      change σ (B (Multiplicative.ofAdd q)) (σ s⁻¹ w) = _
      rw [← Module.End.mul_apply,← map_mul,he,map_mul,map_mul,map_mul,Module.End.mul_apply,
        Module.End.mul_apply,Module.End.mul_apply,hc',hWeightB q,
        map_smul,hWeightA q,smul_smul,polarCharacter_sq,
        one_smul,polarCharacter_zero_left,one_smul] <;> rfl
    exact hZeroImpossible (acted_ne_zero σ _ hw) huZ huA huB
  obtain ⟨J,hJ,g,hcard,hg⟩ := binary_ordered_pair_orbit_patch hK hQ hn hPR hx hy0 hxy
  letI : Finite J := hJ
  choose t htZ htA htB using fun i : J => hTail (g i)
  have hTrans (i : J) := transport_joint_polar_weight σ A B z (g i) (t i)
    (htZ i) (htA i) (htB i) hw hwI.1 hwI.2 hwB
  have hLine := linearIndependent_of_joint_polarWeights hQ (σ.comp A) (σ.comp B)
    (fun i => ((g i).app x,(g i).app y)) hg (fun i => σ (t i) w)
    (fun i => (hTrans i).1) (fun i => (hTrans i).2.2.1) (fun i => (hTrans i).2.2.2)
  exact (not_le_of_gt hDim) (hcard.trans (natCard_le_finrank hLine))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
