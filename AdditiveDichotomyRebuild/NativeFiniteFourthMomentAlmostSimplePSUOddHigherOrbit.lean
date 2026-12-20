import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherModelRoots
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherMoment
import AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherOrthogonality

/-! The geometric line stabilizer fixes the root average in the original source. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open NativePauliMomentOrbits NativeClassTwoOperatorSystemRepresentatives
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
open CFSG.LieType.BorelTits
open Representation Module Matrix
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def conjugationModel {Q S : Type*} [Group Q] [Group S]
    (N : Subgroup Q) [N.Normal] (u : N ≃* S) : Q →* MulAut S where
  toFun g := u.symm.trans ((MulAut.conjNormal (H := N) g).trans u)
  map_one' := by
    apply MulEquiv.ext
    intro x
    rw [map_one]
    simp
  map_mul' g k := by
    apply MulEquiv.ext
    intro x
    rw [map_mul]
    simp only [MulEquiv.trans_apply,MulAut.mul_apply,MulEquiv.symm_apply_apply]

variable {F : Type} [Field F] [Finite F] {p f m r ε : ℕ} [Fact p.Prime] [CharP F p]
variable (hF : Nat.card F = (p^f)^2) (h : UnitaryFieldData p f F)
local notation "S" => SU (unitaryInvolution F p f) (m+2)
local notation "Z" => center0 (unitaryInvolution F p f)
  (unitaryInvolution_involutive hF) (m := m)

private theorem finrank_le_index_of_fixed {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) [Representation.IsIrreducible σ]
    (x : V) (hx : x ≠ 0) (J : Subgroup G) (hfix : ∀ g ∈ J, σ g x = x) :
    finrank ℂ V ≤ J.index := by
  classical
  let l : (G ⧸ J) → V := Quotient.lift (fun g : G => σ g x) (fun g g' hr => by
    have h := hfix (g⁻¹*g') ((QuotientGroup.leftRel_apply).mp hr)
    calc
      σ g x = σ g (σ (g⁻¹*g') x) := by rw [h]
      _ = σ (g*(g⁻¹*g')) x :=
        (congrArg (fun T : Module.End ℂ V => T x) (map_mul σ g (g⁻¹*g'))).symm
      _ = σ g' x := by rw [mul_inv_cancel_left])
  have hs := span_eq_top_of_irreducible_orbit σ hx l (fun g => ⟨QuotientGroup.mk g,rfl⟩)
  letI : Fintype (G ⧸ J) := Fintype.ofFinite _
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ l) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hs]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_eq_nat_card] at hdim
  exact hdim

/-- The only geometric input is the specified actual projective image
of the standard radical center. Exponent-p lifts carry the line action
back to the original group and hence to its matrix constituent. -/
theorem actual_unitary_component_stabilizer_of_average {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : hypIsotropicLines h r ε)
    (b : S →* socleLift A) (hbs : Function.Surjective b)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hbase : Set.range (fun z : Z => u (socleLiftProjection A (b z.val))) = lineRootElements h L)
    (hf : 1 ≤ f) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (hAdm : ¬ (2*r+ε=3 ∧ p^f=2))
    (hAvg : letI : Fintype Z := Fintype.ofFinite _
      ∀ c : ℂ, representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))≠c • 1)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [Representation.IsIrreducible W.toRepresentation]
    (hW : letI : Fintype Z := Fintype.ofFinite _
      (traceFree (representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))))).val
        ∈ W.toSubmodule) :
    ∃ (η : G →* Equiv.Perm (hypIsotropicLines h r ε)) (v : W.toSubmodule),
        v ≠ 0 ∧
        (∀ g : G, η g L = L → W.toRepresentation g v = v) ∧
        (∀ g : G, η g ∈ lineNormalizer h r ε) ∧
        ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q := by
  classical
  let Q := QuotientGroup.mk' (Subgroup.center G)
  letI : A.simpleSubgroup.Normal := A.minimalNormal.1
  letI : (socleLift A).Normal := inferInstance
  let U := conjugationModel A.simpleSubgroup u
  let φ := U.comp Q
  let η := (linePerm h hr hε).comp φ
  letI : MulAction G (hypIsotropicLines h r ε) := MulAction.compHom _ η
  let J := MulAction.stabilizer G L
  let π := socleLiftProjection A
  let β := (socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))
  letI : Fintype Z := Fintype.ofFinite _
  let M := representedRootAverage ρ β
  let v : W.toSubmodule := ⟨(traceFree M).val,hW⟩
  have hgood := actual_unitary_cover_kernel_coprime hF A e hf b hbs hb
  have hv : v ≠ 0 := by
    intro he
    have he' : (traceFree M).val = 0 := congrArg Subtype.val he
    exact hAvg _ (sub_eq_zero.mp he')
  let pr (z : Z) := u (π (b z.val))
  have hpr : Function.Injective pr := by
    intro z z' hh
    apply root_projective_injective hF hf
    rw [← hb]
    exact congrArg e (u.injective hh)
  have hfix (g : G) (hg : g ∈ J) : W.toRepresentation g v = v := by
    have hg' : linePerm h hr hε (φ g) L = L := hg
    have htr : φ g '' Set.range pr = Set.range pr := by
      rw [hbase,image_lineRootElements_of_admissible h hr hε hn hAdm,hg']
    have he (z : Z) : ∃ z' : Z, pr z' = φ g (pr z) := by
      have hz : φ g (pr z) ∈ φ g '' Set.range pr := ⟨pr z,⟨z,rfl⟩,rfl⟩
      rw [htr] at hz
      exact hz
    choose k hk using he
    have hki : Function.Injective k := by
      intro a c hac
      exact hpr ((φ g).injective ((hk a).symm.trans ((congrArg pr hac).trans (hk c))))
    let κ : Equiv.Perm Z := Equiv.ofBijective k ⟨hki,Finite.surjective_of_injective hki⟩
    have hconj (z : Z) : g * β z * g⁻¹ = β (κ z) := by
      let x := MulAut.conjNormal (H := socleLift A) g (b z.val)
      have hx : u (π x) = φ g (pr z) := by
        simp only [φ,U,pr,conjugationModel,MonoidHom.comp_apply,MonoidHom.coe_mk,
          OneHom.coe_mk,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
        congr 1
      have hp₁ : x ^ p = 1 := by
        simp only [x,← map_pow,root_pow_defining_prime hF z,map_one]
      have hp₂ : (b (κ z).val)^p = 1 := by
        rw [← map_pow,root_pow_defining_prime hF (κ z),map_one]
      have hEq := unique_pow_lift (socleLiftProjection_ker_central A) hgood
        (u.injective (hx.trans (hk z).symm)) hp₁ hp₂
      exact congrArg Subtype.val hEq
    apply Subtype.ext
    change conjugationRepresentation (matrixUnitHom ρ) g (traceFree M).val = _
    rw [traceFree_conjugation,representedRootAverage_conjugation ρ β β g κ hconj]
  refine ⟨η,v,hv,hfix,?_,?_⟩
  · intro g
    change linePerm h hr hε (φ g) ∈ lineNormalizer h r ε
    rw [← coe_linePermEquiv h hr hε]
    exact (linePermEquiv h hr hε (φ g)).property
  intro q
  obtain ⟨z,hz⟩ := socleLiftProjection_surjective A (u.symm q)
  refine ⟨z.val,?_⟩
  have hφ : φ z.val = MulAut.conj q := by
    apply MulEquiv.ext
    intro s
    change u (MulAut.conjNormal (H := A.simpleSubgroup) (Q z.val) (u.symm s)) = q*s*q⁻¹
    have hQ : Q z.val = (π z : G ⧸ Subgroup.center G) := rfl
    rw [hQ,hz]
    have he : MulAut.conjNormal (H := A.simpleSubgroup) ((u.symm q : A.simpleSubgroup) :
          G ⧸ Subgroup.center G) (u.symm s) = u.symm q * u.symm s * (u.symm q)⁻¹ :=
      Subtype.ext rfl
    rw [he,map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  change linePerm h hr hε (φ z.val) = hypProjLineAction h r ε q
  rw [hφ]
  symm
  letI : MulAction (hypPSU h r ε) (hypIsotropicLines h r ε) :=
    hypProjLineMulAction (r := r) (ε := ε) h
  apply (eq_linePerm_iff h hr hε _ _).mpr
  intro T
  rw [← stabilizer_hypProjLine,← stabilizer_hypProjLine]
  exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj q T).symm

/-- Convert nonscalarity of the actual root average between the matrix and
linear-representation models. -/
theorem matrix_root_average_nonscalar {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G)) (b : S →* socleLift A)
    (hAvg : ∀ c : ℂ, unitaryRootAverage hF ((MultiplicityBellForms.representation ρ).comp
      ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))) ≠ c • 1) :
    letI : Fintype Z := Fintype.ofFinite _
    ∀ c : ℂ, representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))≠c • 1 := by
  classical
  intro c hc
  apply hAvg c
  have hMat := congrArg Matrix.toLin' hc
  have htoLin (g : G) : MultiplicityBellForms.representation ρ g =
      Matrix.toLin' (ρ g).val := rfl
  simpa only [representedRootAverage,unitaryRootAverage,Representation.averageMap,
    GroupAlgebra.average,map_smul,map_sum,Representation.asAlgebraHom_of,invOf_eq_inv,
    Matrix.toLin'_one,Module.End.one_eq_id,MonoidHom.comp_apply,htoLin] using hMat

/-- The ordinary specialization using the odd or defining-coprime degree condition. -/
theorem actual_unitary_component_stabilizer {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : hypIsotropicLines h r ε)
    (b : S →* socleLift A) (hbs : Function.Surjective b)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hbase : Set.range (fun z : Z => u (socleLiftProjection A (b z.val))) = lineRootElements h L)
    (hf : 1 ≤ f) (hp2 : p ≠ 2) (hm : 2 ≤ m) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (hd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [Representation.IsIrreducible W.toRepresentation]
    (hW : letI : Fintype Z := Fintype.ofFinite _
      (traceFree (representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))))).val
        ∈ W.toSubmodule) :
    (p^f-1)*(p^f)^m ≤ Fintype.card ι ∧
      ∃ (η : G →* Equiv.Perm (hypIsotropicLines h r ε)) (v : W.toSubmodule),
        v ≠ 0 ∧
        (∀ g : G, η g L = L → W.toRepresentation g v = v) ∧
        (∀ g : G, η g ∈ lineNormalizer h r ε) ∧
        ∀ q : hypPSU h r ε, ∃ g : G, η g = hypProjLineAction h r ε q := by
  obtain ⟨hdeg,hAvg⟩ := actual_unitary_root_degree_and_average hF ρ hρ A e b hb hf hp2 hm hd
  have hAdm : ¬ (2*r+ε=3 ∧ p^f=2) := by
    rintro ⟨-,hq⟩
    have hpdvd : p∣2 := by rw [← hq]; exact dvd_pow_self p (by omega)
    have hp := (Fact.out : p.Prime)
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hpdvd).resolve_left hp.ne_one)
  exact ⟨hdeg,actual_unitary_component_stabilizer_of_average hF h ρ A e u L b hbs hb hbase
    hf hr hε hn hAdm (matrix_root_average_nonscalar hF ρ A b hAvg) W hW⟩

/-- A nonscalar root average generates at most the isotropic-line permutation degree. -/
theorem actual_unitary_component_bound_of_average {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : hypIsotropicLines h r ε)
    (b : S →* socleLift A) (hbs : Function.Surjective b)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hbase : Set.range (fun z : Z => u (socleLiftProjection A (b z.val))) = lineRootElements h L)
    (hf : 1 ≤ f) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (hAdm : ¬ (2*r+ε=3 ∧ p^f=2))
    (hAvg : letI : Fintype Z := Fintype.ofFinite _
      ∀ c : ℂ, representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z)))≠c • 1)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [Representation.IsIrreducible W.toRepresentation]
    (hW : letI : Fintype Z := Fintype.ofFinite _
      (traceFree (representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))))).val
        ∈ W.toSubmodule) :
    finrank ℂ W.toSubmodule ≤ Nat.card (hypIsotropicLines h r ε) := by
  classical
  obtain ⟨η,v,hv,hfix,_,_⟩ := actual_unitary_component_stabilizer_of_average hF h ρ A e u L b hbs hb
    hbase hf hr hε hn hAdm hAvg W hW
  letI : MulAction G (hypIsotropicLines h r ε) := MulAction.compHom _ η
  let J := MulAction.stabilizer G L
  refine (finrank_le_index_of_fixed W.toRepresentation v hv J hfix).trans ?_
  change Nat.card (G ⧸ J) ≤ Nat.card (hypIsotropicLines h r ε)
  let eqv := MulAction.orbitEquivQuotientStabilizer G L
  rw [← Nat.card_congr eqv]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Bound the actual irreducible component by the isotropic line count. -/
theorem actual_unitary_component_bound {G ι : Type*} [Group G] [Finite G]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hρ : Function.Injective ρ)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSU (m+2) (p^f) F))
    (u : A.simpleSubgroup ≃* hypPSU h r ε) (L : hypIsotropicLines h r ε)
    (b : S →* socleLift A) (hbs : Function.Surjective b)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = standardProjective hF)
    (hbase : Set.range (fun z : Z => u (socleLiftProjection A (b z.val))) = lineRootElements h L)
    (hf : 1 ≤ f) (hp2 : p ≠ 2) (hm : 2 ≤ m) (hr : 1 ≤ r) (hε : ε ≤ 1)
    (hn : 3 ≤ 2*r+ε) (hd : Odd (Fintype.card ι) ∨ ¬ (p^f)^m ∣ Fintype.card ι)
    (W : Subrepresentation (conjugationRepresentation (matrixUnitHom ρ)))
    [Representation.IsIrreducible W.toRepresentation]
    (hW : letI : Fintype Z := Fintype.ofFinite _
      (traceFree (representedRootAverage ρ ((socleLift A).subtype.comp (b.comp (Subgroup.subtype Z))))).val
        ∈ W.toSubmodule) :
    (p^f-1)*(p^f)^m ≤ Fintype.card ι ∧
      finrank ℂ W.toSubmodule ≤ Nat.card (hypIsotropicLines h r ε) := by
  classical
  obtain ⟨hdeg,η,v,hv,hfix,_,_⟩ := actual_unitary_component_stabilizer hF h ρ hρ A e u L b hbs hb
    hbase hf hp2 hm hr hε hn hd W hW
  letI : MulAction G (hypIsotropicLines h r ε) := MulAction.compHom _ η
  let J := MulAction.stabilizer G L
  refine ⟨hdeg,(finrank_le_index_of_fixed W.toRepresentation v hv J hfix).trans ?_⟩
  change Nat.card (G ⧸ J) ≤ Nat.card (hypIsotropicLines h r ε)
  let eqv := MulAction.orbitEquivQuotientStabilizer G L
  rw [← Nat.card_congr eqv]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
