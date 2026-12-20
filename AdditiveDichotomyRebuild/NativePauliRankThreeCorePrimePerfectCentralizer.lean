import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimePerfectRestriction
import AdditiveDichotomyRebuild.NativeSocleSimpleFactorsBasic
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.OffenderField

/-! An actual nontrivial perfect normal subgroup at prime rank has an
abelian centralizer. In particular at most one such minimal normal
subgroup exists in the original binary group. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NativeBinaryGLCocycle NativeParitySubdirect
open NativeCentralFittingResidualSocle NativeSocleSimpleFactorsBasic
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.QuasithinUnique.Setup.Offender

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- A perfect normal subgroup's literal binary commutant is scalar over
its finite endomorphism field. Its actual group centralizer is abelian. -/
theorem rank_three_prime_perfect_normal_centralizer_commutative
    {d : ℕ} (hd : 3 < d) (hp : d.Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hN : N ≠ ⊥) :
    IsMulCommutative (Subgroup.centralizer (N : Set Q)) := by
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = _
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let ρ := (labelRepresentation Q).comp N.subtype
  let : IsIrreducible ρ :=
    rank_three_prime_perfect_normal_restriction_irreducible hd hp A hA Q hO hT N hN
  let τ := Q.subtype.comp N.subtype
  let H := τ.range
  have hI : IsIrrAct H := by
    intro W hW
    let S : Subrepresentation ρ := ⟨W,fun g _ hw => hW (τ g) ⟨g,rfl⟩ _ hw⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  obtain ⟨F,_,_,_,_,_,hcomm,-,-,-⟩ := finite_irreducible_endomorphism_field_core H hI
  let C := Subgroup.centralizer (N : Set Q)
  have hscalar (c : C) : ∃ a : F, ∀ x : V, c.val.val x = a • x := by
    apply (hcomm c.val.val.toLinearMap).mp
    rintro _ ⟨n,rfl⟩ x
    have h := Subgroup.mem_centralizer_iff.mp c.property n.val n.property
    exact congrArg (fun g : Q => g.val x) h.symm
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨x,hx⟩ := hscalar a
  obtain ⟨y,hy⟩ := hscalar b
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change a.val.val (b.val.val v) = b.val.val (a.val.val v)
  rw [hx (b.val.val v),hy v,hy (a.val.val v),hx v,smul_smul,smul_smul,mul_comm x y]

/-- There is at most one actual perfect minimal normal subgroup. The
ambient conjugation kernel may be nontrivial and is abelian. -/
theorem rank_three_prime_perfect_minimal_unique
    {d : ℕ} (hd : 3 < d) (hp : d.Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N M : Subgroup Q) (hN : MinimalNormal N) (hM : MinimalNormal M)
    [Group.IsPerfect N] [Group.IsPerfect M] : N = M := by
  by_contra hne
  let : N.Normal := hN.1
  let : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.2.1
  have hn := rank_three_prime_perfect_normal_centralizer_commutative hd hp A hA Q hO hT N hN.2.1
  have hle : M ≤ Subgroup.centralizer (N : Set Q) :=
    minimalNormal_centralizes M N hM hN (Ne.symm hne)
  apply Group.IsPerfect.not_isMulCommutative M
  apply isMulCommutative_iff.mpr
  intro a b
  apply (Subgroup.inclusion_injective hle)
  rw [map_mul,map_mul]
  exact (isMulCommutative_iff.mp hn) _ _

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
