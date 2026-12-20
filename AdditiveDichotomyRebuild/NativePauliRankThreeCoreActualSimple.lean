import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSemiSimple
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimePerfectCentralizer

/-! Prime-width normal simple structure in the original rank-three
label action, using the actual physical rank-two involution. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NativeBinaryGLCocycle NativeParitySubdirect
open NativeCentralFittingResidualSocle
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.QuasithinUnique.Setup.Offender

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Every nontrivial perfect minimal normal subgroup is simple in the
canonical prime-width rank-three action with its physical rank-two swap. -/
theorem rank_three_prime_perfect_minimal_simple
    {d : ℕ} (hd : 3 < d) (hp : d.Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) (hN : MinimalNormal N) [Group.IsPerfect N]
    (g : Q) (hg : g^2 = 1)
    (hrank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2) :
    IsSimpleGroup N := by
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = _
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : N.Normal := hN.1
  let ρ := (labelRepresentation Q).comp N.subtype
  let : IsIrreducible ρ :=
    rank_three_prime_perfect_normal_restriction_irreducible hd hp A hA Q hO hT N hN.2.1
  have hI : IsIrrAct (N.map Q.subtype) := by
    intro W hW
    let S : Subrepresentation ρ := ⟨W,fun n _ hw => hW n.val.val ⟨n.val,n.property,rfl⟩ _ hw⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  exact simple_of_minimal_normal_binary_irreducible_rank_two
    hp (by omega) hV Q N hN.1 hN.2.1 hN.2.2 hI g hg hrank

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
