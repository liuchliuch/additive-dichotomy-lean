import CFSG.Alternating.Multipliers.OddKernel
import CFSG.GH74.Uniqueness.SU.SU13TA1Invol

/-! The actual central kernel over alternating degree at least eight is
controlled by the odd-kernel theorem and the perfect two-kernel bound. -/
namespace AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover

open Subgroup CFSG.Alternating.Multipliers CFSG.LocalAnalysis.ComponentInitial
open CFSG.GH74.Uniqueness.SU.SU13.TA

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Group E] [Finite E] [Group.IsPerfect E] {n : ℕ}

theorem card_alternating_kernel_le_two (hn : 8 ≤ n)
    (p : E →* alternatingGroup (Fin n)) (hp : Function.Surjective p)
    (hc : p.ker ≤ center E) : Nat.card p.ker ≤ 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  let S := alternatingGroup (Fin (m+2))
  let K := p.ker
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 K) := Sylow.nonempty
  let T : Subgroup E := (P : Subgroup K).map K.subtype
  have hTK : T ≤ K := by
    rintro _ ⟨x,_,rfl⟩
    exact x.2
  let : T.Normal := normal_of_le_center (hTK.trans hc)
  let q := QuotientGroup.mk' T
  let η : E ⧸ T →* S := QuotientGroup.lift T p hTK
  have hη : Function.Surjective η := by
    intro x
    obtain ⟨y,rfl⟩ := hp x
    exact ⟨q y,rfl⟩
  have hηK : η.ker = K.map q := QuotientGroup.ker_lift _ _ _
  have hcentral : η.ker ≤ center (E ⧸ T) := by
    rw [hηK]
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_center_iff]
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective T y
    rw [← map_mul,← map_mul,mem_center_iff.mp (hc hx) u]
  have hK : Nat.card K = Nat.card η.ker * 2 ^ (Nat.card K).factorization 2 := by
    have h₁ : Nat.card E = Nat.card (E ⧸ T) * Nat.card T :=
      T.card_eq_card_quotient_mul_card_subgroup
    have h₂ : Nat.card (E ⧸ T) = Nat.card S * Nat.card η.ker := by
      rw [η.ker.card_eq_card_quotient_mul_card_subgroup,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective η hη).toEquiv]
    have h₃ : Nat.card E = Nat.card S * Nat.card K := by
      rw [K.card_eq_card_quotient_mul_card_subgroup,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv]
    have h₄ : Nat.card T = Nat.card P := Subgroup.card_map_of_injective K.subtype_injective
    rw [h₁,h₂,h₄,Sylow.card_eq_multiplicity,mul_assoc] at h₃
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h₃.symm
  have hodd : Odd (Nat.card η.ker) := by
    have hm := Nat.coprime_ordCompl Nat.prime_two (Nat.card_pos (α := K)).ne'
    have hdiv : Nat.card K / 2 ^ (Nat.card K).factorization 2 = Nat.card η.ker :=
      calc
        _ = (Nat.card η.ker * 2 ^ (Nat.card K).factorization 2) /
            2 ^ (Nat.card K).factorization 2 := congrArg (fun i => i / 2 ^ (Nat.card K).factorization 2) hK
        _ = _ := Nat.mul_div_cancel _ (pow_pos two_pos _)
    rw [hdiv] at hm
    exact Nat.coprime_two_left.mp hm
  have hOne := card_ker_eq_one_of_odd (by omega) η hη hcentral hodd
  rw [hOne,one_mul] at hK
  exact alternating_perfect_central_two_kernel_order_at_most_two (by omega) p hp hc (IsPGroup.of_card hK)

theorem alternating_twoCover_or_injective (hn : 8 ≤ n)
    (p : E →* alternatingGroup (Fin n)) (hp : Function.Surjective p) (hc : p.ker ≤ center E) :
    Function.Injective p ∨ TwoCover p := by
  have hK := card_alternating_kernel_le_two hn p hp hc
  rcases (show Nat.card p.ker = 1 ∨ Nat.card p.ker = 2 by have := Nat.card_pos (α := p.ker); omega)
    with h | h
  · exact Or.inl ((MonoidHom.ker_eq_bot_iff p).mp (Subgroup.eq_bot_of_card_eq _ h))
  · exact Or.inr ⟨hp,hc,h,inferInstance⟩

end
end AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover
