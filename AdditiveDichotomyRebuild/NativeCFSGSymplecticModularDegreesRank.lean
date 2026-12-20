import AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegreesPrime
import CFSG.GroupTheory.WeirSylow.CrossRankLinear
import CFSG.Quasithin.H13.NQBlockPRankProduct
import CFSG.GroupTheory.PRankZeroOfPrimeNotDvd

/-! Binary dimension bounds for actual faithful symplectic actions.
The extension-field degree comes from the binary multiplicative order of
an internally selected primitive prime.  Direct-product p-ranks add, so
the argument applies to arbitrary finite modules, without semisimplicity.
-/
namespace AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
open CFSG.Open Matrix Module
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- Coordinates for the actual full automorphism group of the original
binary space, using an internally chosen finite basis. -/
def matrixCoordinates : (V ≃ₗ[ZMod 2] V) ≃* GL (Fin (finrank (ZMod 2) V)) (ZMod 2) := by
  let β := (Module.finBasisOfFinrankEq (ZMod 2) V rfl).equivFun
  let C : (V ≃ₗ[ZMod 2] V) ≃*
      ((Fin (finrank (ZMod 2) V) → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (finrank (ZMod 2) V) → ZMod 2)) :=
    { toFun f := β.symm.trans (f.trans β)
      invFun g := β.trans (g.trans β.symm)
      left_inv f := by ext x; simp
      right_inv g := by ext x; simp
      map_mul' f g := by ext x; simp }
  exact C.trans (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).symm

/-- CFSG's cross-characteristic p-rank formula, applied to the original
binary space in internally chosen coordinates.  This family-independent
bound is shared by the symplectic and G₂ degree arguments. -/
theorem faithful_binary_rank_bound {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ρ : G →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective ρ) :
    CFSG.pRank p G ≤ finrank (ZMod 2) V / orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpK : ¬ p ∣ Nat.card (ZMod 2) := by
    rw [Nat.card_zmod]
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  let f := (matrixCoordinates (V := V)).toMonoidHom.comp ρ
  have hf' : Function.Injective f := (matrixCoordinates (V := V)).injective.comp hf
  have hr := CFSG.SectionRank.pRank_top_le_of_injective hp.one_lt f hf'
  rw [CFSG.GroupTheory.WeirSylow.pRank_top_gl_eq (hp.odd_of_ne_two hp2) hpK,
    Nat.card_zmod, Fintype.card_fin] at hr
  simpa only [← CFSG.SectionRank.pRank_eq_open_pRank_top, Nat.cast_ofNat] using hr

variable {F : Type} [Field F] [Finite F] {b s : ℕ}

/-- The paper's full binary 2bs lower bound for the actual standard Sp
group.  This bound is over F₂, not an absolute 2b degree bound. -/
theorem faithful_finrank_ge_two_mul (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : StatedSp b F →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective ρ) :
    2 * b * s ≤ finrank (ZMod 2) V := by
  obtain ⟨p, hp, hp2, hord, hdvd⟩ := exists_dimension_prime hF hbs
  have hlow : 1 ≤ CFSG.pRank p (StatedSp b F) := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
    exact CFSG.one_le_pRank_of_dvd_card hp hdvd
  have hbound := hlow.trans (faithful_binary_rank_bound hp hp2 ρ hf)
  rw [hord] at hbound
  simpa only [one_mul] using (Nat.le_div_iff_mul_le (by nlinarith : 0 < 2 * b * s)).mp hbound

/-- Nontriviality of the original standard symplectic action suffices.
Simplicity and hence faithfulness are obtained internally from the family. -/
theorem nontrivial_finrank_ge_two_mul [CharP F 2]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : StatedSp b F →* (V ≃ₗ[ZMod 2] V)) (hnt : ρ ≠ 1) :
    2 * b * s ≤ finrank (ZMod 2) V :=
  faithful_finrank_ge_two_mul hF hbs ρ (action_injective_of_ne_one hF hbs ρ hnt)

/-- Every faithful binary action of finitely many actual symplectic
factors has the sum of their full binary minimum degrees as a lower bound.
The prime, nontrivial p-subgroups, and their independent ranks are outputs
of the imported CFSG theorems, not caller certificates. -/
theorem faithful_pi_finrank_ge {ι : Type} [Fintype ι]
    (hF : Nat.card F = 2 ^ s) (hbs : 4 ≤ b * s)
    (ρ : (ι → StatedSp b F) →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective ρ) :
    Fintype.card ι * (2 * b * s) ≤ finrank (ZMod 2) V := by
  obtain ⟨p, hp, hp2, hord, hdvd⟩ := exists_dimension_prime hF hbs
  have hlow : 1 ≤ CFSG.pRank p (StatedSp b F) := by
    rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
    exact CFSG.one_le_pRank_of_dvd_card hp hdvd
  have hprod : Fintype.card ι ≤ CFSG.pRank p (ι → StatedSp b F) := by
    rw [CFSG.Quasithin.H13.NQBlock.pRank_pi_eq (fun _ : ι => StatedSp b F) hp]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun (_ : ι) _ => hlow))
  have hbound := hprod.trans (faithful_binary_rank_bound hp hp2 ρ hf)
  rw [hord] at hbound
  exact (Nat.le_div_iff_mul_le (by nlinarith : 0 < 2 * b * s)).mp hbound

end
end AdditiveDichotomyRebuild.NativeCFSGSymplecticModularDegrees
