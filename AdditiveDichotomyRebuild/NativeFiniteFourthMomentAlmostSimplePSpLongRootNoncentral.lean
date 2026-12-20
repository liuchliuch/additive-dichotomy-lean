import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpLongRoot

/-! Noncentrality of the actual odd long-root in the lifted
projective-socle action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Open CFSG.Blueprint CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCSpFull CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open NativeResidualAlmostSimple
open scoped Matrix
noncomputable section
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {a : ℕ}
variable {G : Type*} [Group G]

/-- A nonzero odd-characteristic long root is noncentral in the
faithfully realized projective-socle lift. -/
theorem odd_long_root_noncentral {p : ℕ} [CharP F p] (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (e : A.simpleSubgroup ≃* StatedProj (StatedSp a F)) (b : StatedSp a F →* socleLift A)
    (hb : e.toMonoidHom.comp ((socleLiftProjection A).comp b) = QuotientGroup.mk' _)
    {v : LongRootSpace a F} (hv : v ≠ 0) :
    (b (spTransvection v 1)).val ∉ Subgroup.center G := by
  let x := spTransvection v 1
  intro h
  have hpj : socleLiftProjection A (b x) = 1 := by
    apply Subtype.ext
    change QuotientGroup.mk' (Subgroup.center G) (b x).val = 1
    exact (QuotientGroup.eq_one_iff _).mpr h
  have hq : QuotientGroup.mk' ((StatedScalars (Fin a ⊕ Fin a) F).subgroupOf (StatedSp a F)) x = 1 := by
    rw [← hb]
    exact (congrArg e hpj).trans (map_one e)
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff _).mp hq
  change Matrix.GeneralLinearGroup.scalar (Fin a ⊕ Fin a) c =
    (x : GL (Fin a ⊕ Fin a) F) at hc
  have hc2 := (scalar_mem_statedSp_iff ha c).mp (hc.symm ▸ x.property)
  have hx2 : x^2=1 := by
    apply Subtype.ext
    change (x : GL (Fin a ⊕ Fin a) F)^2 = 1
    rw [← hc, ← map_pow, hc2, map_one]
  have hxp : x ^ p = 1 := longRoot_pow_prime v 1
  have h1 : x = 1 := by
    have h0 := pow_gcd_eq_one.mpr ⟨hx2,hxp⟩
    simpa only [((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).gcd_eq_one, pow_one]
      using h0
  obtain ⟨y,hy⟩ : ∃ y, spForm a F y v ≠ 0 := by
    by_contra! h0
    exact hv (spForm_nondegenerate.2 v h0)
  have ht := congrArg (fun z : StatedSp a F => spEnd z y) h1
  change spEnd (spTransvection v 1) y = _ at ht
  rw [spEnd_spTransvection, spEnd_one, Module.End.one_apply, one_mul, add_eq_left] at ht
  exact hv ((smul_eq_zero.mp ht).resolve_left hy)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
