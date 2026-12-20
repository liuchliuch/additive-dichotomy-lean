import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddSuzuki
import CFSG.Alternating.Multipliers.OddKernel
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingOutsideSix
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingSix
import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating

/-! The actual odd-dimensional perfect layer with alternating socle, and
its conjugation by the whole finite matrix image. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Equiv NativeResidualAlmostSimple NativeResidualAlmostSimpleOuter
open CFSG.ComponentClassification.CatalogueSchreierAlternating

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev AltGroup (n : ℕ) := alternatingGroup (Fin n)

variable {G : Type*} {ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Small alternating socles are excluded by the identity contribution
to the original fourth moment and the actual outer orders from CFSG. -/
theorem no_small_alternating_socle_of_small_fourth_moment
    (ρ : G →* Matrix.unitaryGroup ι ℂ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : 32 ≤ Fintype.card ι)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : n ≤ 7) (e : A.simpleSubgroup ≃* AltGroup n) : False := by
  classical
  have hn5 : 5 ≤ n := by
    by_contra! h
    have h4 : Nat.card (Fin n) ≤ 4 := by rw [Nat.card_fin]; omega
    let : Group.IsSolvable (AltGroup n) := alternatingGroup.isSolvable h4
    let : IsSimpleGroup A.simpleSubgroup := A.simple
    have hsol := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    exact A.nonabelian (IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsol))
  let Q := G ⧸ Subgroup.center G
  have hOut : Nat.card (Outer A.simpleSubgroup) ≤ 4 := by
    by_cases h6 : n = 6
    · subst n
      exact DegreeSix.outer_card_le_four_of_equiv e
    · have hOut2 := outer_card_dvd_two_of_equiv_outside_six (by omega : n = 5 ∨ 7 ≤ n) e
      exact (Nat.le_of_dvd (by decide : 0 < 2) hOut2).trans (by decide)
  have hIndex : A.simpleSubgroup.index ≤ 4 :=
    (Nat.le_of_dvd Nat.card_pos (index_dvd_card_outer A)).trans hOut
  have hAlt : Nat.card A.simpleSubgroup ≤ 2520 := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    interval_cases n <;> decide
  have hQ : Nat.card Q ≤ 10080 := by
    rw [← A.simpleSubgroup.card_mul_index]
    exact Nat.mul_le_mul hAlt hIndex
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hStrict : Fintype.card ι ^ 4 < 4 * Nat.card Q := by
    exact_mod_cast (degree_pow_four_le_moment_mul_projective_order ρ hm).trans_lt
      (mul_lt_mul_of_pos_right hm (Nat.cast_pos.mpr (Nat.card_pos (α := Q))))
  have := Nat.pow_le_pow_left hd 4
  omega

/-- A literal section of the projective quotient over the actual
alternating socle. The full group acts on this section by genuine
permutations of the original alternating coordinates. -/
structure AlternatingSocleLift
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    (n : ℕ) (e : A.simpleSubgroup ≃* AltGroup n) where
  lift : AltGroup n →* G
  lift_injective : Function.Injective lift
  conjugation : G →* Perm (Fin n)
  projective_lift : ∀ x, QuotientGroup.mk' (Subgroup.center G) (lift x) = (e.symm x).val
  conjugation_lift : ∀ x, conjugation (lift x) = x.val
  conjugation_mem : ∀ g x, g * lift x * g⁻¹ =
    lift (MulAut.conjNormal (H := AltGroup n) (conjugation g) x)

omit [Fintype G] in
/-- A faithful projective projection on the perfect lift gives a
literal alternating subgroup and its ambient permutation action. -/
theorem nonempty_alternatingSocleLift_of_injective
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 8 ≤ n) (e : A.simpleSubgroup ≃* AltGroup n)
    (hinj : Function.Injective (socleLiftProjection A)) :
    Nonempty (AlternatingSocleLift A n e) := by
  let E := socleLift A
  let f := socleLiftProjection A
  let π := QuotientGroup.mk' (Subgroup.center G)
  let : A.simpleSubgroup.Normal := A.minimalNormal.1
  let : E.Normal := inferInstanceAs ((socleLift A).Normal)
  let q := e.toMonoidHom.comp f
  have hq : Function.Surjective q := e.surjective.comp (socleLiftProjection_surjective A)
  have hi : Function.Injective q := e.injective.comp hinj
  let b : E ≃* AltGroup n := MulEquiv.ofBijective q ⟨hi, hq⟩
  let act : Perm (Fin n) →* MulAut (AltGroup n) := MulAut.conjNormal
  let a : Perm (Fin n) ≃* MulAut (AltGroup n) := MulEquiv.ofBijective act
    ⟨CFSG.GroupTheory.AutAlternating.conjNormal_injective_alternatingGroup n (by omega),
      conjugation_surjective (Or.inr (by omega))⟩
  let C : G →* MulAut (AltGroup n) :=
    (MulAut.congr e).toMonoidHom.comp
      ((MulAut.conjNormal (H := A.simpleSubgroup)).comp π)
  let c : G →* Perm (Fin n) := a.symm.toMonoidHom.comp C
  have hC (g : G) (z : E) :
      C g (q z) = q (MulAut.conjNormal (H := E) g z) := by
    change e (MulAut.conjNormal (H := A.simpleSubgroup) (π g) (e.symm (e (f z)))) =
      e (f (MulAut.conjNormal (H := E) g z))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    change π g * π z.val * (π g)⁻¹ = π (g * z.val * g⁻¹)
    rw [map_mul, map_mul, map_inv]
  have hc' (g : G) : act (c g) = C g := a.apply_symm_apply (C g)
  let l : AltGroup n →* G := E.subtype.comp b.symm.toMonoidHom
  have hl : Function.Injective l := Subtype.val_injective.comp b.symm.injective
  have hq' (x : AltGroup n) : q (b.symm x) = x := b.apply_symm_apply x
  have hp (x : AltGroup n) : π (l x) = (e.symm x).val := by
    have h := e.injective (show e (f (b.symm x)) = e (e.symm x) from
      (hq' x).trans (e.apply_symm_apply x).symm)
    exact congrArg Subtype.val h
  have hal (x : AltGroup n) : c (l x) = x.val := by
    apply a.injective
    change act (c (l x)) = act x.val
    rw [hc']
    apply MulEquiv.ext
    intro y
    change e (MulAut.conjNormal (H := A.simpleSubgroup) (π (l x)) (e.symm y)) =
      act x.val y
    rw [hp, MulAut.conjNormal_val, MulAut.conj_apply, map_mul, map_mul, map_inv,
      e.apply_symm_apply, e.apply_symm_apply]
    rfl
  refine ⟨⟨l, hl, c, hp, hal, ?_⟩⟩
  intro g x
  have h : MulAut.conjNormal (H := E) g (b.symm x) =
      b.symm (MulAut.conjNormal (H := AltGroup n) (c g) x) := by
    apply hi
    rw [← hC, hq', hq', ← hc']
  exact congrArg Subtype.val h


/-- Axiom CFSG eliminates the odd central kernel of the actual perfect
socle lift. Its automorphism theorem then transports ambient conjugation
to the original alternating points. -/
theorem nonempty_alternatingSocleLift_odd
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (hd : Odd (Fintype.card ι))
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n : ℕ} (hn : 8 ≤ n) (e : A.simpleSubgroup ≃* AltGroup n) :
    Nonempty (AlternatingSocleLift A n e) := by
  let E := socleLift A
  let f := socleLiftProjection A
  let : Group.IsPerfect E := socleLift_perfect A
  let q := e.toMonoidHom.comp f
  have hq : Function.Surjective q := e.surjective.comp (socleLiftProjection_surjective A)
  have hker : q.ker = f.ker := by
    ext z
    exact e.map_eq_one_iff
  have hc : q.ker ≤ Subgroup.center E := hker ▸ socleLiftProjection_ker_central A
  have ho : Odd (Nat.card q.ker) := hker ▸ odd_card_socle_lift_kernel ρ hf hm hd A
  have hK : q.ker = ⊥ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact Subgroup.eq_bot_of_card_eq q.ker
      (CFSG.Alternating.Multipliers.card_ker_eq_one_of_odd (by omega) q hq hc ho)
  have hi : Function.Injective q := (MonoidHom.ker_eq_bot_iff q).mp hK
  exact nonempty_alternatingSocleLift_of_injective A hn e (fun x y h => hi (congrArg e h))
end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
