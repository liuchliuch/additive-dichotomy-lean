import AdditiveDichotomyRebuild.NativePauliTransitiveCoreAlternatingOrder
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreWireEmbedding
import CFSG.GH74.GLS.C3.Layer1.St1RigTwoGrp
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwo
import CFSG.LocalAnalysis.ComponentInitial.DiagonalSemilinear
import CFSG.LocalAnalysis.SectionRank.AlternatingCover
import CFSG.LocalAnalysis.ComponentInitial.BinaryNonsingularStabilizer
import CFSG.LocalAnalysis.SectionRank.CentralLift
import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank
import CFSG.LocalAnalysis.SectionRank.TwoGenerators
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2CoprimeSylowCyclic
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2DihedralSylow

/-! Odd-characteristic projective linear groups of degree two cannot occur as
the actual simple normal socle of the prime-width Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
open CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open CFSG.GorensteinWalter
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance oddPSL2PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPSL2PrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A perfect subgroup maps into the normal subgroup whenever conjugation is
faithful and the normal subgroup has solvable outer automorphism group. -/
theorem perfect_image_le_faithful_normal
    {A U : Type*} [Group A] [Group.IsPerfect A] [Group U]
    {N : Subgroup U} [N.Normal] [Group.IsSolvable (Outer N)]
    (hinj : Function.Injective (MulAut.conjNormal (H := N)))
    (f : A →* U) : f.range ≤ N := by
  rintro _ ⟨a,rfl⟩
  let action : U →* MulAut N := MulAut.conjNormal
  obtain ⟨x,hx⟩ := perfect_action_inner (action.comp f) a
  have he : MulAut.conjNormal (x : U) = MulAut.conj x := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_inv]
  have h : f a = x.val := hinj (hx.trans he.symm)
  rw [h]
  exact x.property

private abbrev headPoint {n : ℕ} (hn : 8 ≤ n) (j : Fin 2) : Fin n := ⟨j,by omega⟩

private abbrev pairPoint {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) (j : Fin 2) : Fin n :=
  ⟨2+2*k+j,by omega⟩

private theorem head_ne {n : ℕ} (hn : 8 ≤ n) : headPoint hn 0 ≠ headPoint hn 1 := by
  intro h
  have he := congrArg Fin.val h
  change 0 = 1 at he
  omega

private theorem pair_ne {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) :
    pairPoint hn k 0 ≠ pairPoint hn k 1 := by
  intro h
  have he := congrArg Fin.val h
  change 2+2*k.val+0 = 2+2*k.val+1 at he
  omega

private theorem pair_ne_head {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) (i j : Fin 2) :
    pairPoint hn k i ≠ headPoint hn j := by
  intro h
  have he := congrArg Fin.val h
  change 2+2*k.val+i.val = j.val at he
  omega

private theorem pair_ne_pair {n : ℕ} (hn : 8 ≤ n) {k l : Fin 3}
    (hkl : k ≠ l) (i j : Fin 2) : pairPoint hn k i ≠ pairPoint hn l j := by
  intro h
  apply hkl
  apply Fin.ext
  have he := congrArg Fin.val h
  change 2+2*k.val+i.val = 2+2*l.val+j.val at he
  omega

open Equiv in
private theorem swaps_commute {α : Type*} [DecidableEq α] {a b c e : α}
    (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) :
    Commute (swap a b) (swap c e) := by
  have h : Perm.Disjoint (swap a b) (swap c e) := by
    intro x
    by_cases hxa : x = a
    · subst x
      exact Or.inr (swap_apply_of_ne_of_ne hac hae)
    by_cases hxb : x = b
    · subst x
      exact Or.inr (swap_apply_of_ne_of_ne hbc hbe)
    exact Or.inl (swap_apply_of_ne_of_ne hxa hxb)
  exact h.commute

open Equiv in
private def pairRotation {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) :
    alternatingGroup (Fin n) :=
  ⟨swap (headPoint hn 0) (headPoint hn 1) * swap (pairPoint hn k 0) (pairPoint hn k 1),
    Perm.mem_alternatingGroup.mpr (by
      rw [Perm.sign_mul,Perm.sign_swap (head_ne hn),Perm.sign_swap (pair_ne hn k)]
      simp)⟩

open Equiv in
private theorem pairRotation_sq {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) :
    pairRotation hn k ^ 2 = 1 := by
  apply Subtype.ext
  have h := swaps_commute (pair_ne_head hn k 0 0).symm (pair_ne_head hn k 1 0).symm
    (pair_ne_head hn k 0 1).symm (pair_ne_head hn k 1 1).symm
  change (swap (headPoint hn 0) (headPoint hn 1) *
    swap (pairPoint hn k 0) (pairPoint hn k 1)) ^ 2 = 1
  rw [h.mul_pow]
  simp [pow_two,Equiv.swap_mul_self]

open Equiv in
private theorem pairRotation_commute {n : ℕ} (hn : 8 ≤ n) {k l : Fin 3} (hkl : k ≠ l) :
    Commute (pairRotation hn k) (pairRotation hn l) := by
  let t := swap (headPoint hn 0) (headPoint hn 1)
  let u := swap (pairPoint hn k 0) (pairPoint hn k 1)
  let v := swap (pairPoint hn l 0) (pairPoint hn l 1)
  have htu : Commute t u :=
    swaps_commute (pair_ne_head hn k 0 0).symm (pair_ne_head hn k 1 0).symm
      (pair_ne_head hn k 0 1).symm (pair_ne_head hn k 1 1).symm
  have htv : Commute t v :=
    swaps_commute (pair_ne_head hn l 0 0).symm (pair_ne_head hn l 1 0).symm
      (pair_ne_head hn l 0 1).symm (pair_ne_head hn l 1 1).symm
  have huv : Commute u v := swaps_commute (pair_ne_pair hn hkl 0 0)
    (pair_ne_pair hn hkl 0 1) (pair_ne_pair hn hkl 1 0) (pair_ne_pair hn hkl 1 1)
  have ht : Commute t t := Commute.refl t
  exact Subtype.ext ((ht.mul_right htv).mul_left (htu.symm.mul_right huv)).eq

open Equiv in
private theorem pairRotation_pow_fixes {n : ℕ} (hn : 8 ≤ n) {k l : Fin 3}
    (hkl : k ≠ l) (m : ℕ) :
    ((pairRotation hn k ^ m : alternatingGroup (Fin n)) : Perm (Fin n))
      (pairPoint hn l 0) = pairPoint hn l 0 := by
  rw [SubgroupClass.coe_pow]
  apply Perm.pow_apply_eq_self_of_apply_eq_self _ m
  change (swap (headPoint hn 0) (headPoint hn 1) *
    swap (pairPoint hn k 0) (pairPoint hn k 1)) (pairPoint hn l 0) = _
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (pair_ne_pair hn hkl.symm 0 0)
    (pair_ne_pair hn hkl.symm 0 1), swap_apply_of_ne_of_ne
    (pair_ne_head hn l 0 0) (pair_ne_head hn l 0 1)]

open Equiv in
private theorem pairRotation_moves {n : ℕ} (hn : 8 ≤ n) (k : Fin 3) :
    (pairRotation hn k : Perm (Fin n)) (pairPoint hn k 0) ≠ pairPoint hn k 0 := by
  change (swap (headPoint hn 0) (headPoint hn 1) *
    swap (pairPoint hn k 0) (pairPoint hn k 1)) (pairPoint hn k 0) ≠ _
  rw [Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne (pair_ne_head hn k 1 0) (pair_ne_head hn k 1 1)]
  exact (pair_ne hn k).symm

open Equiv CFSG.SectionRank in
/-- Three commuting even involutions with independent tail pairs give the
rank-three elementary abelian subgroup of every alternating group on at
least eight letters. -/
theorem three_le_two_rank_alternating {n : ℕ} (hn : 8 ≤ n) :
    3 ≤ CFSG.Open.pRank 2 (⊤ : Subgroup (alternatingGroup (Fin n))) := by
  let G := alternatingGroup (Fin n)
  let F₀ : Unit →* G := 1
  have hF₀ : Function.Injective F₀ := fun a b _ => Subsingleton.elim a b
  have hnot : ∀ {k : Fin 3} {g : G}, (g : Perm (Fin n)) (pairPoint hn k 0) = pairPoint hn k 0 →
      g ≠ pairRotation hn k := by
    rintro k g hg rfl
    exact pairRotation_moves hn k hg
  obtain ⟨F₁,hF₁,hc₁,hp₁,hcard₁,hr₁⟩ := exists_extend (fun a b => Subsingleton.elim _ _)
    (fun a => Subsingleton.elim _ _) (k := 0) (by simp) F₀ hF₀
    (y := pairRotation hn 0) (pairRotation_sq hn 0)
    (by
      rintro ⟨u,hu⟩
      exact hnot (k := 0) (g := F₀ u) (by simp [F₀]) hu)
    (fun u => by simp [F₀])
  have hF₁ap : ∀ u, (F₁ u : Perm (Fin n)) (pairPoint hn 1 0) = pairPoint hn 1 0 ∧
      (F₁ u : Perm (Fin n)) (pairPoint hn 2 0) = pairPoint hn 2 0 := by
    intro u
    obtain ⟨u',m,hu⟩ := hr₁ u
    rw [hu]
    simp only [F₀,MonoidHom.one_apply,one_mul]
    exact ⟨pairRotation_pow_fixes hn (by decide) m,pairRotation_pow_fixes hn (by decide) m⟩
  obtain ⟨F₂,hF₂,hc₂,hp₂,hcard₂,hr₂⟩ := exists_extend hc₁ hp₁ hcard₁ F₁ hF₁
    (y := pairRotation hn 1) (pairRotation_sq hn 1)
    (by
      rintro ⟨u,hu⟩
      exact hnot (k := 1) (g := F₁ u) (hF₁ap u).1 hu)
    (fun u => by
      obtain ⟨u',m,hu⟩ := hr₁ u
      rw [hu]
      simp only [F₀,MonoidHom.one_apply,one_mul]
      exact (pairRotation_commute hn (by decide)).pow_left m)
  have hF₂ap : ∀ u, (F₂ u : Perm (Fin n)) (pairPoint hn 2 0) = pairPoint hn 2 0 := by
    intro u
    obtain ⟨u',m,hu⟩ := hr₂ u
    rw [hu,Subgroup.coe_mul,Perm.mul_apply,
      pairRotation_pow_fixes hn (k := 1) (l := 2) (by decide) m]
    exact (hF₁ap u').2
  obtain ⟨F₃,hF₃,hc₃,hp₃,hcard₃,-⟩ := exists_extend hc₂ hp₂ hcard₂ F₂ hF₂
    (y := pairRotation hn 2) (pairRotation_sq hn 2)
    (by
      rintro ⟨u,hu⟩
      exact hnot (k := 2) (g := F₂ u) (hF₂ap u) hu)
    (fun u => by
      obtain ⟨u',m,hu⟩ := hr₂ u
      obtain ⟨u'',m',hu'⟩ := hr₁ u'
      rw [hu,hu']
      simp only [F₀,MonoidHom.one_apply,one_mul]
      exact ((pairRotation_commute hn (by decide)).pow_left m').mul_left
        ((pairRotation_commute hn (by decide)).pow_left m))
  exact le_pRank_of_injective (by norm_num) hc₃ hp₃ hcard₃ F₃ hF₃ le_top

private theorem oddPSL2_automorphism_order {N : Type*} [Group N] {p f : ℕ}
    [Fact p.Prime] (hf : 1 ≤ f) (e : N ≃* PSL2 (GaloisField p f)) :
    Nat.card (MulAut N) = p^f*((p^f)^2-1)*f := by
  have hq := GaloisField.card p f (by omega)
  rw [Nat.card_congr (MulAut.congr e).toEquiv,
    ← Nat.card_congr (semilinearEquivAut (GaloisField p f)).toEquiv, SemidirectProduct.card,
    pgl2_card_formula, hq,
    (CFSG.LocalAnalysis.ComponentInitial.card_ringAut_and_isCyclic Fact.out _ hq).1]

private theorem defining_prime_power_dvd_psl2 {p f : ℕ} [Fact p.Prime] (hf : 0 < f) :
    p^f ∣ Nat.card (PSL2 (GaloisField p f)) := by
  let K := GaloisField p f
  let R := (default : Sylow p (PSL2 (GaloisField p f)))
  have hK : Nat.card K = p^f := GaloisField.card p f hf.ne'
  obtain ⟨e⟩ := CFSG.BenderSuzuki.External.huppert_II_8_2_a_sylow_equiv_additive hK R
  have hR : Nat.card (R : Subgroup (PSL2 (GaloisField p f))) = p^f := by
    rw [← Nat.card_congr e.toEquiv]
    exact hK
  rw [← hR]
  exact Subgroup.card_subgroup_dvd_card _

private theorem oddPSL2_outer_solvable (p f : ℕ) [Fact p.Prime] :
    Group.IsSolvable (Outer (PSL2 (GaloisField p f))) := by
  let K := GaloisField p f
  let : Group.IsSolvable (Outer (coordinateG K)) := coordinateOuter_solvable K
  exact Group.isSolvable_of_surjective (coordinateOuterEquivPSL K).surjective

private theorem oddPSL2_no_alternating_embedding_large {n p f : ℕ} [Fact p.Prime]
    (hn : 8 ≤ n) (hp : p ≠ 2) (hf : 0 < f)
    (a : alternatingGroup (Fin n) →* PSL2 (GaloisField p f)) (ha : Function.Injective a) : False := by
  let K := GaloisField p f
  have hp' : p.Prime := Fact.out
  have hK : IsOddPrimePower (Nat.card K) :=
    ⟨p,f,hp',hp'.odd_of_ne_two hp,hf,GaloisField.card p f hf.ne'⟩
  let R := (default : Sylow 2 (PSL2 K))
  obtain ⟨k,hk,he⟩ := psl2_odd_hasDihedralSylowTwo_model K hK R
  have hr : CFSG.pRank 2 (R : Subgroup (PSL2 K)) ≤ 2 := by
    apply CFSG.GH74.GLS.C3.Layer1.PumpRigid.pRank_le_two_of_dihedral_or_semidihedral
    exact Or.inl ⟨k+1,by omega,by simpa using he⟩
  have hlarge : CFSG.Open.pRank 2 (⊤ : Subgroup (PSL2 K)) ≤ 2 := by
    rw [← CFSG.SectionRank.pRank_eq_open_pRank_top, ← (CFSG.SectionRank.pRank_sylow R).2]
    exact hr
  have hle := CFSG.SectionRank.pRank_top_le_of_injective (by decide : 1 < 2) a ha
  have h3 := three_le_two_rank_alternating hn
  omega

private theorem oddPSL2_defining_prime_of_alternating {n p f : ℕ} [Fact p.Prime]
    (hn : 6 ≤ n) (hf : 0 < f) (hfield : 7 ≤ p^f)
    (a : alternatingGroup (Fin n) →* PSL2 (GaloisField p f)) (ha : Function.Injective a) : p = 3 := by
  by_contra hp
  let K := GaloisField p f
  have hK : Nat.card K = p^f := GaloisField.card p f hf.ne'
  have hK7 : 7 ≤ Nat.card K := by rw [hK]; exact hfield
  have hcop : Nat.Coprime 3 (Nat.card K) := by
    rw [hK,Nat.coprime_pow_right_iff hf]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
      hp (((Fact.out : p.Prime).eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  let R := (default : Sylow 3 (PSL2 (GaloisField p f)))
  have hc : IsCyclic R := psl2_sylow_isCyclic_of_coprime_field_card K hK hK7 3
    (by decide) hcop R
  have hr : CFSG.Open.pRank 3 (R : Subgroup (PSL2 (GaloisField p f))) ≤ 1 :=
    CFSG.SectionRank.pRank_le_one_of_isCyclic Nat.prime_three hc
  rw [(CFSG.SectionRank.pRank_sylow R).1] at hr
  have hle := CFSG.SectionRank.pRank_top_le_of_injective (by decide : 1 < 3) a ha
  have h2 : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup (alternatingGroup (Fin n))) :=
    CFSG.SectionRank.le_pRank (by decide : 1 < 3) le_top
      (CFSG.SectionRank.isElemAbelian_sylowThreeAlt hn) (CFSG.SectionRank.card_sylowThreeAlt hn)
  omega

private theorem oddPSL2_field_lower_bound {p f d : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hf : 0 < f) (hd : 5 ≤ d)
    (hdiv : 2^(2*d)-1 ∣ p^f*((p^f)^2-1)*f) :
    7 ≤ p^f := by
  have hp' : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp'.two_le; omega
  have hp2 : 9 ≤ p^2 := Nat.pow_le_pow_left hp3 2
  by_contra hnot
  have hf1 : f = 1 := by
    by_contra h
    exact hnot ((by decide : 7 ≤ 9).trans (hp2.trans (Nat.pow_le_pow_right hp'.pos (by omega))))
  subst f
  simp only [pow_one,mul_one] at hdiv hnot
  have h1023 : 1023 ≤ 2^(2*d)-1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ 2*d by omega)
    omega
  obtain h | h | h | h : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  all_goals
    subst p
    have hle := Nat.le_of_dvd (by decide : 0 < _ ) hdiv
    omega

private theorem no_three_power_psl2_at_width_five {f : ℕ} (hf : 0 < f)
    (hSp : 3^f ∣ Nat.card (StatedSp 5 (ZMod 2)))
    (hAut : 2^(2*5)-1 ∣ 3^f*((3^f)^2-1)*f) : False := by
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero f (by decide : (3 : ℕ) ≠ 0))
    (Nat.card_pos (α := StatedSp 5 (ZMod 2))).ne').mpr hSp 3
  rw [Nat.factorization_pow_self Nat.prime_three,symplectic_order_three_factorization] at hv
  have hfact : (5 : ℕ).factorial.factorization 3 = 1 := by
    rw [show (5 : ℕ).factorial = 3 * 40 by decide,
      Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (40 : ℕ) ≠ 0),Finsupp.add_apply,
      Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (40 : ℕ))]
  rw [hfact] at hv
  have h31 := (by decide : 31 ∣ 2^(2*5)-1).trans hAut
  interval_cases f <;> exact (by decide : ¬ 31 ∣ _) h31

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The order of any subgroup of the actual Pauli quotient divides the
order of the full binary symplectic group. -/
theorem card_actualPauli_subgroup_dvd_statedSp
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (N : Subgroup (linearPauliAction s L hN).range) :
    Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)) := by
  let U := (linearPauliAction s L hN).range
  obtain ⟨sEquiv⟩ := nonempty_isometryGroup_mulEquiv_statedSp (form_alternating s)
    (form_nondegenerate s) (physical_label_dimension s)
  let ι := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)).toMonoidHom
  let inc := ι.comp (U.subtype.comp N.subtype)
  let ρ := inc.codRestrict (TauCeti.BilinForm.isometryGroup (form s)) (fun a =>
    TauCeti.BilinForm.mem_isometryGroup_iff.mpr (mem_bilinIsometryGroup.mp
      (linearPauliAction_range_le s L hN a.val.property)))
  have hρ : Function.Injective ρ := fun a c hc => Subtype.ext (Subtype.ext
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive P)).injective
      (congrArg Subtype.val hc)))
  rw [← Nat.card_congr sEquiv.toEquiv]
  exact Subgroup.card_dvd_of_injective ρ hρ

/-- The physical wire alternating group embeds in a normal Pauli subgroup
with faithful conjugation and solvable outer automorphism group. -/
theorem actualPauli_alternating_embeds_faithful_normal
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hd : 4 ≤ d) (N : Subgroup (linearPauliAction s L hN).range)
    [N.Normal] [Group.IsSolvable (Outer N)]
    (hfaith : Function.Injective (MulAut.conjNormal (H := N))) :
    ∃ a : alternatingGroup (Fin (d+1)) →* N, Function.Injective a := by
  let U := (linearPauliAction s L hN).range
  let A := alternatingGroup (Fin (d+1))
  let : Group.IsPerfect A := ⟨commutator_alternatingGroup_eq_top
    (by rw [Nat.card_fin]; omega)⟩
  let w : A →* U := (wirePauliAction s L hN hperm).comp A.subtype
  have hw : Function.Injective w :=
    (wirePauliAction_injective s L hN hperm (by omega)).comp A.subtype_injective
  let a := w.codRestrict N (fun x =>
    perfect_image_le_faithful_normal hfaith w (show w x ∈ w.range from ⟨x,rfl⟩))
  exact ⟨a,fun x y hxy => hw (congrArg Subtype.val hxy)⟩

/-- The normal simple Pauli socle cannot be a projective special linear
group of degree two in odd characteristic. -/
theorem actualPauli_prime_simple_socle_not_odd_psl2
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ (¬ IsMulCommutative N) ∧
      ∀ (p f : ℕ) [Fact p.Prime], p ≠ 2 → 0 < f → ¬ Nonempty (N ≃* PSL2 (GaloisField p f)) := by
  intro U
  obtain ⟨N,hn,hs,hna,hfaith,hdiv⟩ := actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hna,?_⟩
  intro p f hpFact hp2 hf he
  obtain ⟨e⟩ := he
  let : N.Normal := hn
  let : Group.IsSolvable (Outer (PSL2 (GaloisField p f))) := oddPSL2_outer_solvable p f
  let : Group.IsSolvable (Outer N) := solvable_of_equiv e.symm
  have hd5 : 5 ≤ d := by
    by_contra h
    have : d = 4 := by omega
    subst d
    exact (by decide : ¬ (4 : ℕ).Prime) hp
  obtain ⟨a,ha⟩ := actualPauli_alternating_embeds_faithful_normal
    s L hN hperm (by omega) N hfaith
  let j := e.toMonoidHom.comp a
  have hj : Function.Injective j := e.injective.comp ha
  by_cases h7 : 7 ≤ d
  · exact oddPSL2_no_alternating_embedding_large (by omega) hp2 hf j hj
  have hd5' : d = 5 := by
    by_contra h
    have : d = 6 := by omega
    subst d
    exact (by decide : ¬ (6 : ℕ).Prime) hp
  have hAuto := hdiv
  rw [oddPSL2_automorphism_order hf e] at hAuto
  have hfield := oddPSL2_field_lower_bound hp2 hf hd5 hAuto
  have hp3 := oddPSL2_defining_prime_of_alternating (by omega) hf hfield j hj
  subst p
  have hNSp := card_actualPauli_subgroup_dvd_statedSp s L hN N
  rw [Nat.card_congr e.toEquiv] at hNSp
  subst d
  exact no_three_power_psl2_at_width_five hf
    ((defining_prime_power_dvd_psl2 hf).trans hNSp) hAuto

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
