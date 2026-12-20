import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryWireFaithful
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryStrictFactorBound
import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryFactorPeriod

/-! A concrete simple factor of the binary Pauli quotient receives the
physical wire alternating group. The perfectness of that wire group
places its image inside the factor whenever its outer group is solvable. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open NativeBinaryGLCocycle NativeParityOrthogonalGraph NativeParitySubdirect
open NativeCentralFittingResidualProjective NativeCentralFittingResidualSocle
open NativeSocleSimpleFactorsBasic NativeSocleSimpleFactorsProduct
open GateSemantics ProjectiveTower NativePauliEvenToUnary NativeParityTranspositionTrace
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySymplecticRefinements QuadraticMap
open CFSG.ComponentClassification.OuterAutomorphisms
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem simple_hom_injective_of_ne_one {A H : Type} [Group A] [Group H]
    [IsSimpleGroup A] (f : A →* H) (a : A) (ha : f a ≠ 1) : Function.Injective f := by
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
  · exact h
  · exact (ha (show a ∈ f.ker from h.symm ▸ Subgroup.mem_top a)).elim

/-- Too few intrinsic factors exist for a nontrivial permutation action
of the physical wire alternating group on them. -/
private theorem alternating_fixes_factors {d : ℕ} (hd : 4 ≤ d)
    {N : Type} [Group N] [Finite N] (hCount : Fintype.card (Factor N) ≤ d)
    (f : alternatingGroup (Fin (d+1)) →* Equiv.Perm (Factor N)) :
    ∀ a : alternatingGroup (Fin (d+1)), f a = 1 := by
  classical
  let A := alternatingGroup (Fin (d+1))
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  have ha : 2*Nat.card A = Nat.factorial (d+1) := by
    have : Nontrivial (Fin (d+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    dsimp only [A]
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
  have hb : Nat.card (Equiv.Perm (Factor N)) ≤ Nat.factorial d := by
    rw [Nat.card_perm,Nat.card_eq_fintype_card]
    exact Nat.factorial_le hCount
  have hf : 2*Nat.factorial d < Nat.factorial (d+1) := by
    rw [Nat.factorial_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos d)
  intro a
  by_contra hne
  have hi := Nat.card_le_card_of_injective f (simple_hom_injective_of_ne_one f a hne)
  change Nat.card A ≤ Nat.card (Equiv.Perm (Factor N)) at hi
  omega

/-- Once a simple factor has solvable outer group, any embedded perfect
wire group of automorphisms is already embedded in the factor itself. -/
theorem perfect_automorphism_embedding_into_simple {A S : Type} [Group A] [Group.IsPerfect A]
    [Group S] [IsSimpleGroup S] (hNA : ¬ IsMulCommutative S)
    [Group.IsSolvable (Outer S)] (f : A →* MulAut S) (hf : Function.Injective f) :
    ∃ m : A →* S, Function.Injective m := by
  have hz : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
    · exact h
    · exact (hNA (Subgroup.center_eq_top_iff.mp h)).elim
  have hConj : Function.Injective (MulAut.conj : S →* MulAut S) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have haC : a ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro b
      have h := congrArg (fun g : MulAut S => g b) ha
      change a*b*a⁻¹ = b at h
      exact ((mul_inv_eq_iff_eq_mul).mp h).symm
    rwa [hz,Subgroup.mem_bot] at haC
  let E := MonoidHom.ofInjective (f := (MulAut.conj : S →* MulAut S)) hConj
  let g := f.codRestrict (MulAut.conj : S →* MulAut S).range fun a => by
    obtain ⟨b,hb⟩ := perfect_action_inner f a
    exact ⟨b,hb.symm⟩
  refine ⟨E.symm.toMonoidHom.comp g,E.symm.injective.comp ?_⟩
  exact fun a b h => hf (congrArg Subtype.val h)

/-- A representation of the actual wire alternating group is detected
by one actual minimal normal subgroup and one of its intrinsic simple
factors. The absence of solvable normal subgroups gives the selection. -/
theorem actual_alternating_detects_simple_factor {d e : ℕ}
    (hd : 0 < d) (he : 4 ≤ e) (hed : d ≤ e+1)
    (Q : Subgroup (HyperbolicLinear d)) (hRad : CFSG.solvableRadical Q = ⊥)
    (w : alternatingGroup (Fin (e+1)) →* Q) (hw : Function.Injective w) :
    ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧
      ∃ (i : Factor N) (f : alternatingGroup (Fin (e+1)) →* MulAut i.val), Function.Injective f := by
  classical
  let : Finite (HyperbolicLinear d) := Finite.of_injective
    (fun g : HyperbolicLinear d => (g : HyperbolicSpace d → HyperbolicSpace d))
    DFunLike.coe_injective
  let A := alternatingGroup (Fin (e+1))
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  let : Nontrivial A := IsSimpleGroup.toNontrivial
  have hsol (R : Subgroup Q) (hn : R.Normal) (hs : Group.IsSolvable R) : R = ⊥ := by
    have hh : R ≤ CFSG.solvableRadical Q := le_sSup ⟨hn,hs⟩
    exact le_bot_iff.mp (hRad ▸ hh)
  obtain ⟨a,ha⟩ := exists_ne (1 : A)
  have hag : w a ≠ 1 := fun ht => ha (hw (ht.trans (map_one w).symm))
  have hEx : ∃ R : Subgroup Q, MinimalNormal R ∧ ∃ x ∈ R, x*w a ≠ w a*x := by
    by_contra! hNone
    have hle : socle Q ≤ Subgroup.centralizer ({w a} : Set Q) := by
      apply sSup_le
      intro R hR z hz
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact (hNone R hR z hz).symm
    have hc : w a ∈ Subgroup.centralizer (socle Q : Set Q) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      exact (Subgroup.mem_centralizer_iff.mp (hle hz) (w a) (by simp)).symm
    rw [centralizer_socle_eq_bot hsol,Subgroup.mem_bot] at hc
    exact hag hc
  obtain ⟨N,hmin,z,hz,hne⟩ := hEx
  let : N.Normal := hmin.1
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hmin.2.1
  let hPerfect := minimal_normal_perfect hsol N hmin.2.1 hmin.2.2
  let : Group.IsPerfect N := hPerfect
  have hF := factorization_of_perfect_minimal_normal N hmin
  have hCount := simple_factor_count_lt_binary_half hd hF (Q.subtype.comp N.subtype)
    (Q.subtype_injective.comp N.subtype_injective)
  let α := (MulAut.conjNormal : Q →* MulAut N).comp w
  have halpha : α a ≠ 1 := by
    intro ha'
    have hh : w a*z*(w a)⁻¹=z :=
      congrArg (fun τ : MulAut N => (τ ⟨z,hz⟩).val) ha'
    exact hne ((mul_inv_eq_iff_eq_mul).mp hh).symm
  have hfix (u : A) (i : Factor N) : i.val.map (α u).toMonoidHom = i.val := by
    have hPerm := alternating_fixes_factors he (by omega : Fintype.card (Factor N) ≤ e) ((factorPermutationHom N).comp α) u
    exact congrArg Subtype.val (congrArg (fun p : Equiv.Perm (Factor N) => p i) hPerm)
  let β (i : Factor N) : A →* MulAut i.val :=
    { toFun := fun u => ((α u).subgroupMap i.val).trans (MulEquiv.subgroupCongr (hfix u i))
      map_one' := by
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change α 1 x.val = x.val
        rw [map_one] <;> rfl
      map_mul' := by
        intro u v
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change α (u*v) x.val = α u (α v x.val)
        rw [map_mul] <;> rfl }
  have hBeta (i : Factor N) (u : A) (x : i.val) : ((β i u) x).val = α u x.val := rfl
  have hEx : ∃ i : Factor N, β i a ≠ 1 := by
    by_contra! hNone
    let Fix : Subgroup N :=
      { carrier := {z | α a z = z}
        one_mem' := map_one _
        mul_mem' := fun hx hy => by change α a (_*_) = _; rw [map_mul,hx,hy]
        inv_mem' := fun hx => by change α a (_⁻¹) = _; rw [map_inv,hx] }
    have hEach (i : Factor N) : i.val ≤ Fix := by
      intro x hx
      change α a x = x
      rw [← hBeta i a ⟨x,hx⟩,hNone i] <;> rfl
    have hTop : socle N = ⊤ := by
      apply socle_eq_top
      intro K hK
      let : K.Characteristic := hK
      exact minimal_normal_characteristic_simple N hmin K
    have hFix : (⨆ i : Factor N, i.val) ≤ Fix := iSup_le hEach
    rw [factor_iSup_eq_socle,hTop] at hFix
    apply halpha
    apply MulEquiv.ext
    intro x
    exact hFix (Subgroup.mem_top x)
  obtain ⟨i,hi⟩ := hEx
  exact ⟨N,hmin,hPerfect,i,β i,simple_hom_injective_of_ne_one (β i) a hi⟩

/-- A simple factor of the actual quotient receives the physical
alternating group. Keeping the quotient as an ordinary parameter also
keeps its subgroup instances outside dependent local `let` binders. -/
abbrev HasAlternatingSimpleFactor (d : ℕ) (Q : Type*) [Group Q] : Prop :=
  ∃ N : Subgroup Q, MinimalNormal N ∧ Group.IsPerfect N ∧
    ∃ (i : Factor N) (f : alternatingGroup (Fin (d+1)) →* MulAut i.val), Function.Injective f

/-- The original odd sector finds its own minimal normal subgroup and
intrinsic simple factor receiving the actual wire alternating group. -/
theorem oddLogical_alternating_detects_simple_factor {d : ℕ} (hd : 4 ≤ d)
    (G : GateLibrary) (hG : libraryCommutesWithGlobals G)
    [Fintype (widthGroup G (d+1))]
    (s : System (Label d) (parityLabels (d+1) 0)) :
    let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
    ∀ (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _)),
      (∀ p q : Label d, binaryValue s p q = polar (hyperbolicForm d) p.toAdd q.toAdd) →
      FiniteMoment.fourthMoment (fun g => (oddLogicalUnitary G hG (d+1) g).val) = 2 →
      let Q := canonicalLabelQuotient s u hn
      HasAlternatingSimpleFactor d Q := by
  classical
  dsimp only
  intro hn hPair hm
  let u := parityWidthRepresentation G (d+1) 0 (widthGroup_preserves_evenParity G hG (d+1))
  let Q := canonicalLabelQuotient s u hn
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  let c : Fin (d+1) := ⟨2,by omega⟩
  have hij : i ≠ j := fun h => by cases congrArg Fin.val h
  have hic : i ≠ c := fun h => by cases congrArg Fin.val h
  have hjc : j ≠ c := fun h => by cases congrArg Fin.val h
  have hRad : CFSG.solvableRadical Q = ⊥ := (oddLogical_unitary_pauli_perfect_minimal_normal
    (d := d) (by omega) G hG s i j c hij hic hjc hn hPair hm).1
  obtain ⟨w,hw⟩ := oddLogical_wire_permutation_embedding (d := d) hd G hG s hn
  exact actual_alternating_detects_simple_factor (d := d) (e := d)
    (by omega) hd (Nat.le_succ d) Q hRad (w.comp (alternatingGroup _).subtype)
    (hw.comp (alternatingGroup _).subtype_injective)

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
