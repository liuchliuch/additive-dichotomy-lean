import AdditiveDichotomyRebuild.NativePauliRankThreeCoreDyadicLinearParameters
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLinearSinger

/-! A field-four linear torus in either residual degree gives the
forbidden pair on the actual near-Singer moving space. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap GateSemantics ProjectiveTower NativePauliEvenToUnary
open NativeBinaryGLCocycle NativePauliTransitiveCore NativeParitySubdirect
open NativeParityTranspositionTrace NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeParityOrthogonalGraph
open CFSG.Blueprint CFSG.Timmesfeld CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Both remaining field-four linear degrees carry one element whose
two coprime prime periods are incompatible with the actual polar form. -/
theorem no_field_four_PSL_of_split_nearSinger
    {d m : ℕ} (hd : 16 ≤ d) (hdm : d-1 ≤ m)
    {N : Type} [Group N] (hModel : LieModel N .PSL m 2 2)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (ρ : N →* HyperbolicLinear d) (hρ : Function.Injective ρ)
    (hO : ∀ g x, A (ρ g x) = A x) : False := by
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*(d-1)) (by omega) (by omega)
  obtain ⟨q,hq⟩ := exists_isPrimitivePrimeDivisor (k := d-1) (by omega) (by omega)
  have hrq : r ≠ q := by
    rintro rfl
    have h := (primitive_binary_order (by omega : 0 < 2*(d-1)) hr).symm.trans
      (primitive_binary_order (by omega : 0 < d-1) hq)
    omega
  have hqD : q ∣ 2^(2*(d-1))-1 :=
    hq.dvd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_left (d-1) 2))
  have hrqC : Nat.Coprime r q := (Nat.coprime_primes hr.prime hq.prime).mpr hrq
  have hdiv := hrqC.mul_dvd_of_dvd_of_dvd hr.dvd hqD
  have hC {u e : ℕ} (h : IsPrimitivePrimeDivisor u e) (he : 2 < e) : Nat.Coprime u 3 := by
    apply (h.prime.coprime_iff_not_dvd).mpr
    intro hu
    have hu3 := (Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_three).mp hu
    exact h.2.2 2 (by decide) he (hu3.symm ▸ (by decide : 3 ∣ 2^2-1))
  have hcop : Nat.Coprime (r*q) 3 := (hC hr (by omega)).mul_left (hC hq (by omega))
  obtain ⟨K,_,_,hK,⟨E⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hModel
  let : CharP K 2 := finite_field_prime_power_characteristic Nat.prime_two (by decide : 1 ≤ 2) hK
  obtain ⟨z,hz⟩ := exists_order_in_projectiveSL_four_of_torus hK (by omega) hdm hdiv hcop
  let a := ρ (E.symm z)
  have ha : orderOf a = r*q :=
    (orderOf_injective ρ hρ (E.symm z)).trans ((E.symm.orderOf_eq z).trans hz)
  let g := a^q
  let c := a^r
  have hg : orderOf g = r := by
    rw [orderOf_pow_of_dvd hq.prime.ne_zero (ha.symm ▸ dvd_mul_left _ _),ha,
      Nat.mul_div_cancel _ hq.prime.pos]
  have hc : orderOf c = q := by
    rw [orderOf_pow_of_dvd hr.prime.ne_zero (ha.symm ▸ dvd_mul_right _ _),ha,
      Nat.mul_comm r q,Nat.mul_div_cancel _ hr.prime.pos]
  have hgc : Commute g c := ((Commute.refl a).pow_left q).pow_right r
  let B := polarBilin A
  have hB : B.Nondegenerate := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact standard_quadratic_nondegenerate (by omega : 1 ≤ k) hA
  have hSym (x y : HyperbolicSpace d) : B x y = B y x := by
    simp only [B,polarBilin_apply_apply,polar_comm]
  have hPres (g : N) (x y : HyperbolicSpace d) : B (ρ g x) (ρ g y) = B x y := by
    simp only [B,polarBilin_apply_apply,polar,← map_add,hO]
  have hgB (x y : HyperbolicSpace d) : B (g x) (g y) = B x y := by
    simpa only [g,a,map_pow] using hPres ((E.symm z)^q) x y
  have hcB (x y : HyperbolicSpace d) : B (c x) (c y) = B x y := by
    simpa only [c,a,map_pow] using hPres ((E.symm z)^r) x y
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*(d-1)+2 := by
    have hdim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
      rw [Module.finrank_prod]
      simp [BinarySpace,two_mul]
    rw [hdim]
    omega
  exact no_commuting_nearSinger_isometry_pair (by omega) hr hq hV hg hc hgc B hB hSym hgB hcB

/-- All even linear models are excluded in the actual split dyadic
label group, using a faithful physical wire action in degree two. -/
theorem split_dyadic_no_even_linear_of_wire_action
    {d wires : ℕ} (hd : 16 ≤ d) (hWires : 6 ≤ wires)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace true A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (W : Equiv.Perm (Fin wires) →* Q) (hW : Function.Injective W)
    (N : Subgroup Q) [N.Normal]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {m f : ℕ} : ¬ LieModel N .PSL m 2 f := by
  intro h
  by_cases hm : 3 ≤ m
  · obtain ⟨⟨r,hr,hrA⟩,⟨q,hq,hqA⟩⟩ :=
      split_rank_three_primitive_pair_aut_of_small_ker hd A hA Q hO hT N hC
    have hSp : Nat.card N ∣ Nat.card (CFSG.Open.StatedSp d (ZMod 2)) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      exact card_normal_subgroup_dvd_ambient_sp (by omega : 1 ≤ k) hA hO N
    obtain ⟨rfl,hm⟩ := even_linear_parameters_of_split_period_pair hd hm h
      hSp hr hrA hq hqA
    let ρ := Q.subtype.comp N.subtype
    exact no_field_four_PSL_of_split_nearSinger hd (by omega) h A hA ρ
      (Q.subtype_injective.comp N.subtype_injective)
      (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.val.property) x)
  have hm2 : 2 ≤ m := h.admissible.2.2.1
  have he : m = 2 := by omega
  subst m
  let : Group.IsSolvable (Outer N) :=
    CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable
      (h.statedClassicalModel_of_ne_zero (by decide))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wires ≠ 0)
  obtain ⟨φ,hφ⟩ := rank_three_wire_alt_of_small_ker (by omega) W hW N hC
  exact no_even_psl_two_of_alternating_wire (by omega) h φ hφ

/-- All even linear models are excluded in the actual split dyadic
Pauli quotient, using the wire alternating subgroup in degree two. -/
theorem canonical_split_dyadic_no_even_linear
    (G : GateLibrary) {k : ℕ} (hd : 16 ≤ k+1) {e : Bit}
    [Fintype (widthGroup G (k+2))]
    (hP : ∀ g : widthGroup G (k+2), PreservesPhysicalParity (g.val.val : QubitMatrix (k+2)))
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) (parityLabels (k+2) e))
    (hn : ∀ g, project (parityWidthRepresentation G (k+2) e hP g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn ≤
      TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace (k+1), x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn, g.val x = y)
    (N : Subgroup (canonicalLabelQuotient s (parityWidthRepresentation G (k+2) e hP) hn)) [N.Normal]
    (hC : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3)
    {m f : ℕ} : ¬ LieModel N .PSL m 2 f :=
  split_dyadic_no_even_linear_of_wire_action hd (by omega) A hA _ hO hT
    (canonicalRankThreeWireAction G hP s hn)
    (canonicalRankThreeWireAction_injective G (by omega) hP s hn) N hC


end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
