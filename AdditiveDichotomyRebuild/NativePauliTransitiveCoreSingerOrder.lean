import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerCentralizer
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreLinearSinger

/-! The prime pair supplied by the residual field-four linear model cannot
occur in the actual binary symplectic image. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG.Timmesfeld CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- Primitive binary periods d and 2d cannot occur in the order of a
single isometry on a nondegenerate binary space of dimension 2d. -/
theorem binary_symplectic_excludes_primitive_pair {d r t : ℕ} (hd : 0 < d)
    (hV : finrank (ZMod 2) V = 2*d)
    (hr : IsPrimitivePrimeDivisor r (2*d)) (ht : IsPrimitivePrimeDivisor t d)
    (B : LinearMap.BilinForm (ZMod 2) V) (hB : B.Nondegenerate)
    (c : LinearMap.GeneralLinearGroup (ZMod 2) V)
    (hc : ∀ x y, B (c.val x) (c.val y) = B x y) (ho : orderOf c = r*t) : False := by
  let : Fact r.Prime := ⟨hr.prime⟩
  let g := c^t
  have hdiv : t ∣ orderOf c := by rw [ho]; exact dvd_mul_left _ _
  have hg : orderOf g = r := by
    rw [orderOf_pow_of_dvd ht.prime.ne_zero hdiv,ho,Nat.mul_div_cancel _ ht.prime.pos]
  have hgc : Commute g c := (Commute.refl c).pow_left t
  have hcG : c ∈ bilinIsometryGroup B := mem_bilinIsometryGroup.mpr hc
  have hgB := mem_bilinIsometryGroup.mp ((bilinIsometryGroup B).pow_mem hcG t)
  have hnorm := order_dvd_norm_one_of_commutes_primitive hd hr hV hg hgc B hB hgB hc
  exact ((ht.dvd_add_one_iff hd d).mp (hdiv.trans hnorm)).2 dvd_rfl

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- No subgroup of the actual binary Pauli image is the degree-d
projective special linear group over four in prime width d > 3. -/
theorem actualPauli_no_degree_d_psl_over_four
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b))
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hp : d.Prime) (hd : 3 < d)
    (N : Subgroup (linearPauliAction s L hN).range) :
    ¬ LieModel N .PSL d 2 2 := by
  intro h
  obtain ⟨r,t,hr,ht,g,hg⟩ := exists_primitive_pair_order_of_linear_four hp hd h
  let U := (linearPauliAction s L hN).range
  let ρ := U.subtype.comp N.subtype
  have hρ : Function.Injective ρ := U.subtype_injective.comp N.subtype_injective
  let c := ρ g
  have hco : orderOf c = r*t := (orderOf_injective ρ hρ g).trans hg
  have hc := mem_bilinIsometryGroup.mp (linearPauliAction_range_le s L hN g.val.property)
  exact binary_symplectic_excludes_primitive_pair (by omega) (physical_label_dimension s)
    hr ht (form s) (form_nondegenerate s) c hc hco

/-- The actual normal simple Pauli group cannot be an even-field
projective special linear group of degree at least three. -/
theorem actualPauli_prime_simple_socle_not_even_linear
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, N.Normal ∧ IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      ∀ m f : ℕ, 3 ≤ m → ¬ LieModel N .PSL m 2 f := by
  intro U
  obtain ⟨N,hn,hs,hnot,_,hAut⟩ :=
    actualPauli_prime_simple_socle_aut_order s L hN hperm hp hd hm
  refine ⟨N,hn,hs,hnot,?_⟩
  intro m f h3 h
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  have hf : 1 ≤ f := h.admissible.2.1
  obtain ⟨hF,hM⟩ := even_linear_parameters_of_prime_binary_divisors hp hd h3 hf h
    (card_actualPauli_subgroup_dvd_statedSp s L hN N) hAut
  subst m
  subst f
  exact actualPauli_no_degree_d_psl_over_four s L hN hp hd N h

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
