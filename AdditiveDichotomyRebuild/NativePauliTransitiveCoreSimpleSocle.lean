import AdditiveDichotomyRebuild.NativePauliTransitiveCoreFactorAlgebras
import Mathlib.Data.Nat.Squarefree

/-! The simple factors of the unique Pauli socle have equal operator-algebra
degrees. Their product degree is the physical dimension, which is squarefree. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module CFSG
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G]
local notation "E" => Module.End k V

/-- The operator algebra of a subgroup, in its given physical action. -/
private def groupOperators (ρ : G →* Eˣ) (H : Subgroup G) : Subalgebra k E :=
  Algebra.adjoin k (Set.range fun h : H => (ρ h.val).val)

private theorem degree_conjugate (ρ : G →* Eˣ) (H : Subgroup G) (g : G) :
    TauCeti.Algebra.deg k (groupOperators ρ (CFSG.conjugate H g)) =
      TauCeti.Algebra.deg k (groupOperators ρ H) := by
  let e := (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ g⁻¹)).conjAlgEquiv k
  have he (x : G) : e (ρ x).val = (ρ (g⁻¹*x*g)).val := by
    dsimp only [e]
    rw [LinearEquiv.conjAlgEquiv_apply, map_mul, map_mul, map_inv]
    rfl
  have hmap : (groupOperators ρ H).map e.toAlgHom = groupOperators ρ (CFSG.conjugate H g) := by
    unfold groupOperators
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a,rfl⟩, rfl⟩
      refine ⟨⟨g⁻¹*a.val*g, ⟨a.val,a.property,?_⟩⟩, (he a.val).symm⟩
      simp
    · rintro ⟨⟨_, ⟨a,ha,rfl⟩⟩, rfl⟩
      refine ⟨(ρ a).val, ⟨⟨a,ha⟩,rfl⟩, ?_⟩
      simpa [MulAut.conj_apply] using he a
  let t := (groupOperators ρ H).equivMapOfInjective e.toAlgHom e.injective
  exact (TauCeti.Algebra.deg_eq_of_algEquiv (t.trans (Subalgebra.equivOfEq _ _ hmap))).symm

variable [Finite V] [Nontrivial V] [FiniteDimensional k V]

/-- An actual absolutely irreducible normal subgroup which is an internal
direct product of conjugate factors has degree a power with that exponent. -/
theorem degree_power_of_conjugate_factors (ρ : G →* Eˣ) (N : Subgroup G)
    {r : ℕ} (hr : 1 ≤ r) (H : Fin r → Subgroup G)
    (hconj : ∀ i j, ∃ g : G, H j = CFSG.conjugate (H i) g)
    (e : ((i : Fin r) → H i) ≃* N)
    (he : ∀ (i : Fin r) (x : (j : Fin r) → H j), (∀ j, j ≠ i → x j = 1) →
      (e x : G) = x i)
    (hspan : Submodule.span k (Set.range fun n : N => (ρ n.val).val) = ⊤) :
    ∃ m : ℕ, finrank k V = m^r := by
  classical
  let A := groupOperators ρ ∘ H
  let φ := ((Units.coeHom E).comp ρ).comp (N.subtype.comp e.toMonoidHom)
  let φi (i : Fin r) := φ.comp (MonoidHom.mulSingle (fun j => H j) i)
  have hsingle (i : Fin r) (x : H i) : φi i x = (ρ x.val).val := by
    change (ρ (e (Pi.mulSingle i x)).val).val = _
    have hx : ∀ j, j ≠ i → (Pi.mulSingle i x : ∀ j : Fin r, H j) j = 1 := by
      intro j hj
      simp [hj]
    rw [he i _ hx, Pi.mulSingle_eq_same]
  have hpair : Pairwise fun i j => ∀ x y, Commute (φi i x) (φi j y) := by
    intro i j hij x y
    change Commute (φ (Pi.mulSingle i x)) (φ (Pi.mulSingle j y))
    exact (Pi.mulSingle_commute hij x y).map φ
  have hcomm : Pairwise fun i j => ∀ a : A i, ∀ b : A j, Commute a.val b.val := by
    intro i j hij a b
    have hsub : A i ≤ Subalgebra.centralizer k (A j : Set E) := by
      apply Algebra.adjoin_le
      rintro _ ⟨x,rfl⟩
      have hsub' : A j ≤ Subalgebra.centralizer k ({(ρ x.val).val} : Set E) := by
        apply Algebra.adjoin_le
        rintro _ ⟨y,rfl⟩
        change (ρ y.val).val ∈ Subalgebra.centralizer k ({(ρ x.val).val} : Set E)
        apply (Subalgebra.mem_centralizer_iff k).mpr
        rintro _ rfl
        rw [← hsingle i x, ← hsingle j y]
        exact (hpair hij x y).eq
      change (ρ x.val).val ∈ Subalgebra.centralizer k (A j : Set E)
      apply (Subalgebra.mem_centralizer_iff k).mpr
      intro z hz
      exact (((Subalgebra.mem_centralizer_iff k).mp (hsub' hz)) _ rfl).symm
    exact (((Subalgebra.mem_centralizer_iff k).mp (hsub a.property)) b.val b.property).symm
  have hgen : (⨆ i, A i) = ⊤ := by
    let R := ⨆ i, A i
    have hφ : MonoidHom.noncommPiCoprod φi hpair = φ := by
      apply MonoidHom.pi_ext
      intro i x
      rw [MonoidHom.noncommPiCoprod_mulSingle]
      rfl
    have hle : (⨆ i, MonoidHom.mrange (φi i)) ≤ R.toSubmonoid := by
      apply iSup_le
      rintro i _ ⟨x,rfl⟩
      rw [hsingle]
      exact (le_iSup A i) (Algebra.subset_adjoin ⟨x,rfl⟩)
    have hrange : MonoidHom.mrange φ = ⨆ i, MonoidHom.mrange (φi i) := by
      rw [← hφ, MonoidHom.noncommPiCoprod_mrange]
    have hR (x : N) : (ρ x.val).val ∈ R := by
      let z := e.symm x
      have hz : φ z ∈ MonoidHom.mrange φ := ⟨z,rfl⟩
      have hh := hle (hrange ▸ hz)
      change (ρ (e z).val).val ∈ R at hh
      simpa [z] using hh
    apply top_unique
    intro a _
    have hh : a ∈ Submodule.span k (Set.range fun n : N => (ρ n.val).val) := by
      rw [hspan]
      exact Submodule.mem_top
    have hsub : Submodule.span k (Set.range fun n : N => (ρ n.val).val) ≤ R.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact hR x)
    exact hsub hh
  have hA (i : Fin r) : Algebra.IsCentral k (A i) ∧ IsSimpleRing (A i) := by
    let C := ⨆ j : {j : Fin r // j ≠ i}, A j.val
    have hAC : A i ⊔ C = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply iSup_le
      intro j
      by_cases h : j = i
      · rw [h]
        exact le_sup_left
      · exact (le_iSup (fun j : {j : Fin r // j ≠ i} => A j.val) ⟨j,h⟩).trans le_sup_right
    have hC : C ≤ Subalgebra.centralizer k (A i : Set E) := by
      apply iSup_le
      intro j c hc
      exact (Subalgebra.mem_centralizer_iff k).mpr fun a ha =>
        (hcomm (Ne.symm j.property) ⟨a,ha⟩ ⟨c,hc⟩).eq
    have hh (a : A i) (c : C) : Commute a.val c.val :=
      ((Subalgebra.mem_centralizer_iff k).mp (hC c.property)) a.val a.property
    exact ⟨central_of_commuting_sup (A i) C hh hAC, simple_of_commuting_sup (A i) C hh hAC⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let m := TauCeti.Algebra.deg k (A i₀)
  have hm (i : Fin r) : TauCeti.Algebra.deg k (A i) = m := by
    obtain ⟨g,hg⟩ := hconj i₀ i
    change TauCeti.Algebra.deg k (groupOperators ρ (H i)) =
      TauCeti.Algebra.deg k (groupOperators ρ (H i₀))
    rw [hg]
    exact degree_conjugate ρ (H i₀) g
  have hu : Finset.univ.sup A = (⊤ : Subalgebra k E) := by
    rw [Finset.sup_univ_eq_iSup, hgen]
  have hp := (degree_finset_sup A hA hcomm Finset.univ).2.2
  rw [hu] at hp
  let t : (⊤ : Subalgebra k E) ≃ₐ[k] E := Subalgebra.topEquiv
  rw [TauCeti.Algebra.deg_eq_of_algEquiv t, TauCeti.Algebra.deg_moduleEnd] at hp
  exact ⟨m, hp.trans (by simp [hm])⟩

/-- Squarefree degree forces each minimal normal subgroup with full
operator span to be simple. -/
theorem simple_of_minimal_normal_and_span [Finite G] (ρ : G →* Eˣ) (N : Subgroup G)
    (hN : N.Normal) (hne : N ≠ ⊥)
    (hmin : ∀ A : Subgroup G, A.Normal → A ≤ N → A = ⊥ ∨ A = N)
    (hspan : Submodule.span k (Set.range fun n : N => (ρ n.val).val) = ⊤)
    (hsq : Squarefree (finrank k V)) (hV : 1 < finrank k V) : IsSimpleGroup N := by
  obtain ⟨r, H, hr, _, hs, hconj, _, e, he⟩ :=
    CFSG.LocalCores.minimal_normal_simple_factors hN hne hmin
  obtain ⟨m, hm⟩ := degree_power_of_conjugate_factors ρ N hr H hconj e he hspan
  have hm1 : m ≠ 1 := by
    intro h
    have hdim : finrank k V = 1 := by simpa [h] using hm
    omega
  have hr1 := ((Nat.squarefree_pow_iff hm1 (by omega : r ≠ 0)).mp (hm ▸ hsq)).2
  subst r
  let E₁ : ((i : Fin 1) → H i) ≃* H 0 :=
    { toEquiv := Equiv.piUnique (fun i => H i)
      map_mul' _ _ := rfl }
  let : IsSimpleGroup (H 0) := hs 0
  exact (e.symm.trans E₁).isSimpleGroup

open GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace NativeParityPrimeCore

variable {P : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The actual fourth-moment-two Pauli quotient is almost simple at prime width:
its unique minimal normal subgroup is nonabelian simple and conjugation is faithful. -/
theorem actualPauli_prime_simple_socle
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ τ : Equiv.Perm (Fin (d+1)), parityWirePermutation b τ ∈ L)
    (hp : d.Prime) (hd : 3 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2) :
    let U := (linearPauliAction s L hN).range
    ∃ N : Subgroup U, ∃ hn : N.Normal, IsSimpleGroup N ∧ ¬ IsMulCommutative N ∧
      Function.Injective (@MulAut.conjNormal U _ N hn) := by
  intro U
  obtain ⟨N, hn, hne, hperf, hmin, _, hspan, hfaithful⟩ :=
    actualPauli_prime_socle s L hN hperm hp hd hm
  have hdim := physical_label_dimension s
  let : Nontrivial (Additive P) := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite U := Finite.of_surjective (linearPauliAction s L hN).rangeRestrict
    (linearPauliAction s L hN).rangeRestrict_surjective
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega : 2 ≠ d)
  have hs : Squarefree (finrank (ZMod 2) (Additive P)) :=
    hdim.symm ▸ (Nat.squarefree_mul hcop).mpr ⟨Nat.squarefree_two,hp.squarefree⟩
  have hsimple : IsSimpleGroup N :=
    simple_of_minimal_normal_and_span (V := Additive P) U.subtype N hn hne hmin hspan hs (by omega)
  let : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hne
  let : Group.IsPerfect N := hperf
  exact ⟨N,hn,hsimple,Group.IsPerfect.not_isMulCommutative N,hfaithful⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
