import AdditiveDichotomyRebuild.NativePauliTransitiveCoreProductDegree
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreNormalCommutant
import Mathlib.Data.Nat.Squarefree

/-! A prime-width irreducible binary minimal normal subgroup is simple
when the ambient group contains a rank-two involution. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module CFSG CFSG.QuasithinUnique.Setup.Offender
open NativePauliTransitiveCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

local notation "GL₂" => (V ≃ₗ[ZMod 2] V)
local notation "End₂" => Module.End (ZMod 2) V

section OperatorSpan

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Module F V]
  [IsScalarTower (ZMod 2) F V]

omit [FiniteDimensional (ZMod 2) V] in
private theorem span_eq_top_of_binary_density {H : Type*} (ρ : H → Module.End F V)
    (h : ∀ a : Module.End F V, a.restrictScalars (ZMod 2) ∈
      Submodule.span (ZMod 2) (Set.range fun x => (ρ x).restrictScalars (ZMod 2))) :
    Submodule.span F (Set.range ρ) = ⊤ := by
  let U := Submodule.span F (Set.range ρ)
  let f := LinearMap.restrictScalarsₗ (ZMod 2) F V V (ZMod 2)
  have hf : Function.Injective f := LinearMap.restrictScalars_injective (ZMod 2)
  have hle : Submodule.span (ZMod 2) (Set.range fun x => f (ρ x)) ≤
      (U.restrictScalars (ZMod 2)).map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨ρ x,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
  refine Submodule.eq_top_iff'.mpr fun a => ?_
  obtain ⟨b,hb,he⟩ := hle (h a)
  exact hf he ▸ hb

omit [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] [Algebra (ZMod 2) F]
  [IsScalarTower (ZMod 2) F V] in
private theorem factor_algebra_span {r : ℕ} {T : Fin r → Type*} [∀ i, Group (T i)]
    (φ : ((i : Fin r) → T i) →* Module.End F V) (i : Fin r) :
    (factorOperatorAlgebra φ i).toSubmodule =
      Submodule.span F (Set.range (φ.comp (MonoidHom.mulSingle T i))) := by
  let ψ := φ.comp (MonoidHom.mulSingle T i)
  rw [factorOperatorAlgebra, Algebra.adjoin_eq_span]
  change Submodule.span F (Submonoid.closure (Set.range ψ) : Set (Module.End F V)) = _
  congr 1
  change (Submonoid.closure (Set.range ψ) : Set (Module.End F V)) = ↑(MonoidHom.mrange ψ)
  congr 1
  apply le_antisymm
  · exact Submonoid.closure_le.mpr fun _ hx => hx
  · rintro _ ⟨x,rfl⟩
    exact Submonoid.subset_closure ⟨x,rfl⟩

private theorem equal_factor_degree_of_conjugation [Finite F] [Finite V]
    {Q : Subgroup GL₂} {N : Subgroup Q} {r : ℕ} (H : Fin r → Subgroup Q)
    (hconj : ∀ i j, ∃ g : Q, H j = CFSG.conjugate (H i) g)
    (e : ((i : Fin r) → H i) ≃* N)
    (he : ∀ (i : Fin r) (x : (j : Fin r) → H j), (∀ j, j ≠ i → x j = 1) →
      (e x : Q) = x i)
    (ρ : N →* Module.End F V) (hρ : ∀ (n : N) v, ρ n v = n.val.val v)
    (hsemi : ∀ g : Q, ∃ σ : F ≃+* F, ∀ (c : F) v, g.val (c • v) = σ c • g.val v) :
    ∀ i j, TauCeti.Algebra.deg F (factorOperatorAlgebra (ρ.comp e.toMonoidHom) i) =
      TauCeti.Algebra.deg F (factorOperatorAlgebra (ρ.comp e.toMonoidHom) j) := by
  classical
  let φ := ρ.comp e.toMonoidHom
  let ψ (i : Fin r) := φ.comp (MonoidHom.mulSingle (fun j => H j) i)
  have happ (i : Fin r) (x : H i) (v : V) : ψ i x v = x.val.val v := by
    change ρ (e (Pi.mulSingle i x)) v = _
    rw [hρ,he i _ (fun j hj => by simp [hj]),Pi.mulSingle_eq_same]
  intro i j
  obtain ⟨g,hg⟩ := hconj i j
  obtain ⟨σ,hσ⟩ := hsemi g⁻¹
  let : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ
  let u : V ≃ₛₗ[σ.toRingHom] V :=
    { toEquiv := (g⁻¹).val.toEquiv
      map_add' := (g⁻¹).val.map_add
      map_smul' := hσ }
  have hgen : u.conj.toLinearMap '' Set.range (ψ i) = Set.range (ψ j) := by
    ext a
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      have hx : g⁻¹*x.val*g ∈ H j := by
        rw [hg]
        exact ⟨x.val,x.property,by simp⟩
      refine ⟨⟨g⁻¹*x.val*g,hx⟩,?_⟩
      ext v
      change ψ j _ v = u.conj (ψ i x) v
      rw [LinearEquiv.conj_apply_apply,happ,happ]
      rfl
    · rintro ⟨⟨y,hy⟩,rfl⟩
      rw [hg] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      refine ⟨ψ i ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,?_⟩
      ext v
      change u.conj (ψ i ⟨x,hx⟩) v = ψ j _ v
      rw [LinearEquiv.conj_apply_apply,happ,happ]
      rfl
  let A (i : Fin r) := factorOperatorAlgebra φ i
  have hmap : (A i).toSubmodule.map u.conj.toLinearMap = (A j).toSubmodule := by
    rw [factor_algebra_span,factor_algebra_span,Submodule.map_span]
    change Submodule.span F (u.conj.toLinearMap '' Set.range (ψ i)) = _
    rw [hgen]
  let t := u.conj.ofSubmodules (A i).toSubmodule (A j).toSubmodule hmap
  have hc := Nat.card_congr t.toEquiv
  rw [Module.natCard_eq_pow_finrank (K := F) (V := (A i).toSubmodule),
    Module.natCard_eq_pow_finrank (K := F) (V := (A j).toSubmodule)] at hc
  apply TauCeti.Algebra.deg_eq_of_finrank_eq
  exact Nat.pow_right_injective (Finite.one_lt_card (α := F)) hc

end OperatorSpan

/-- The endomorphism field may be quadratic, but its linear dimension
is still squarefree. Ambient semilinear conjugation preserves factor
dimensions, so the actual minimal normal subgroup has a single factor. -/
theorem simple_of_minimal_normal_binary_irreducible_rank_two
    {d : ℕ} (hp : d.Prime) (hd : 2 < d)
    (hV : finrank (ZMod 2) V = 2*d) (Q : Subgroup GL₂)
    (N : Subgroup Q) (hN : N.Normal) (hne : N ≠ ⊥)
    (hmin : ∀ A : Subgroup Q, A.Normal → A ≤ N → A = ⊥ ∨ A = N)
    (hirr : IsIrrAct (N.map Q.subtype)) (g : Q) (hg : g^2 = 1)
    (hrank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2) :
    IsSimpleGroup N := by
  classical
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Finite Q := Finite.of_injective (fun a : Q => (a.val : V → V))
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let X := N.map Q.subtype
  obtain ⟨F, _, _, _, _, _, _, hfin, hspan, hsem⟩ :=
    finite_irreducible_endomorphism_field_core X hirr
  let : FiniteDimensional F V := hfin
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  have hsemi (a : Q) : ∃ σ : F ≃+* F, ∀ (c : F) v, a.val (c • v) = σ c • a.val v := by
    have ha : a.val ∈ Subgroup.normalizer (X : Set GL₂) :=
      Subgroup.le_normalizer_map Q.subtype ⟨a,(Subgroup.normalizer_eq_top_iff.mpr hN) ▸ Subgroup.mem_top a,rfl⟩
    obtain ⟨σ,hσ⟩ := hsem a.val ha
    exact ⟨σ.toRingEquiv,hσ⟩
  obtain ⟨σ,hσ⟩ := hsemi g
  have hi : Function.Involutive g.val := by
    intro v
    have hh := congrArg (fun a : Q => a.val v) hg
    rw [pow_two] at hh
    exact hh
  have hF := (extension_degree_dvd_two_of_rank_two g.val hi σ hσ hd hV hrank).2
  have htower := Module.finrank_mul_finrank (ZMod 2) F V
  rw [hV] at htower
  have hFin : finrank F V = 2*d ∨ finrank F V = d := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hF with h | h
    · left
      rwa [h,one_mul] at htower
    · right
      rw [h] at htower
      omega
  have hsq : Squarefree (finrank F V) := by
    rcases hFin with h | h
    · rw [h]
      have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega : 2 ≠ d)
      exact (Nat.squarefree_mul hcop).mpr ⟨Nat.squarefree_two,hp.squarefree⟩
    · rw [h]
      exact hp.squarefree
  have hV' : 1 < finrank F V := by rcases hFin with h | h <;> omega
  have hlin (n : N) : ∀ (c : F) v, n.val.val (c • v) = c • n.val.val v := by
    let a : X := ⟨n.val.val,⟨n.val,n.property,rfl⟩⟩
    exact (hspan (toEnd X a)).mp (Submodule.subset_span ⟨a,rfl⟩)
  let ρ : N →* Module.End F V :=
    { toFun := fun n =>
        { toFun := n.val.val
          map_add' := n.val.val.map_add
          map_smul' := hlin n }
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' _ _ := LinearMap.ext fun _ => rfl }
  have hX : Set.range (toEnd X) =
      Set.range (fun n : N => (ρ n).restrictScalars (ZMod 2)) := by
    ext a
    constructor
    · rintro ⟨⟨_,⟨n,hn,rfl⟩⟩,rfl⟩
      exact ⟨⟨n,hn⟩,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨⟨n.val.val,⟨n.val,n.property,rfl⟩⟩,rfl⟩
  have hρ : Submodule.span F (Set.range ρ) = ⊤ := by
    apply span_eq_top_of_binary_density ρ
    intro a
    rw [← hX]
    exact (hspan _).mpr a.map_smul
  obtain ⟨r,H,hr,_,hs,hconj,_,e,he⟩ :=
    CFSG.LocalCores.minimal_normal_simple_factors hN hne hmin
  have hφ : Set.range (ρ.comp e.toMonoidHom) = Set.range ρ := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨n,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective n
      exact ⟨x,rfl⟩
  obtain ⟨m,hm⟩ := degree_power_of_factor_operators hr (ρ.comp e.toMonoidHom)
    (equal_factor_degree_of_conjugation H hconj e he ρ (fun _ _ => rfl) hsemi)
    (hφ.symm ▸ hρ)
  have hm1 : m ≠ 1 := by
    intro h
    have hh : finrank F V = 1 := by simpa [h] using hm
    omega
  have hr1 := ((Nat.squarefree_pow_iff hm1 (by omega : r ≠ 0)).mp (hm ▸ hsq)).2
  subst r
  let E₁ : ((i : Fin 1) → H i) ≃* H 0 :=
    { toEquiv := Equiv.piUnique (fun i => H i)
      map_mul' _ _ := rfl }
  let : IsSimpleGroup (H 0) := hs 0
  exact (e.symm.trans E₁).isSimpleGroup

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
