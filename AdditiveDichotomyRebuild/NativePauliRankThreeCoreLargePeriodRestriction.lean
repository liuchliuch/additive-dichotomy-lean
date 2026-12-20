import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerCentralizer
import AdditiveDichotomyRebuild.Reconstruction.NormalOrbitSpan
import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleExists

/-! A large binary period in a normal subgroup forces irreducibility on
the actual quadratic labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NormalInvariantTransport NativeBinaryGLCocycle NativeBinaryQuadraticLevels
open NativeParitySubdirect
open NativePauliTransitiveCore (primitive_binary_order)
open CFSG.Timmesfeld
open CFSG.Quasithin.G11 (restrictHom restrictHom_eq_one_iff)
open CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- If a normal subgroup contains an element of prime order whose
binary period exceeds half the dimension, its restriction is irreducible. -/
theorem irreducible_normal_restriction_of_large_period
    {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Nontrivial V]
    (ρ : G →* (V ≃ₗ[ZMod 2] V))
    (hI : ∀ W : Submodule (ZMod 2) V, IsInvariant ρ ⊤ W → W = ⊥ ∨ W = ⊤)
    (N : Subgroup G) [N.Normal]
    {r k : ℕ} (hk : 0 < k) (hr : IsPrimitivePrimeDivisor r k)
    (hV : finrank (ZMod 2) V < 2*k) (g : N) (hg : orderOf (ρ g.val) = r) :
    ∀ W : Submodule (ZMod 2) V, IsInvariant ρ N W → W = ⊥ ∨ W = ⊤ := by
  obtain ⟨P,hP⟩ := exists_simple_invariant ρ N
  have hnt : ∀ a b : G, b ∈ N → a*b*a⁻¹ ∈ N :=
    fun a b hb => Subgroup.Normal.conj_mem inferInstance b hb a
  have hItop : IsSimpleInvariant ρ ⊤ (⊤ : Submodule (ZMod 2) V) :=
    ⟨fun _ _ _ _ => Submodule.mem_top,top_ne_bot,fun W hW _ => hI W hW⟩
  obtain ⟨hSimple,hspan⟩ := normal_simple_orbit_spans ρ N hnt hItop P hP
  have hdim (a : G) : finrank (ZMod 2) (translate ρ a P) = finrank (ZMod 2) P :=
    ((ρ a).submoduleMap P).finrank_eq.symm
  let T := (ρ.comp N.subtype).range
  have hT (W : Submodule (ZMod 2) V) (hW : IsInvariant ρ N W) :
      CFSG.Quasithin.G11.Invariant T W := by
    rintro _ ⟨n,rfl⟩ v hv
    exact hW n.val n.property v hv
  have hkP : k ≤ finrank (ZMod 2) P := by
    by_contra! hdimP
    let F := CFSG.RankThree.OrthogonalInvolutions.fixSpace (ρ g.val)
    have hle (a : G) : translate ρ a P ≤ F := by
      let W := translate ρ a P
      let f := restrictHom T W (hT W (hSimple a).1)
      let y : T := ⟨ρ g.val,⟨g,rfl⟩⟩
      have hy : y^r = 1 := Subtype.ext (hg ▸ pow_orderOf_eq_one (ρ g.val))
      have hpow : (f y)^r = 1 := by rw [← map_pow,hy,map_one]
      have hf : f y = 1 := by
        by_contra hne
        let : Finite W := Module.finite_of_finite (ZMod 2)
        let : Fact r.Prime := ⟨hr.prime⟩
        have hineq := orderOf_two_le_finrank_of_orderOf (hr.ne_two hk) (orderOf_eq_prime hpow hne)
        rw [primitive_binary_order hk hr] at hineq
        exact (not_le_of_gt hdimP) (hineq.trans_eq (hdim a))
      intro v hv
      exact CFSG.RankThree.OrthogonalInvolutions.mem_fixSpace.mpr
        (restrictHom_eq_one_iff.mp hf v hv)
    have hwhole : orbitSpan ρ P ≤ F := iSup_le hle
    rw [hspan] at hwhole
    have he : ρ g.val = 1 := by
      ext v
      exact CFSG.RankThree.OrthogonalInvolutions.mem_fixSpace.mp (hwhole Submodule.mem_top)
    rw [he,orderOf_one] at hg
    exact hr.prime.ne_one hg.symm
  have hEq (a : G) : translate ρ a P = P := by
    let W := translate ρ a P
    have hstable : IsInvariant ρ N (P ⊓ W) :=
      fun n hn v hv => ⟨hP.1 n hn v hv.1,(hSimple a).1 n hn v hv.2⟩
    have hnon : P ⊓ W ≠ ⊥ := by
      intro hbot
      have hs := Submodule.finrank_sup_add_finrank_inf_eq P W
      rw [hbot,finrank_bot,add_zero,hdim a] at hs
      have hle := Submodule.finrank_le (P ⊔ W)
      omega
    have heP := (hP.2.2 _ hstable inf_le_left).resolve_left hnon
    have heW := ((hSimple a).2.2 _ hstable inf_le_right).resolve_left hnon
    exact heW.symm.trans heP
  have hPtop : P = ⊤ := by
    have hp : orbitSpan ρ P ≤ P := iSup_le fun a => (hEq a).le
    rw [hspan] at hp
    exact top_le_iff.mp hp
  intro W hW
  exact (hP.2.2 W hW (hPtop.symm ▸ le_top)).imp_right (·.trans hPtop)

/-- The literal two-level quadratic action supplies the ambient
irreducibility needed to restrict to a large-period normal subgroup. -/
theorem rank_three_normal_restriction_irreducible_of_large_period
    {d : ℕ} (hd : 3 ≤ d) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d))
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] {r k : ℕ}
    (hk : d < k) (hr : IsPrimitivePrimeDivisor r k) (hN : r ∣ Nat.card N) :
    IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  have hV : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial (HyperbolicSpace d) := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hnd : (QuadraticMap.polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hA
      exact (isometry_minus_facts (by omega) e he).2.2
    · obtain ⟨e,he⟩ := hA
      exact (isometry_plus_facts e he).2.2
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [QuadraticMap.polarBilin_apply_apply] using hx y)
  have hI (W : Submodule (ZMod 2) (HyperbolicSpace d)) (hW : IsInvariant Q.subtype ⊤ W) :
      W = ⊥ ∨ W = ⊤ :=
    invariant_eq_bot_or_top hPolar (by omega) (labelRepresentation Q) hT W
      (fun g v hv => hW g (Subgroup.mem_top g) v hv)
  let : Fact r.Prime := ⟨hr.prime⟩
  let : Finite N := Subtype.finite
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := N) r hN
  have hg' := (orderOf_injective (Q.subtype.comp N.subtype)
    (Q.subtype_injective.comp N.subtype_injective) g).trans hg
  have hi := irreducible_normal_restriction_of_large_period Q.subtype hI N (by omega) hr
    (by omega) g hg'
  let ρ := (labelRepresentation Q).comp N.subtype
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥,⊤,fun h => bot_ne_top
      (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) h :
        (⊥ : Submodule (ZMod 2) (HyperbolicSpace d)) = ⊤)⟩⟩
  refine ⟨fun W => ?_⟩
  have hW : IsInvariant Q.subtype N W.toSubmodule :=
    fun n hn _ hv => W.apply_mem_toSubmodule ⟨n,hn⟩ hv
  exact (hi _ hW).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
