import AdditiveDichotomyRebuild.NativeParityActualRankThree
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddBlockGeometry
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreNormalRestriction
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreOddConstituent
import AdditiveDichotomyRebuild.NativePauliRankThreeCorePerfectConstituent
import AdditiveDichotomyRebuild.NativeCentralFittingResidualSocle
import AdditiveDichotomyRebuild.Reconstruction.NormalSimpleExists

/-! At prime half-dimension the actual rank-three Pauli label action
restricts irreducibly to each nontrivial perfect normal subgroup. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation QuadraticMap
open NativeBinaryGLCocycle NativeParitySubdirect NativeBinaryQuadraticLevels
open NativeCentralFittingResidualSocle NormalInvariantTransport
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem eq_half_of_proper_large_prime_divisor {d m : ℕ}
    (hp : d.Prime) (hm : 2 < m) (hm' : m < 2*d) (hdiv : m ∣ 2*d) : m = d := by
  obtain ⟨a,ha⟩ := hdiv
  have hda : d ∣ m*a := ha ▸ dvd_mul_left d 2
  rcases hp.dvd_mul.mp hda with h | h
  · obtain ⟨b,hb⟩ := h
    have hb1 : b = 1 := by
      by_contra he
      have hb0 : b ≠ 0 := by
        intro hz
        rw [hb,hz,mul_zero] at hm
        omega
      have hb2 := Nat.mul_le_mul_left d (by omega : 2 ≤ b)
      rw [← hb,Nat.mul_two] at hb2
      omega
    simpa [hb1] using hb
  · obtain ⟨b,hb⟩ := h
    have hd : d*2 = d*(m*b) := by
      rw [mul_comm d 2,ha,hb]
      ac_rfl
    have htwo := Nat.eq_of_mul_eq_mul_left hp.pos hd
    have hbpos : 0 < b := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at htwo
    have hle : m ≤ m*b := Nat.le_mul_of_pos_right _ hbpos
    omega

private theorem isCompl_of_distinct_simple_half
    {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (ρ : G →* (V ≃ₗ[ZMod 2] V))
    {N : Subgroup G} {P W : Submodule (ZMod 2) V}
    (hP : IsSimpleInvariant ρ N P) (hW : IsSimpleInvariant ρ N W) (hne : P ≠ W)
    {d : ℕ} (hV : finrank (ZMod 2) V = 2*d)
    (hPdim : finrank (ZMod 2) P = d) (hWdim : finrank (ZMod 2) W = d) : IsCompl P W := by
  have hstab : IsInvariant ρ N (P ⊓ W) :=
    fun a ha v hv => ⟨hP.1 a ha v hv.1,hW.1 a ha v hv.2⟩
  have hbot : P ⊓ W = ⊥ := by
    by_contra hn
    have h₁ := (hP.2.2 _ hstab inf_le_left).resolve_left hn
    have h₂ := (hW.2.2 _ hstab inf_le_right).resolve_left hn
    exact hne (h₁.symm.trans h₂)
  have htop : P ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hs := Submodule.finrank_sup_add_finrank_inf_eq P W
    rw [hbot,finrank_bot,add_zero,hPdim,hWdim] at hs
    rw [hV]
    omega
  exact ⟨disjoint_iff.mpr hbot,codisjoint_iff.mpr htop⟩

/-- The faithful original binary label action restricts irreducibly to
each actual nontrivial perfect normal subgroup at prime half-rank. -/
theorem rank_three_prime_perfect_normal_restriction_irreducible
    {d : ℕ} (hd : 3 < d) (hp : d.Prime) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : IsStdSpace ε A d)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y →
      ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal] [Group.IsPerfect N] (hN : N ≠ ⊥) :
    IsIrreducible ((labelRepresentation Q).comp N.subtype) := by
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = _
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hnd : (polarBilin A).Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hA
      exact (isometry_minus_facts (by omega) e he).2.2
    · obtain ⟨e,he⟩ := hA
      exact (isometry_plus_facts e he).2.2
  have hPolar : PolarNondeg A := PolarNondeg.of_forall fun x hx =>
    hnd.1 x (fun y => by simpa only [polarBilin_apply_apply] using hx y)
  have hI : IsSimpleInvariant Q.subtype ⊤ (⊤ : Submodule (ZMod 2) V) :=
    ⟨fun _ _ _ _ => Submodule.mem_top,top_ne_bot,fun W hW _ =>
      invariant_eq_bot_or_top hPolar (by change 2 < finrank (ZMod 2) V; omega)
        (labelRepresentation Q) hT W
        (fun g v hv => hW g (Subgroup.mem_top g) v hv)⟩
  have hNorm (a b : Q) (hb : b ∈ N) : a*b*a⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem inferInstance b hb a
  obtain ⟨P,hP⟩ := exists_simple_invariant Q.subtype N
  have hPtop : P = ⊤ := by
    by_contra hnP
    have hproper (U : Submodule (ZMod 2) V) (hU : IsSimpleInvariant Q.subtype N U) :
        U ≠ ⊤ := fun he => hnP (((hU.2.2 P hP.1 (he.symm ▸ le_top)).resolve_left
          hP.2.1).trans he)
    have hdim (U : Submodule (ZMod 2) V) (hU : IsSimpleInvariant Q.subtype N U) :
        finrank (ZMod 2) U = d := by
      apply eq_half_of_proper_large_prime_divisor hp
      · exact two_lt_finrank_simple_invariant_of_perfect Q.subtype Q.subtype_injective hI N hN hU
      · rw [← hV]
        exact lt_of_le_of_ne (Submodule.finrank_le _) (fun he =>
          hproper U hU (Submodule.eq_top_of_finrank_eq he))
      · rw [← hV]
        exact normal_simple_invariant_finrank_dvd Q.subtype hI N hU
    have hdOdd := hp.odd_of_ne_two (by omega)
    have hsing (U : Submodule (ZMod 2) V) (hU : IsSimpleInvariant Q.subtype N U) :
        ∀ x ∈ U, A x = 0 := by
      apply odd_simple_invariant_totally_singular Q.subtype hU A
        (fun n _ x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO n.property) x)
      · rw [hdim U hU]; exact hdOdd
      · rw [hdim U hU]; omega
    obtain ⟨hSimple,hspan⟩ := normal_simple_orbit_spans Q.subtype N hNorm hI P hP
    obtain ⟨a,ha⟩ : ∃ a : Q, translate Q.subtype a P ≠ P := by
      by_contra! h
      have hh : orbitSpan Q.subtype P ≤ P := iSup_le fun g => (h g).le
      rw [hspan] at hh
      exact hnP (top_le_iff.mp hh)
    let W := translate Q.subtype a P
    have hW : IsSimpleInvariant Q.subtype N W := hSimple a
    have hPdim := hdim P hP
    have hWdim := hdim W hW
    have hPW := isCompl_of_distinct_simple_half Q.subtype hP hW ha.symm hV hPdim hWdim
    have hAll (U : Submodule (ZMod 2) V) (hU : IsSimpleInvariant Q.subtype N U) :
        U = P ∨ U = W := by
      by_contra! hh
      have hUD := hdim U hU
      have hp' := isCompl_of_distinct_simple_half Q.subtype hU hP hh.1 hV hUD hPdim
      have hw' := isCompl_of_distinct_simple_half Q.subtype hU hW hh.2 hV hUD hWdim
      have he := even_finrank_of_three_pairwise_complementary_singular A hnd hPW
        hp' hw' (hsing P hP) (hsing W hW) (hsing U hU)
      rw [hUD] at he
      exact (Nat.not_even_iff_odd.mpr hdOdd) he
    obtain ⟨x,hx,hxA,hxP,hxW⟩ :=
      exists_singular_outside_two_singular_blocks (P := P) (W := W) A hPW
        (hsing P hP) (hsing W hW) (by rw [hPdim]; omega) (by rw [hWdim]; omega)
    obtain ⟨p,hpP,hp0⟩ := P.exists_mem_ne_zero_of_ne_bot hP.2.1
    obtain ⟨g,hg⟩ := hT p x hp0 hx ((hsing P hP p hpP).trans hxA.symm)
    have hxp : x ∈ translate Q.subtype g P := ⟨p,hpP,hg⟩
    rcases hAll _ (hSimple g) with he | he
    · apply hxP
      rwa [← he]
    · apply hxW
      change x ∈ W
      rwa [← he]
  let ρ := (labelRepresentation Q).comp N.subtype
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥,⊤,fun h => bot_ne_top
      (congrArg (fun S : Subrepresentation ρ => S.toSubmodule) h :
        (⊥ : Submodule (ZMod 2) V) = ⊤)⟩⟩
  refine ⟨fun U => ?_⟩
  have hU : IsInvariant Q.subtype N U.toSubmodule :=
    fun n hn _ hv => U.apply_mem_toSubmodule ⟨n,hn⟩ hv
  rcases hP.2.2 U.toSubmodule hU (hPtop.symm ▸ le_top) with he | he
  · exact Or.inl (Subrepresentation.toSubmodule_injective he)
  · exact Or.inr (Subrepresentation.toSubmodule_injective (he.trans hPtop))

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
