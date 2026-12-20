import AdditiveDichotomyRebuild.NativePauliRankThreeCoreEvenOrthogonal
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSporadicOrder
import CFSG.ClassicalGroups.Orthogonal.Simple
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointIsometryBasic
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailMaxBorel
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelCoordinates
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailStabilizerIndices
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailSylow
import CFSG.LocalAnalysis.SectionRank.EvenCover.Orthogonal
import CFSG.Timmesfeld.Orders.Bang

/-! The rank-three action in split dyadic rank excludes a nonsplit binary
orthogonal socle of one lower rank. Its odd singular orbit would give a
point stabilizer whose index is divisible by a standard parabolic index.
The standard parabolic indices all have a primitive prime missing from
that singular orbit size. -/

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open Module QuadraticMap
open scoped BigOperators Pointwise

private theorem binary_minus_tail_index_not_dvd_split_orbit
    {r j index : ℕ} (hr : 6 < r) (hj : 1 ≤ j) (hjr : j ≤ r)
    (hIndex : (index : ℚ) =
      (∏ t ∈ Finset.range j, ((2 : ℚ)^(r-t)-1)*(2^(r+1-t)+1)) /
        ∏ i ∈ Finset.Icc 1 j, ((2 : ℚ)^i-1)) :
    ¬ index ∣ (2^(r+1)+1)*(2^(r+2)-1) := by
  let numerator : ℕ := ∏ t ∈ Finset.range j, ((2 : ℕ)^(r-t)-1)*(2^(r+1-t)+1)
  let denominator : ℕ := ∏ i ∈ Finset.Icc 1 j, ((2 : ℕ)^i-1)
  have hDenPos : 0 < denominator := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1))
  have hNumCast : (numerator : ℚ) =
      ∏ t ∈ Finset.range j, ((2 : ℚ)^(r-t)-1)*(2^(r+1-t)+1) := by
    unfold numerator
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    rfl
  have hDenCast : (denominator : ℚ) = ∏ i ∈ Finset.Icc 1 j, ((2 : ℚ)^i-1) := by
    unfold denominator
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    rfl
  rw [← hNumCast, ← hDenCast] at hIndex
  have hIndexNat : index * denominator = numerator := by
    have hDen : (denominator : ℚ) ≠ 0 := by exact_mod_cast hDenPos.ne'
    exact_mod_cast (eq_div_iff hDen).mp hIndex
  have hr2 : ¬ r ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hPlus : ¬ r ∣ 2*(r+1) := by
    intro h
    have hh := Nat.dvd_sub h (dvd_mul_left r 2)
    rw [show 2*(r+1)-2*r = 2 by omega] at hh
    exact hr2 hh
  have hMinus : ¬ r ∣ r+2 := by
    intro h
    have hh := Nat.dvd_sub h (dvd_refl r)
    rw [show r+2-r = 2 by omega] at hh
    exact hr2 hh
  have no_prime_on_orbit {p k : ℕ} (hPrimitive : IsPrimitivePrimeDivisor p k)
      (hk : 0 < k) (hrk : r ∣ k) : ¬ p ∣ (2^(r+1)+1)*(2^(r+2)-1) := by
    intro h
    rcases hPrimitive.prime.dvd_mul.mp h with h | h
    · exact hPlus (hrk.trans ((hPrimitive.dvd_add_one_iff hk _).mp h).1)
    · exact hMinus (hrk.trans ((hPrimitive.dvd_sub_one_iff hk _).mp h))
  intro hIndexDiv
  by_cases hj1 : j = 1
  · subst j
    obtain ⟨p, hp⟩ := exists_isPrimitivePrimeDivisor (k := r) (by omega) (by omega)
    have hDen : denominator = 1 := by simp [denominator]
    have hNum : p ∣ numerator := by
      have h := Finset.dvd_prod_of_mem
        (fun t => ((2 : ℕ)^(r-t)-1)*(2^(r+1-t)+1))
        (show 0 ∈ Finset.range 1 by simp)
      exact (dvd_mul_of_dvd_left (by simpa using hp.dvd) _).trans h
    rw [← hIndexNat, hDen, mul_one] at hNum
    exact no_prime_on_orbit hp (by omega) (dvd_refl r) (hNum.trans hIndexDiv)
  · -- The second numerator factor contributes period 2r, before cancellation.
    obtain ⟨p, hp⟩ := exists_isPrimitivePrimeDivisor (k := 2*r) (by omega) (by omega)
    have hFactor : p ∣ 2^r+1 := (hp.dvd_add_one_iff (by omega) _).mpr
      ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have hNum : p ∣ numerator := by
      have h := Finset.dvd_prod_of_mem
        (fun t => ((2 : ℕ)^(r-t)-1)*(2^(r+1-t)+1))
        (show 1 ∈ Finset.range j by simp only [Finset.mem_range]; omega)
      exact (dvd_mul_of_dvd_right (by simpa using hFactor) _).trans h
    have hDen : ¬ p ∣ denominator := by
      intro h
      obtain ⟨i, hi, hid⟩ := (hp.prime.prime.dvd_finsetProd_iff _).mp h
      have hi' := Finset.mem_Icc.mp hi
      have hik := (hp.dvd_sub_one_iff (by omega) i).mp hid
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ 2*r ∣ i) hik
    rw [← hIndexNat] at hNum
    exact no_prime_on_orbit hp (by omega) (dvd_mul_left _ _)
      (((hp.prime.dvd_mul.mp hNum).resolve_right hDen).trans hIndexDiv)

theorem binary_minus_tail_stabilizer_index_not_dvd_split_orbit
    {K A : Type*} [Field K] [Finite K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (hK : Nat.card K = 2)
    {r j : ℕ} (hr : 6 < r) (hj : 1 ≤ j) (hjr : j ≤ r)
    {qA : QuadraticForm K A} (hani : qA.Anisotropic)
    (hreg : (polarBilin qA).Nondegenerate) (hA : ∃ a : A, a ≠ 0)
    (hdim : finrank K A = 2) :
    ¬ (MulAction.stabilizer (orthElementaryGroup (quadTail r qA))
        (tailFlag K A r j)).index ∣ (2^(r+1)+1)*(2^(r+2)-1) := by
  have hW : tailFlag K A r j ∈ singularSubspaces (quadTail r qA) j :=
    ⟨finrank_tailFlag hjr, fun _ hx => quadTail_eq_zero_of_mem_tailFlag hx⟩
  have hIndex := (orthogonal_geometry_tail_geometric_stabilizer_indices
    (by omega) hani hreg hA).1 j hj hjr _ hW
  rw [index_stabP, hdim, hK] at hIndex
  have hExp (t : ℕ) : r + 2 - t - 1 = r + 1 - t := by omega
  exact binary_minus_tail_index_not_dvd_split_orbit hr hj hjr (by simpa only [hExp, Nat.cast_ofNat] using hIndex)

end AdditiveDichotomyRebuild.NativePauliRankThreeCore

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open QuadraticMap
open scoped Pointwise

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
  {r : ℕ} {qA : QuadraticForm K A}

local notation "TailGL" => (((Fin r ⊕ Fin r → K) × A) ≃ₗ[K] ((Fin r ⊕ Fin r → K) × A))

private theorem tail_group_le_of_unipotent_and_simple_weyl
    (hani : qA.Anisotropic) {a₀ : A} (ha₀ : a₀ ≠ 0) {M : Subgroup TailGL}
    (hUM : tailUnipotent r qA ≤ M) (hWM : ∀ i, tailWeylElt r qA a₀ i ∈ M) :
    orthElementaryGroup (quadTail r qA) ≤ M := by
  have hLift : ∀ w ∈ Subgroup.closure (Set.range (simpleReflB r)),
      ∃ n : tailTorusWeyl r qA a₀, n.1 ∈ M ∧
        ((tailTorusWeylNu r qA hani ha₀ n : weylGroupB r) : (Fin r → ℤ) ≃ₗ[ℤ] _) = w := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact ⟨_, hWM i, congrArg Subtype.val (tailTorusWeylNu_tailWeylElt hani ha₀ i)⟩
    | one => exact ⟨1, one_mem M, by rw [map_one]; rfl⟩
    | mul x y _ _ ihx ihy =>
        obtain ⟨n, hnM, hn⟩ := ihx
        obtain ⟨m, hmM, hm⟩ := ihy
        exact ⟨n*m, mul_mem hnM hmM, by rw [map_mul, Subgroup.coe_mul, hn, hm]⟩
    | inv x _ ihx =>
        obtain ⟨n, hnM, hn⟩ := ihx
        exact ⟨n⁻¹, inv_mem hnM, by rw [map_inv, Subgroup.coe_inv, hn]⟩
  obtain ⟨n, hnM, hn⟩ := hLift (signedPermAut r 1 (fun _ => -1))
    (by rw [closure_simpleReflB]; exact signedPermAut_mem_weylGroupB _ _)
  rw [(orthogonal_geometry_tail_root_generation hani ⟨a₀, ha₀⟩).1, tailRootSupr]
  refine iSup₂_le fun α hα => ?_
  rcases (mem_posRootsB_or_neg_mem_posRootsB hα).1 with hpos | hneg
  · exact (tailRootGroup_le_tailUnipotent hpos).trans hUM
  · have hmap := map_conj_tailRootGroup hani ha₀ n (posRootsB_subset_rootsB hneg)
    rw [hn] at hmap
    change _ = tailRootGroup r qA (signedPermAut r 1 (fun _ => -1) (-α)) at hmap
    rw [signedPermAut_neg_one_neg] at hmap
    rw [← hmap]
    rintro _ ⟨x, hx, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact mul_mem (mul_mem hnM (hUM (tailRootGroup_le_tailUnipotent hneg hx))) (inv_mem hnM)

/-- A proper subgroup containing the standard unipotent subgroup stabilizes
a nonzero member of the standard singular flag. The descent uses the same
simple Weyl representatives as `eq_closure_of_tailBorel_le`. -/
theorem stabilizes_tailFlag_of_tailUnipotent_le [FiniteDimensional K A]
    (hani : qA.Anisotropic) {a₀ : A} (ha₀ : a₀ ≠ 0) {M : Subgroup TailGL}
    (hMG : M ≤ orthElementaryGroup (quadTail r qA)) (hUM : tailUnipotent r qA ≤ M)
    (hne : M ≠ orthElementaryGroup (quadTail r qA)) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ M ≤ MulAction.stabilizer TailGL (tailFlag K A r j) := by
  obtain ⟨i, hi⟩ : ∃ i, tailWeylElt r qA a₀ i ∉ M := by
    by_contra! h
    exact hne (le_antisymm hMG (tail_group_le_of_unipotent_and_simple_weyl hani ha₀ hUM h))
  let P := MulAction.stabilizer TailGL (tailFlag K A r (i+1))
  have hBP : tailBorel r qA ≤ P :=
    fun b hb => Submodule.mem_stabilizer_submodule_iff_map_eq.2
      ((mem_tailBorel.1 hb).2 _ (by omega) (by have := i.isLt; omega))
  have hUP : tailUnipotent r qA ≤ P := (tailUnipotent_le_tailBorel hani).trans hBP
  have hnP : ∀ ℓ : ℕ, ∀ n (hn : n ∈ tailTorusWeyl r qA a₀), n ∈ M →
      weylLengthB r ((tailTorusWeylNu r qA hani ha₀ ⟨n, hn⟩ : weylGroupB r) :
        (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) = ℓ → n ∈ P := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro n hn _ hℓ
        have h1 := eq_one_of_weylLengthB_eq_zero (tailTorusWeylNu r qA hani ha₀ ⟨n, hn⟩).2 hℓ
        have hker : (⟨n, hn⟩ : tailTorusWeyl r qA a₀) ∈ (tailTorusWeylNu r qA hani ha₀).ker :=
          MonoidHom.mem_ker.2 (Subtype.ext h1)
        rw [tailTorusWeylNu_ker hani ha₀, Subgroup.mem_subgroupOf] at hker
        exact hBP (tailTorus_le_tailBorel hker)
    | succ ℓ ih =>
        intro n hn hnM hℓ
        set w := ((tailTorusWeylNu r qA hani ha₀ ⟨n, hn⟩ : weylGroupB r) :
          (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) with hw
        have hwW : w ∈ weylGroupB r := (tailTorusWeylNu r qA hani ha₀ ⟨n, hn⟩).2
        have hne : w ≠ 1 := by
          rintro h1
          rw [h1, weylLengthB_one] at hℓ
          omega
        obtain ⟨j, hj⟩ := exists_simpleRootB_neg hwW hne
        have hα := simpleRootB_mem_posRootsB (r := r) j
        have hXα : tailRootGroup r qA (simpleRootB r j) ≤ M :=
          (tailRootGroup_le_tailUnipotent hα).trans hUM
        have hXβ : tailRootGroup r qA (-(w⁻¹ (simpleRootB r j))) ≤ M :=
          (tailRootGroup_le_tailUnipotent hj).trans hUM
        have hmap := map_conj_tailRootGroup hani ha₀ ⟨n, hn⟩ (posRootsB_subset_rootsB hj)
        have hww : w (w⁻¹ (simpleRootB r j)) = simpleRootB r j := by
          rw [LinearEquiv.coe_inv]
          exact LinearEquiv.apply_symm_apply _ _
        rw [← hw, map_neg, hww] at hmap
        have hXneg : tailRootGroup r qA (-simpleRootB r j) ≤ M := by
          rw [← hmap]
          rintro _ ⟨y, hy, rfl⟩
          rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact mul_mem (mul_mem hnM (hXβ hy)) (inv_mem hnM)
        have hnjM : tailWeylElt r qA a₀ j ∈ M := tailWeylElt_mem_of_le a₀ j hXα hXneg
        have hnjP : tailWeylElt r qA a₀ j ∈ P := by
          refine MulAction.mem_stabilizer_iff.2 ((tailWeylElt_smul_tailFlag hani ha₀ i j).2 ?_)
          rintro rfl
          exact hi hnjM
        have hn' : (tailWeylElt r qA a₀ j)⁻¹ * n ∈ tailTorusWeyl r qA a₀ :=
          mul_mem (inv_mem (tailWeylElt_mem_tailTorusWeyl a₀ j)) hn
        have hν : ((tailTorusWeylNu r qA hani ha₀ ⟨_, hn'⟩ : weylGroupB r) :
            (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) = simpleReflB r j * w := by
          have he : (⟨(tailWeylElt r qA a₀ j)⁻¹ * n, hn'⟩ : tailTorusWeyl r qA a₀) =
              (⟨tailWeylElt r qA a₀ j, tailWeylElt_mem_tailTorusWeyl a₀ j⟩ :
                tailTorusWeyl r qA a₀)⁻¹ * ⟨n, hn⟩ := rfl
          rw [he, map_mul, map_inv, tailTorusWeylNu_tailWeylElt hani ha₀ j, Subgroup.coe_mul,
            Subgroup.coe_inv]
          congr 1
          rw [inv_eq_iff_mul_eq_one, simpleReflB_mul_self]
        have hlen := weylLengthB_simpleReflB_mul hwW hj
        rw [← hν, hℓ, Nat.add_sub_cancel] at hlen
        have hn'P := ih _ hn' (mul_mem (inv_mem hnjM) hnM) hlen
        have he : n = tailWeylElt r qA a₀ j * ((tailWeylElt r qA a₀ j)⁻¹ * n) := by group
        rw [he]
        exact mul_mem hnjP hn'P
  refine ⟨i.val+1, by omega, by have := i.isLt; omega, fun g hg => ?_⟩
  -- Absorb both torus factors into the middle term of the Bruhat decomposition.
  obtain ⟨b₁, hb₁, n, hn, b₂, hb₂, rfl⟩ :=
    (orthogonal_geometry_tail_Bruhat_coverage hani ha₀ g).1 (hMG hg)
  rw [← SetLike.mem_coe, (tailBorel_eq_mul hani).2] at hb₁
  rw [← SetLike.mem_coe, (tailBorel_eq_mul hani).1] at hb₂
  obtain ⟨u₁, hu₁, t₁, ht₁, rfl⟩ := hb₁
  obtain ⟨t₂, ht₂, u₂, hu₂, rfl⟩ := hb₂
  have he : u₁*t₁*n*(t₂*u₂) = u₁*(t₁*n*t₂)*u₂ := by group
  rw [he] at hg ⊢
  have hn'M : t₁*n*t₂ ∈ M := by
    have he' : t₁*n*t₂ = u₁⁻¹*(u₁*(t₁*n*t₂)*u₂)*u₂⁻¹ := by group
    rw [he']
    exact mul_mem (mul_mem (inv_mem (hUM hu₁)) hg) (inv_mem (hUM hu₂))
  have hn' := mul_mem (mul_mem (tailTorus_le_tailTorusWeyl a₀ ht₁) hn)
    (tailTorus_le_tailTorusWeyl a₀ ht₂)
  exact mul_mem (mul_mem (hUP hu₁) (hnP _ _ hn' hn'M rfl)) (hUP hu₂)

end AdditiveDichotomyRebuild.NativePauliRankThreeCore

namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail
open CFSG.ComponentClassification.CatalogueBOrthogonalPointIsometry
open CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open NativePauliTransitiveCore NativeBinaryQuadraticLevels
open Module QuadraticMap
open scoped Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem split_orbit_index_odd {k : ℕ} (hk : 0 < k) : ¬ 2 ∣ (2^k+1)*(2^(k+1)-1) := by
  have hpow : 2 ∣ (2:ℕ)^(k+1) := dvd_pow_self 2 (by omega)
  have hminus : ¬ 2 ∣ (2:ℕ)^(k+1)-1 := by
    intro h
    have hd := Nat.dvd_sub hpow h
    rw [show (2:ℕ)^(k+1)-((2:ℕ)^(k+1)-1) = 1 by
      have := Nat.one_le_two_pow (n := k+1)
      omega] at hd
    exact Nat.prime_two.not_dvd_one hd
  refine Nat.prime_two.not_dvd_mul ?_ hminus
  intro h
  exact Nat.prime_two.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_pow_self 2 hk.ne'))

private theorem binary_minus_tail_group_no_split_orbit_index
    {K A : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (hK : Nat.card K = 2) {r : ℕ} (hr : 6 < r)
    {qA : QuadraticForm K A} (hani : qA.Anisotropic) (hreg : (polarBilin qA).Nondegenerate)
    (hdim : finrank K A = 2) {S : Subgroup (orthElementaryGroup (quadTail r qA))}
    (hS : S.index ∣ (2^(r+1)+1)*(2^(r+2)-1)) (hS1 : S.index ≠ 1) : False := by
  let G := orthElementaryGroup (quadTail r qA)
  let U := (tailUnipotent r qA).subgroupOf G
  let X := G ⧸ S
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := (isPGroup_tailUnipotent hani (r := r) (p := 2)).nonempty_fixed_point_of_prime_not_dvd_card
    X (fun h => split_orbit_index_odd (by omega : 0 < r+1) (h.trans hS))
  let R := MulAction.stabilizer G x
  let M := R.map G.subtype
  have hR : R.index = Nat.card X := by
    rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ]
    exact Nat.card_congr (Equiv.Set.univ X)
  have hMG : M ≤ G := Subgroup.map_subtype_le R
  have hUM : tailUnipotent r qA ≤ M := by
    intro u hu
    let uG : G := ⟨u, tailUnipotent_le hu⟩
    let uU : U := ⟨uG, hu⟩
    exact ⟨uG, MulAction.mem_stabilizer_iff.2 (MulAction.mem_fixedPoints.1 hx uU), rfl⟩
  have hne : M ≠ G := by
    intro he
    have htop : R = ⊤ := by
      rw [← Subgroup.comap_map_eq_self_of_injective G.subtype_injective R]
      change M.comap G.subtype = ⊤
      rw [he]
      exact Subgroup.subgroupOf_self G
    rw [htop, Subgroup.index_top] at hR
    exact hS1 hR.symm
  obtain ⟨a₀, ha₀⟩ : ∃ a : A, a ≠ 0 := by
    let : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K A)
    exact exists_ne 0
  obtain ⟨j, hj, hjr, hMP⟩ := stabilizes_tailFlag_of_tailUnipotent_le hani ha₀ hMG hUM hne
  have hRP : R ≤ MulAction.stabilizer G (tailFlag K A r j) := by
    intro g hg
    exact MulAction.mem_stabilizer_iff.2 (MulAction.mem_stabilizer_iff.1 (hMP ⟨g, hg, rfl⟩))
  have hIndex := Subgroup.index_dvd_of_le hRP
  rw [hR] at hIndex
  exact binary_minus_tail_stabilizer_index_not_dvd_split_orbit hK hr hj hjr
    hani hreg ⟨a₀, ha₀⟩ hdim (hIndex.trans hS)

private theorem binary_minus_lie_model_no_split_orbit_index {N : Type} [Group N] {k : ℕ}
    (hk : 8 ≤ k) (hmodel : LieModel N .POmegaMinus k 2 1) {S : Subgroup N}
    (hS : S.index ∣ (2^k+1)*(2^(k+1)-1)) (hS1 : S.index ≠ 1) : False := by
  obtain ⟨⟨-, -, hRank⟩, K, _, _, hK, b, c, hirr, ⟨e⟩⟩ :=
    hmodel.statedClassicalModel_of_ne_zero (by omega)
  let : CharP K 2 := ringChar_eq_of_card_eq Nat.prime_two (by decide : 1 ≤ 1) hK ▸ ringChar.charP K
  have hScalar := CFSG.SectionRank.EvenCover.statedScalars_subgroupOf_statedOmega_eq_bot
    (coe_quadMinus k K b c) (exists_map_ne_zero_of_hypPair _ (minusPair K b c ⟨0, by omega⟩))
  let eOmega := ((QuotientGroup.quotientMulEquivOfEq hScalar).trans QuotientGroup.quotientBot).trans
    (statedOmegaEquiv (coe_quadMinus k K b c) (commutator_orthogonalGroup_quadMinus hRank hirr))
  let eTail : N ≃* orthElementaryGroup (quadTail (k-1) (minusTailForm K b c)) :=
    (e.trans eOmega).trans (elementaryIsometryEquiv (minusTailIsometry k K b c)).symm
  let T := S.map eTail.toMonoidHom
  have hIndex : T.index = S.index := S.index_map_equiv eTail
  exact binary_minus_tail_group_no_split_orbit_index (r := k-1) (S := T)
    (by simpa using hK) (by omega)
    (anisotropic_minusTailForm hirr) (nondegenerate_minusTailForm hirr) finrank_fin_two_fun (by
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k+1 by omega, hIndex]
      exact hS) (by rwa [hIndex])

private theorem relIndex_dvd_of_right_normal {Q : Type*} [Group Q] [Finite Q]
    (T N : Subgroup Q) [N.Normal] : T.relIndex N ∣ T.index := by
  have hMul : T.relIndex N * N.index = N.relIndex T * T.index := calc
    _ = (T ⊓ N).index := by
      rw [← Subgroup.inf_relIndex_right]
      exact Subgroup.relIndex_mul_index inf_le_right
    _ = _ := by
      rw [inf_comm, ← Subgroup.inf_relIndex_right]
      exact (Subgroup.relIndex_mul_index inf_le_right).symm
  obtain ⟨u,hu⟩ := Subgroup.relIndex_dvd_index_of_normal (H := N) T
  have he : N.relIndex T * (T.relIndex N * u) = N.relIndex T * T.index := by
    calc
      _ = T.relIndex N * (N.relIndex T * u) := by ac_rfl
      _ = _ := by rw [← hu]; exact hMul
  have hpos : 0 < N.relIndex T := Nat.pos_of_ne_zero (N.subgroupOf T).index_ne_zero_of_finite
  exact ⟨u,(Nat.eq_of_mul_eq_mul_left hpos he).symm⟩

/-- A split rank-three binary linear action cannot have the one-rank-smaller
nonsplit binary orthogonal model as a normal subgroup with centralizer order dividing three. -/
theorem no_lower_binary_minus_socle_of_split_rank_three_of_conj_kernel_dvd_three
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 8 ≤ k) {A : QuadraticForm (ZMod 2) V} (hA : IsStdSpace true A (k+1))
    {Q : Subgroup (V ≃ₗ[ZMod 2] V)} (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal]
    (hKer : Nat.card (MulAut.conjNormal : Q →* MulAut N).ker ∣ 3)
    (hmodel : LieModel N .POmegaMinus k 2 1) : False := by
  classical
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun g : V ≃ₗ[ZMod 2] V => (g : V → V)) DFunLike.coe_injective
  have hOut := binary_minus_outer_order_le_two (hmodel.statedClassicalModel_of_ne_zero (by omega))
  have hN6 : N.index ∣ 6 := by
    let π : Q →* MulAut N := MulAut.conjNormal
    have hRange := (Subgroup.card_dvd_of_injective π.range.subtype π.range.subtype_injective).trans
      (card_mulAut_dvd_twice_of_outer_le_two hOut)
    have hCard : Nat.card Q ∣ 3*(2*Nat.card N) := by
      rw [← Subgroup.card_ker_mul_card_range π]
      exact mul_dvd_mul hKer hRange
    rw [← N.card_mul_index, show 3*(2*Nat.card N) = Nat.card N*6 by ring] at hCard
    exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hCard
  obtain ⟨⟨x, hx, hxA⟩, _⟩ := exists_quadratic_level_witnesses (by omega : 1 ≤ k) hA
  let : MulAction Q V :=
    { smul := fun g v => g.val v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hset : MulAction.orbit Q x = (singular A : Set V) := by
    ext y
    change (∃ g : Q, g.val x = y) ↔ y ∈ singular A
    simp only [singular, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨g, hg⟩ => ⟨?_, hg ▸ ?_⟩, fun ⟨hy, hyA⟩ => hT x y hx hy (hxA.trans hyA.symm)⟩
    · exact hg ▸ fun h => hx ((g.val).injective (h.trans (map_zero (g.val)).symm))
    · exact (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO g.property) x).trans hxA
  have hIndex : (MulAction.stabilizer Q x).index = (2^k+1)*(2^(k+1)-1) := by
    rw [MulAction.index_stabilizer, hset, Set.ncard_coe_finset]
    simpa only [ite_true] using singular_card_factor hA
  let T := MulAction.stabilizer Q x
  have hNIndex : (T.subgroupOf N).index ∣ (2^k+1)*(2^(k+1)-1) :=
    (relIndex_dvd_of_right_normal T N).trans (dvd_of_eq hIndex)
  have hN1 : (T.subgroupOf N).index ≠ 1 := by
    intro h
    have hNT : N ≤ T := Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp h)
    have hDiv := (Subgroup.index_dvd_of_le hNT).trans hN6
    change (MulAction.stabilizer Q x).index ∣ 6 at hDiv
    rw [hIndex] at hDiv
    have hk8 : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ k)
    have hPos : 1 < (2 : ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
    have hLarge : 6 < (2^k+1)*(2^(k+1)-1) :=
      (show 6 < (2:ℕ)^k+1 by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.not_dvd_of_pos_of_lt (by decide) hLarge hDiv
  exact binary_minus_lie_model_no_split_orbit_index hk hmodel hNIndex hN1

/-- The lower nonsplit rank is excluded in particular when conjugation is faithful. -/
theorem no_lower_binary_minus_socle_of_split_rank_three
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 8 ≤ k) {A : QuadraticForm (ZMod 2) V} (hA : IsStdSpace true A (k+1))
    {Q : Subgroup (V ≃ₗ[ZMod 2] V)} (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (N : Subgroup Q) [N.Normal]
    (hfaith : Function.Injective (MulAut.conjNormal : Q →* MulAut N))
    (hmodel : LieModel N .POmegaMinus k 2 1) : False := by
  have hKer := (MonoidHom.ker_eq_bot_iff _).2 hfaith
  exact no_lower_binary_minus_socle_of_split_rank_three_of_conj_kernel_dvd_three
    hk hA hO hT N (by simp [hKer]) hmodel

open GateSemantics NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- The even orthogonal socle of the rank-three action in split dyadic
rank has full rank and is the literal elementary orthogonal subgroup. -/
theorem canonical_rank_three_dyadic_orthogonal_full_rank_alternatives
    {k : ℕ} (hk : 4 ≤ k) (hd16 : 16 ≤ k+1) {e : ℕ} (hpow : k+1 = 2^(e+1))
    {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Γ] [Fintype Γ]
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (k+1))) (hA : IsStdSpace true A (k+1))
    (s : System (Label (k+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (N : Subgroup (canonicalLabelQuotient s u hn)) [N.Normal] [IsSimpleGroup N]
    (hNA : ¬ IsMulCommutative N)
    (hfaith : Function.Injective (MulAut.conjNormal :
      canonicalLabelQuotient s u hn →* MulAut N))
    {a f : ℕ} {split : Bool}
    (hmodel : LieModel N (if split then .POmegaPlus else .POmegaMinus) a 2 f) :
    let Q := canonicalLabelQuotient s u hn
    a = k+1 ∧ f = 1 ∧ split = true ∧ HasSimpleCore Q ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K 2], RankThreeAlternatives K A (k+1) Q := by
  obtain ⟨hf, hRank⟩ := canonical_rank_three_dyadic_orthogonal_alternatives
    hk hd16 hpow A hA s u hn hO hU hm N hNA hfaith hmodel
  rcases hRank with ⟨ha, hs, hS, hAlt⟩ | ⟨ha, hs⟩
  · exact ⟨ha, hf, hs, hS, hAlt⟩
  · subst a
    subst split
    subst f
    have hT := canonical_rank_three_transitive_of_moment_three (by omega : 1 ≤ k) hA s u hn hO hU hm
    exact (no_lower_binary_minus_socle_of_split_rank_three (by omega) hA hO hT N hfaith hmodel).elim

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
