import AdditiveDichotomyRebuild.NativeTetrahedralAlignedBlockCores
import AdditiveDichotomyRebuild.NativeTetrahedralOddPhysicalBlocks
import AdditiveDichotomyRebuild.NativeDihedralWidthAssembly
import CFSG.LieType.Universal.Unitary.Model

/-! Project the actual physical permutations to the centerless ordinary
core and retain commutation with the actual spectator placements. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower FiniteMomentCommutant
open NativeDihedralSocleExtraction NativeWeilFusionCapacity
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeCanonicalWeilOrbits NativeFlowPlacementFamily
open CFSG.Assembly.LowTwoRank CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem conj_injective_of_trivial_center {P : Type} [Group P]
    (hZ : Subgroup.center P = ⊥) : Function.Injective (MulAut.conj : P →* MulAut P) := by
  rw [←MonoidHom.ker_eq_bot_iff,eq_bot_iff]
  intro x hx
  have h : x ∈ Subgroup.center P := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy := congrArg (fun e : MulAut P => e y) (MonoidHom.mem_ker.mp hx)
    change x*y*x⁻¹ = y at hy
    exact ((mul_inv_eq_iff_eq_mul).mp hy).symm
  rwa [hZ] at h

/-- An inner conjugation action on a centerless normal core has a unique
homomorphic projection to that very core. -/
theorem exists_inner_core_projection {P : Type} [Group P] (L : Subgroup P) [L.Normal]
    (hZ : Subgroup.center L = ⊥)
    (hInner : ∀ p : P, ∃ u : L, MulAut.conj u = MulAut.conjNormal (H:=L) p) :
    ∃ π : P →* L, (∀ p, MulAut.conj (π p) = MulAut.conjNormal (H:=L) p) ∧
      ∀ u : L, π u.val = u := by
  classical
  let c := MulAut.conjNormal (H:=L)
  choose u hu using hInner
  have hI := conj_injective_of_trivial_center hZ
  let π : P →* L :=
    { toFun := u
      map_one' := hI (by rw [hu,map_one,map_one])
      map_mul' := fun x y => hI (by rw [hu,map_mul,map_mul,hu,hu]) }
  refine ⟨π,hu,fun v => hI ?_⟩
  rw [show MulAut.conj (π v.val) = c v.val from hu v.val]
  ext x
  rfl

/-- The displayed unit permutation matrices distinguish wire permutations. -/
theorem physicalPermutationHom_injective (n : ℕ) : Function.Injective (physicalPermutationHom n) := by
  classical
  intro σ τ hστ
  have hWire (x : Bits n) : wireAction σ x = wireAction τ x := by
    have h := congrArg (fun U : AmbientGroup n => U.val (wireAction σ x) x) hστ
    change (if wireAction σ x = wireAction σ x then (1:ℂ) else 0) =
      (if wireAction σ x = wireAction τ x then (1:ℂ) else 0) at h
    by_contra hn
    simp [hn] at h
  apply Equiv.ext
  intro i
  by_contra hi
  let x : Bits n := fun j => if j = i then 1 else 0
  have h := congrFun (hWire x) (σ i)
  have hne : τ.symm (σ i) ≠ i := fun h => hi (by simpa using congrArg τ h)
  simp [wireAction_apply,x,hne] at h

/-- The permutation group is inserted into the actual ordinary width group. -/
def physicalWidthPermutation (G : GateLibrary) (n : ℕ) : Equiv.Perm (Fin n) →* widthGroup G n :=
  (physicalPermutationHom n).codRestrict _ (physicalPermutation_mem_widthGroup G)

private theorem center_wire_permutation_eq_one {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : p ∈ Subgroup.center (Equiv.Perm (Fin n))) : p = 1 := by
  classical
  apply Equiv.ext
  intro i
  change p i = i
  by_contra hne
  let s : Finset (Fin n) := {i,p i}
  have hs : s.card = 2 := by simp [s,Ne.symm hne]
  have hproper : s ≠ Finset.univ := by
    intro h
    rw [h,Finset.card_univ,Fintype.card_fin] at hs
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin n, j ∉ s := by
    by_contra! h
    apply hproper
    ext j
    simp [h j]
  have hj' : j ≠ i ∧ j ≠ p i := by simpa [s] using hj
  let q := Equiv.swap (p i) j
  have h := congrArg (fun v : Equiv.Perm (Fin n) => v i) (Subgroup.mem_center_iff.mp hp q)
  change q (p i)=p (q i) at h
  rw [show q (p i)=j from Equiv.swap_apply_left _ _,
    show q i=i from Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hj'.1)] at h
  exact hj'.2 h

/-- In the actual fixed tetrahedral frame, the dimension-twelve commutant
makes every width element centralizing the ordinary core central in the
whole width group. -/
theorem center_of_commuting_with_tetrahedral_residual (G : GateLibrary) {n : ℕ} (hn : 4 ≤ n)
    (hG : ∀ g, Fixed (G.matrix g))
    (hDim : Module.finrank ℂ (commutant (matrixRepresentation
      ((widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype))) = 12)
    (x : widthGroup G n) (hx : ∀ u : WidthResidual (widthGroup G n), Commute u.val x) :
    x ∈ Subgroup.center (widthGroup G n) := by
  let ρ := (widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype
  have hFixed (u : WidthResidual (widthGroup G n)) : Fixed (matrixValue ρ u) :=
    widthGroup_fixed hG u.val.property
  have hEq := coreCommutant_eq_gaugeSpan ρ hFixed
    (hDim.trans (gaugeSpan_finrank_eq_twelve_of_core hn ρ hFixed hDim).symm)
  have hx' : x.val.val ∈ coreCommutant ρ := (mem_coreCommutant_iff _ _).mpr fun u =>
    congrArg (fun v : widthGroup G n => v.val.val) (hx u).eq
  rw [hEq] at hx'
  exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Units.ext
    (commute_of_mem_gaugeSpan (widthGroup_fixed hG y.property) hx').eq)

/-- The actual ordinary residual identified with binary SU has trivial
center when its natural rank is coprime to three. -/
theorem binary_unitary_residual_center_eq_bot {F P : Type} [Field F] [Finite F] [CharP F 2]
    [Group P] {r : ℕ} (hF : Nat.card F = 4) (hr : 5 ≤ r) (hc : Nat.gcd r 3 = 1)
    (e : StandardSU F r ≃* P) : Subgroup.center P = ⊥ := by
  let η := equivStatedSU (p:=2) (f:=1) (show Nat.card F = (2^1)^2 from hF) r
  let ξ := e.symm.trans η
  letI : Group.IsPerfect (StandardSU F r) := standardSU_perfect hF hr
  have hp : Group.IsPerfect (StatedSU r 2 F) :=
    Group.IsPerfect.ofSurjective (f:=η.toMonoidHom) η.surjective
  have hs := projectiveSU_simple hF (by omega : 4 ≤ r)
  have hz := (isQuasisimple_statedSU hp hs).2.trans (statedSU_scalar_eq_bot hF (by omega) hc)
  apply le_antisymm ?_ bot_le
  intro p hp
  have he : ξ p ∈ Subgroup.center (StatedSU r 2 F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨q,rfl⟩ := ξ.surjective y
    simpa only [map_mul] using congrArg ξ (Subgroup.mem_center_iff.mp hp q)
  apply Subgroup.mem_bot.mpr
  apply ξ.injective
  simpa only [hz,Subgroup.mem_bot,map_one] using he

private theorem widthResidual_normal (P : Type) [Group P] : (WidthResidual P).Normal := by
  rw [widthResidual_eq_perfectResidual]
  letI : (perfectResidual P).Characteristic := perfectResidual_characteristic
  infer_instance

/-- The original ordinary width projection is faithful on the physical
permutations, once the residual action is inner. -/
theorem exists_tetrahedral_width_projection (G : GateLibrary) {n : ℕ} (hn : 4 ≤ n)
    (hG : ∀ g, Fixed (G.matrix g))
    (hDim : Module.finrank ℂ (commutant (matrixRepresentation
      ((widthGroup G n).subtype.comp (WidthResidual (widthGroup G n)).subtype))) = 12)
    (hZ : Subgroup.center (WidthResidual (widthGroup G n)) = ⊥)
    (hInner : letI : (WidthResidual (widthGroup G n)).Normal :=
        widthResidual_normal (widthGroup G n)
      ∀ x : widthGroup G n, ∃ u : WidthResidual (widthGroup G n),
        MulAut.conj u = MulAut.conjNormal (H:=WidthResidual (widthGroup G n)) x) :
    ∃ π : widthGroup G n →* WidthResidual (widthGroup G n),
      (∀ u : WidthResidual (widthGroup G n), π u.val = u) ∧
      (∀ x : widthGroup G n, Commute x (π x).val) ∧
      Function.Injective (π.comp (physicalWidthPermutation G n)) ∧
      ∀ (x : widthGroup G n) (u : WidthResidual (widthGroup G n)),
        x*u.val*x⁻¹=(π x).val*u.val*((π x).val)⁻¹ := by
  let P := widthGroup G n
  let L := WidthResidual P
  letI : L.Normal := widthResidual_normal P
  obtain ⟨π,hπ,hRetract⟩ := exists_inner_core_projection L hZ hInner
  have hϕ (x : P) (u : L) : x*u.val*x⁻¹=(π x).val*u.val*((π x).val)⁻¹ := by
    have h := congrArg (fun c : MulAut L => (c u).val) (hπ x)
    exact h.symm
  have hKernel (x : P) (hx : π x = 1) : x ∈ Subgroup.center P := by
    apply center_of_commuting_with_tetrahedral_residual G hn hG hDim x
    intro u
    have h := hϕ x u
    rw [hx,Subgroup.coe_one,one_mul,inv_one,mul_one] at h
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm
  refine ⟨π,hRetract,fun x => ?_,?_,hϕ⟩
  · have h := hϕ x (π x)
    rw [mul_inv_cancel_right] at h
    exact (mul_inv_eq_iff_eq_mul).mp h
  · rw [←MonoidHom.ker_eq_bot_iff,eq_bot_iff]
    intro p hp
    have h := hKernel (physicalWidthPermutation G n p) (MonoidHom.mem_ker.mp hp)
    apply Subgroup.mem_bot.mpr
    apply center_wire_permutation_eq_one (by omega)
    apply Subgroup.mem_center_iff.mpr
    intro q
    apply physicalPermutationHom_injective n
    rw [map_mul,map_mul]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp h (physicalWidthPermutation G n q))

/-- A physical swap commutes with every original element placed wholly
on its spectator wires. -/
theorem physical_swap_commutes_spectator_placement {k n : ℕ} (p : Placement k n)
    (a b : Fin n) (ha : ∀ j, p j ≠ a) (hb : ∀ j, p j ≠ b) (U : AmbientGroup k) :
    Commute (physicalPermutationHom n (Equiv.swap a b)) (placementUnitHom p U) := by
  let s := Equiv.swap a b
  have hp : relabelPlacement s p = p := by
    apply Function.Embedding.ext
    intro j
    exact Equiv.swap_apply_of_ne_of_ne (ha j) (hb j)
  apply mul_inv_eq_iff_eq_mul.mp
  apply Units.ext
  change physicalPermutation s * place p U.val * (physicalPermutation s).conjTranspose = place p U.val
  rw [place_relabelPlacement,hp]

/-- A projected nontrivial transposition remains an involution and
commutes with the actual perfect spectator core. -/
theorem projected_swap_involution_commutes_spectators (G : GateLibrary) {k n : ℕ}
    (π : widthGroup G n →* WidthResidual (widthGroup G n))
    (hRetract : ∀ u : WidthResidual (widthGroup G n), π u.val = u)
    (hInj : Function.Injective (π.comp (physicalWidthPermutation G n)))
    (p : Placement k n) {a b : Fin n} (hab : a ≠ b)
    (ha : ∀ j, p j ≠ a) (hb : ∀ j, p j ≠ b)
    {J : Type} [Group J] [Group.IsPerfect J] (f : J →* widthGroup G k) :
    let t := (π.comp (physicalWidthPermutation G n)) (Equiv.swap a b)
    t^2 = 1 ∧ t ≠ 1 ∧ ∀ g, Commute t (oddBlock_residualPlacement G p f g) := by
  let ψ := π.comp (physicalWidthPermutation G n)
  let s := Equiv.swap a b
  have hs₂ : s^2=1 := by rw [pow_two]; exact Equiv.swap_mul_self _ _
  have hs₀ : s ≠ 1 := fun h => hab ((congrArg (fun q : Equiv.Perm (Fin n) => q a) h).symm.trans
    (Equiv.swap_apply_left a b))
  refine ⟨by rw [← map_pow,hs₂,map_one],fun h => hs₀ (hInj (h.trans ψ.map_one.symm)),fun g => ?_⟩
  have hc : Commute (physicalWidthPermutation G n s) (oddBlock_residualPlacement G p f g).val :=
    Subtype.ext (physical_swap_commutes_spectator_placement p a b ha hb (f g).val).eq
  have hh := hc.map π
  rw [hRetract] at hh
  exact hh

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
