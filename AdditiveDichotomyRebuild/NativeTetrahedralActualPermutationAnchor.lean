import AdditiveDichotomyRebuild.NativeTetrahedralPermutationGram

/-! The literal spectators of each original swap supply the transvection
roots needed to align the actual ordinary residual at an odd width. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment

open GateSemantics ProjectiveTower Module
open NativeDihedralSocleExtraction NativeWeilFusionCapacity NativeCanonicalWeilOrbits
open NativeCyclicChargeNormalizer
open NativePauliRankThreeCore CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F V : Type} [Field F] [Finite F] [CharP F 2]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Select an ordered placement of all wires other than the two
swapped wires. -/
theorem exists_swap_spectator_placement {k : ℕ} {a b : Fin (k+2)} (h : a ≠ b) :
    ∃ p : Placement k (k+2), (∀ j, p j ≠ a) ∧ ∀ j, p j ≠ b := by
  classical
  let S : Finset (Fin (k+2)) := (Finset.univ.erase a).erase b
  have hb : b ∈ (Finset.univ : Finset (Fin (k+2))).erase a :=
    Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  have hcard : Fintype.card (↥S) = k := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let p : Placement k (k+2) := e.toEmbedding.trans (Function.Embedding.subtype _)
  exact ⟨p,fun j => (Finset.mem_erase.mp (Finset.mem_erase.mp (e j).property).2).1,
    fun j => (Finset.mem_erase.mp (e j).property).1⟩

private def linearEndOfEquiv : (V ≃ₗ[F] V) →* Module.End F V where
  toFun := LinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem linearEndOfEquiv_injective : Function.Injective (linearEndOfEquiv (F:=F) (V:=V)) :=
  fun f g h => LinearEquiv.ext fun x => DFunLike.congr_fun h x

private theorem cubicScalarSU_ne_one_of_pos {s : ℕ}
    (hF : Nat.card F = 4) (hs : 0 < s) (h₃ : 3 ∣ s) (w : Fˣ) (hw : w ≠ 1) :
    cubicScalarSU hF h₃ w ≠ 1 := by
  intro he
  let a : Fin s := ⟨0,hs⟩
  have hh := congrArg
    (fun g : StandardSU F s => (g.val : Matrix (Fin s) (Fin s) F) a a) he
  change (Matrix.GeneralLinearGroup.scalar (Fin s) w : Matrix (Fin s) (Fin s) F) a a = 1 at hh
  rw [Matrix.GeneralLinearGroup.coe_scalar] at hh
  apply hw
  apply Units.ext
  simpa [Matrix.scalar] using hh

/-- For an arbitrary original wire transposition at the ambient width,
its projection to the actual ordinary core is a Hermitian transvection. -/
theorem actual_projected_swap_is_hermitian_transvection
    (G : GateLibrary) {s : ℕ} (hF : Nat.card F = 4) (hs : 5 ≤ s) (h₃ : 3 ∣ s)
    (w : Fˣ) (hw : w ≠ 1)
    (f : StandardSU F s →* widthGroup G (s+1)) (hf : Function.Injective f)
    (π : widthGroup G ((s+2)+1) →* WidthResidual (widthGroup G ((s+2)+1)))
    (hπ : ∀ u : WidthResidual (widthGroup G ((s+2)+1)), π u.val = u)
    (hπi : Function.Injective (π.comp (physicalWidthPermutation G ((s+2)+1))))
    (ν : WidthResidual (widthGroup G ((s+2)+1)) →* (V ≃ₗ[F] V)) (hν : Function.Injective ν)
    (hd : finrank F V = s+2)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm) (hnd : B.SeparatingLeft)
    (hPres : ∀ u x y, B (ν u x) (ν u y) = B x y)
    {a b : Fin ((s+2)+1)} (hab : a ≠ b) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 ∧ ∀ x,
      (ν.comp (π.comp (physicalWidthPermutation G ((s+2)+1)))) (Equiv.swap a b) x =
        x+B v x • v := by
  letI : Group.IsPerfect (StandardSU F s) := standardSU_perfect hF hs
  obtain ⟨p,ha,hb⟩ := exists_swap_spectator_placement (k:=s+1) hab
  let j := oddBlock_residualPlacement G p f
  have hj : Function.Injective j :=
    (MulEquiv.subgroupCongr (widthResidual_eq_perfectResidual (widthGroup G ((s+2)+1))).symm).injective.comp
      (oddBlock_perfectPlacement_injective G p f hf)
  let ρ : Representation F (StandardSU F s) V := linearEndOfEquiv.comp (ν.comp j)
  have hρ : Function.Injective ρ := linearEndOfEquiv_injective.comp (hν.comp hj)
  have hVisible : ρ (cubicScalarSU hF h₃ w) ≠ 1 := by
    intro he
    exact cubicScalarSU_ne_one_of_pos hF (by omega) h₃ w hw (hρ (he.trans ρ.map_one.symm))
  obtain ⟨hT,hTne,hComm⟩ := projected_swap_involution_commutes_spectators G π hπ hπi p hab ha hb f
  let u := (π.comp (physicalWidthPermutation G ((s+2)+1))) (Equiv.swap a b)
  let t := ν u
  have hInvol : Function.Involutive t := by
    have he : t^2 = 1 := by rw [←map_pow,hT,map_one]
    intro x
    exact congrArg (fun a : V ≃ₗ[F] V => a x) (by simpa only [pow_two] using he)
  have htne : t ≠ 1 := fun h => hTne (hν (h.trans ν.map_one.symm))
  have hSmall : finrank F V < s.choose 2 := by
    rw [hd,Nat.choose_two_right]
    have h := Nat.mul_le_mul_left s (show 4 ≤ s - 1 by omega)
    omega
  have htComm (g : StandardSU F s) : Commute t.toLinearMap (ρ g) :=
    ((hComm g).map ν).map linearEndOfEquiv
  exact transvection_of_involution_centralizing_cubic_spectator hF hs h₃ w hw ρ hd hSmall hVisible
    B hB hnd t hInvol htne (hPres u) htComm

/-- The coordinate identification sends every original projected wire
permutation to literal relabeling on the sum-zero labels. -/
theorem actual_projected_permutation_wire_anchor
    (G : GateLibrary) {s : ℕ} (hF : Nat.card F = 4) (hs : 5 ≤ s) (h₃ : 3 ∣ s)
    (hOdd : Odd ((s+2)+1)) (w : Fˣ) (hw : w ≠ 1)
    (f : StandardSU F s →* widthGroup G (s+1)) (hf : Function.Injective f)
    (π : widthGroup G ((s+2)+1) →* WidthResidual (widthGroup G ((s+2)+1)))
    (hπ : ∀ u : WidthResidual (widthGroup G ((s+2)+1)), π u.val = u)
    (hπi : Function.Injective (π.comp (physicalWidthPermutation G ((s+2)+1))))
    (ν : WidthResidual (widthGroup G ((s+2)+1)) →* (V ≃ₗ[F] V)) (hν : Function.Injective ν)
    (hd : finrank F V = s+2)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F) (hB : B.IsSymm) (hnd : B.SeparatingLeft)
    (hPres : ∀ u x y, B (ν u x) (ν u y) = B x y) :
    ∃ E : supportedSumZero (F:=F) (I:=Fin ((s+2)+1)) Finset.univ ≃ₗ[F] V,
      (∀ x y, B (E x) (E y) = wireSumZeroHermitian (s+2) x y) ∧
      ∀ p x, ν (π (physicalWidthPermutation G ((s+2)+1) p)) (E x) =
        E (wirePermutationNatural (s+2) p x) := by
  let ψ := ν.comp (π.comp (physicalWidthPermutation G ((s+2)+1)))
  apply exists_wire_sum_zero_permutation_isometry hF hOdd hd B hB ψ (hν.comp hπi)
  intro i
  have hi : (i.castSucc : Fin ((s+2)+1)) ≠ i.succ := fun h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at hv
    omega
  exact actual_projected_swap_is_hermitian_transvection G hF hs h₃ w hw f hf π hπ hπi ν hν
    hd B hB hnd hPres hi

end
end AdditiveDichotomyRebuild.NativeTetrahedral.BlockAlignment
