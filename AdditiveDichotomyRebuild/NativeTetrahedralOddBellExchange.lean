import AdditiveDichotomyRebuild.NativeTetrahedralOddBellCoordinates

/-! The actual Bell form exchanges the nonidentity odd logical charges. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation Module Matrix
open TensorSquareReduction (HasExactUnaryCharacters)
open NativeMultiplicityMoments NativeBellCharacterBridge NativeCyclicWeilBellExchange
open NativeWeilFusionCapacity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev OddChargeCoordinates {n : ℕ} (hn : Odd n) (ζ : ℂ) :=
  Fin (oddLogicalChargeDegree hn ζ) → ℂ

abbrev oddChargeRepresentation (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) :=
  MultiplicityBellForms.representation (oddLogicalActualChargeUnitary G hn hG ζ)

private def oddCoordinateConjugation (ι : Type*) : (ι→ℂ) ≃ₛₗ[starRingEnd ℂ] (ι→ℂ) where
  toFun x i := star (x i)
  invFun x i := star (x i)
  left_inv _ := funext fun _ => star_star _
  right_inv _ := funext fun _ => star_star _
  map_add' _ _ := funext fun _ => map_add (starRingEnd ℂ) _ _
  map_smul' _ _ := funext fun _ => map_mul (starRingEnd ℂ) _ _

/-- Dimension excludes the identity target, and a unitary fourth
moment excludes a nonzero Bell self-component. -/
theorem oddBell_exchanges_nonreal_charges (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    (B : NativeBellForm G) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Fintype (widthGroup G n)]
    (hd : 3 ≤ oddLogicalChargeDegree hn w)
    (hIr : ∀ i : Fin 3, IsIrreducible (oddChargeRepresentation G hn hG (w^i.val)))
    (hM : FiniteMoment.fourthMoment (fun g => (oddLogicalActualChargeUnitary G hn hG w g).val)=2) :
    ∃ E : OddChargeCoordinates hn w ≃ₛₗ[starRingEnd ℂ] OddChargeCoordinates hn (star w),
      ∀ g x, oddChargeRepresentation G hn hG (star w) g (E x) =
        (widthCharacter hexact B n g:ℂ) • E (oddChargeRepresentation G hn hG w g x) := by
  let U := OddChargeCoordinates hn w
  let A := oddChargeRepresentation G hn hG w
  let A' (i : Fin 3) := oddChargeRepresentation G hn hG (w^i.val)
  let ξ := widthCharacter hexact B n
  let J := bellAntiLinearEquiv B n
  let W := oddPhysicalChargeWrite G hn hG w 0
  have hRoots (i : Fin 3) : (w^i.val)^3=1 := by rw [pow_right_comm,hw.pow_eq_one,one_pow]
  let R (a : Bit) (i : Fin 3) := oddPhysicalChargeRead G hn hG (hRoots i) a
  let L (a : Bit) (i : Fin 3) : U →ₛₗ[starRingEnd ℂ] OddChargeCoordinates hn (w^i.val) :=
    { toFun := fun x => R a i (J (W x))
      map_add' := fun x y => by rw [map_add,map_add,map_add]
      map_smul' := fun c x => by rw [map_smul,map_smulₛₗ,map_smul] }
  have hNonzero : ∃ (a : Bit) (i : Fin 3), L a i≠0 := by
    by_contra! h
    letI : Nonempty (Fin (oddLogicalChargeDegree hn w)) := ⟨⟨0,by omega⟩⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : U)
    have hZero : J (W x)=0 := by
      apply oddPhysicalChargeRead_all_zero G hn hG w hw _ hRoots
      intro a i
      exact LinearMap.congr_fun (h a i) x
    apply hx
    apply oddPhysicalChargeWrite_injective G hn hG w 0
    apply J.injective
    simpa only [map_zero] using hZero
  obtain ⟨a,i,hL⟩ := hNonzero
  have hCov (g : widthGroup G n) (x : U) :
      A' i g (L a i x) = (ξ g:ℂ) • L a i (A g x) := by
    have hAct : (oddLogicalActualChargeUnitary G hn hG w g).val.mulVec x = A g x := rfl
    change (oddLogicalActualChargeUnitary G hn hG (w^i.val) g).val.mulVec (R a i (J (W x))) =
      (ξ g:ℂ) • R a i (J (W (A g x)))
    rw [←oddPhysicalChargeRead_covariant G hn hG (hRoots i),
      bellAntiLinear_width_covariance hexact B g,map_smul,
      oddPhysicalChargeWrite_covariant G hn hG w 0 g,hAct] <;> rfl
  have hOne : w^(1:Fin 3).val = w := by
    change w^(1:ℕ) = w
    exact pow_one w
  letI : IsIrreducible A := by
    have h := hIr (1 : Fin 3)
    rw [hOne] at h
    exact h
  letI : IsIrreducible (A' i) := hIr i
  let E := LinearEquiv.ofBijective (L a i)
    (bijective_of_nonzero_semilinear_covariant A (A' i) ξ (L a i) hL hCov)
  have hw1 := hw.ne_one (by decide : 1 < 3)
  have hId : i≠0 := by
    rintro rfl
    let e : U ≃ₗ[ℂ] OddChargeCoordinates hn (w^(0:Fin 3).val) :=
      (oddCoordinateConjugation _).trans E
    have hdim := e.finrank_eq
    simp only [U,OddChargeCoordinates,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Fin.val_zero,pow_zero] at hdim
    have hpos : n≠0 := by obtain ⟨j,hj⟩ := hn; omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have h₀ := oddLogicalChargeDegree_three_mul_one hn
    have h₁ := oddLogicalChargeDegree_three_mul_nontrivial hn hw.pow_eq_one hw1
    omega
  have excludeSelf (z : ℂ) (hz : z = w)
      (M : U →ₛₗ[starRingEnd ℂ] OddChargeCoordinates hn z) (hM₀ : M ≠ 0)
      (hM₁ : ∀ g x, oddChargeRepresentation G hn hG z g (M x) = (ξ g:ℂ) • M (A g x)) :
      False := by
    subst z
    exact fourthMoment_ne_two_of_antilinear_covariance
      (oddLogicalActualChargeUnitary G hn hG w) ξ (by simpa only [Fintype.card_fin] using hd)
      M hM₀ hM₁ hM
  have hNonreal : i≠1 := by
    rintro rfl
    exact excludeSelf _ hOne (L a (1:Fin 3)) hL hCov
  have hOther : i=2 := by fin_cases i <;> simp_all
  subst i
  have he : star w=w^(2:Fin 3).val := by simpa using cubic_conj_eq_square hw.pow_eq_one
  rw [he]
  exact ⟨E,hCov⟩

/-- On the actual perfect residual cover the Bell character is trivial. -/
theorem oddBell_exchanges_nonreal_charges_on_perfect (G : GateLibrary) {n : ℕ}
    (hn : Odd n) (hexact : HasExactUnaryCharacters G) (hG : ∀ g, Fixed (G.matrix g))
    (B : NativeBellForm G) (w : ℂ) (hw : IsPrimitiveRoot w 3)
    [Fintype (widthGroup G n)] (hd : 3 ≤ oddLogicalChargeDegree hn w)
    (hIr : ∀ i : Fin 3, IsIrreducible (oddChargeRepresentation G hn hG (w^i.val)))
    (hM : FiniteMoment.fourthMoment (fun g => (oddLogicalActualChargeUnitary G hn hG w g).val)=2)
    {D : Type} [Group D] [Group.IsPerfect D] (u : D →* widthGroup G n) :
    ∃ E : OddChargeCoordinates hn w ≃ₛₗ[starRingEnd ℂ] OddChargeCoordinates hn (star w),
      ∀ g x, E (oddChargeRepresentation G hn hG w (u g) x) =
        oddChargeRepresentation G hn hG (star w) (u g) (E x) := by
  obtain ⟨E,hE⟩ := oddBell_exchanges_nonreal_charges G hn hexact hG B w hw hd hIr hM
  refine ⟨E,fun g x => ?_⟩
  have hξ : widthCharacter hexact B n (u g)=1 :=
    perfect_eq_one_of_commute ((widthCharacter hexact B n).comp u) (fun _ _ => mul_comm _ _) g
  simpa only [hξ,Units.val_one,one_smul] using (hE (u g) x).symm

end
end AdditiveDichotomyRebuild.NativeTetrahedral
