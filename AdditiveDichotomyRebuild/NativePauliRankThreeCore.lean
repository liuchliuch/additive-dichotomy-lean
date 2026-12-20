import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary
import AdditiveDichotomyRebuild.NativePauliMomentOrbits
import CFSG.ClassicalGroups.Orthogonal.Eichler

/-! The local deductions surrounding the rank-three classification:
the actual moment gives transitive levels, semilinearity is excluded by
the orbit order, and the natural unitary model has the wrong sign in odd
orthogonal rank. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open NativeBinaryQuadraticLevels NativeExtraspecialOperatorBasis
open NativePauliMomentOrbits NativePauliNormalizerTrace FiniteMomentCommutant
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ClassicalGroups.Orthogonal

noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V]

/-- Both nonzero levels of either standard sign occur in the rank range
used for the classification. -/
theorem exists_quadratic_level_witnesses {k : ℕ} (hk : 1 ≤ k) {ε : Bool}
    {A : QuadraticForm (ZMod 2) V} (hstd : IsStdSpace ε A (k+1)) :
    (∃ x : V, x ≠ 0 ∧ A x = 0) ∧ (∃ y : V, A y ≠ 0) := by
  obtain ⟨hs,hn⟩ := level_cardinalities hstd
  have hp : (2:ℤ) ≤ 2^k := by
    exact (pow_one (2:ℤ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hk)
  have he : 2*(2:ℤ)^k ≤ 2^(2*k+1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs0 : 0 < (singular A).card := by
    suffices h : 0 < ((singular A).card:ℤ) by exact_mod_cast h
    rw [hs]
    cases ε <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  have hn0 : 0 < (nonsingular A).card := by
    suffices h : 0 < ((nonsingular A).card:ℤ) by exact_mod_cast h
    rw [hn]
    cases ε <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hs0
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hn0
  exact ⟨⟨x,by simpa [singular] using hx⟩,⟨y,by simpa [nonsingular] using hy⟩⟩

section Moment

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

def linearLabelAut (g : V ≃ₗ[ZMod 2] V) : MulAut (Multiplicative V) where
  toFun x := Multiplicative.ofAdd (g x.toAdd)
  invFun x := Multiplicative.ofAdd (g.symm x.toAdd)
  left_inv x := congrArg Multiplicative.ofAdd (g.symm_apply_apply x.toAdd)
  right_inv x := congrArg Multiplicative.ofAdd (g.apply_symm_apply x.toAdd)
  map_mul' x y := congrArg Multiplicative.ofAdd (map_add g x.toAdd y.toAdd)

def actualLabelAction (ρ : G →* (V ≃ₗ[ZMod 2] V)) : G →* MulAut (Multiplicative V) where
  toFun g := linearLabelAut (ρ g)
  map_one' := by rw [map_one]; ext x; rfl
  map_mul' g h := by rw [map_mul]; ext x; rfl

/-- Transitivity on the actual quadratic labels follows from the fourth
moment, using the existing operator-basis orbit argument. -/
theorem moment_three_quadratic_level_transitive {k : ℕ} (hk : 1 ≤ k) {ε : Bool}
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace ε A (k+1))
    (s : System (Multiplicative V) ι) (U : G →* MatUnit ι)
    (ρ : G →* (V ≃ₗ[ZMod 2] V))
    (hact : ∀ g, RealizesAction s (U g) (linearLabelAut (ρ g)))
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (U g : Mat ι))
    (hm : FiniteMoment.fourthMoment (matrixValue U) = 3)
    (hA : ∀ g x, A (ρ g x) = A x)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : A x = A y) :
    ∃ g : G, ρ g x = y := by
  obtain ⟨⟨v,hv0,hv⟩,w,hw⟩ := exists_quadratic_level_witnesses hk hstd
  have he : ∃ z : V, z ≠ 0 ∧ A x ≠ A z := by
    by_cases hx0 : A x = 0
    · refine ⟨w,fun hz => hw (hz ▸ map_zero A),hx0 ▸ Ne.symm hw⟩
    · exact ⟨v,hv0,hv.symm ▸ hx0⟩
  obtain ⟨z,hz0,hz⟩ := he
  obtain ⟨g,hg⟩ := nonidentity_labels_transitive_on_levels_of_moment_three s U
    (actualLabelAction ρ) hact hU hm (fun p => A p.toAdd) hA
    (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) (Multiplicative.ofAdd z)
    hx hy hz0 hxy hz
  exact ⟨g,congrArg Multiplicative.toAdd hg⟩

end Moment

section OddPlus

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- A natural special-unitary action on the four-element field cannot
preserve a plus quadratic form of the same odd rank. -/
theorem no_naturalSU_odd_plus {k : ℕ} (hk : 4 ≤ k) (hodd : Odd (k+1))
    (hK : Fintype.card K = 4)
    (A : QuadraticForm (ZMod 2) V) (hstd : IsStdSpace true A (k+1))
    (e : V ≃ (Fin (k+1) → K)) (he0 : e 0 = 0)
    (ρ : naturalSU K (k+1) →* (V ≃ₗ[ZMod 2] V))
    (he : ∀ g x, e (ρ g x) = g • e x)
    (hA : ∀ g x, A (ρ g x) = A x) : False := by
  classical
  let N : V → ZMod 2 := fun x => binaryHermitianNorm (e x)
  obtain ⟨⟨z,hz0,hz⟩,p,hp⟩ := exists_quadratic_level_witnesses (by omega) hstd
  have hp0 : p ≠ 0 := fun h => hp (h ▸ map_zero A)
  have e_nonzero (x : V) (hx : x ≠ 0) : e x ≠ 0 := fun hz => hx (e.injective (hz.trans he0.symm))
  have hsame (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hN : N x = N y) : A x = A y := by
    obtain ⟨g,hg⟩ := naturalSU_transitive_hermitian_level hK (by omega)
      (e_nonzero x hx) (e_nonzero y hy) hN
    have hh : ρ g x = y := e.injective ((he g x).trans hg)
    exact (hA g x).symm.trans (congrArg A hh)
  have hsep : N p ≠ N z := fun h => hp ((hsame p z hp0 hz0 h).trans hz)
  have hbin : ∀ a b c : ZMod 2, a ≠ b → c ≠ a → c = b := by decide
  have hlevel (x : V) : A x ≠ 0 ↔ x ≠ 0 ∧ N x = N p := by
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => hx (h ▸ map_zero A)
      refine ⟨hx0, ?_⟩
      by_contra h
      exact hx ((hsame x z hx0 hz0 (hbin _ _ _ hsep h)).trans hz)
    · rintro ⟨hx0,hx⟩
      exact (hsame x p hx0 hp0 hx).trans_ne hp
  obtain ⟨hZ,hNZ⟩ := hermitian_level_cardinalities hK k
  simp only [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)] at hZ hNZ
  have hQ := (level_cardinalities hstd).2
  simp only [ite_true] at hQ
  have hpow : 0 < (2:ℤ)^k := by positivity
  have hzero : (0 : Fin (k+1) → K) ∈ hermitianZero := by simp [hermitianZero]
  have hErcard : ((hermitianZero (n := k+1) (K := K)).erase 0).card =
      (hermitianZero (n := k+1) (K := K)).card - 1 := Finset.card_erase_of_mem hzero
  have hErcast : (((hermitianZero (n := k+1) (K := K)).erase 0).card : ℤ) =
      ((hermitianZero (n := k+1) (K := K)).card : ℤ) - 1 := by
    rw [hErcard,Nat.cast_sub (Finset.card_pos.mpr ⟨0,hzero⟩),Nat.cast_one]
  have htwo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases htwo (N p) with h | h
  · let f : (nonsingular A : Set V) ≃ ((hermitianZero (K := K) (n := k+1)).erase 0 : Set _) :=
      e.subtypeEquiv fun x => by
        simp only [Finset.mem_coe,nonsingular,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_erase,hermitianZero,hlevel,h]
        change (x ≠ 0 ∧ N x = 0) ↔ (e x ≠ 0 ∧ N x = 0)
        constructor
        · rintro ⟨hx,hN⟩
          exact ⟨e_nonzero x hx,hN⟩
        · rintro ⟨hx,hN⟩
          exact ⟨fun hz => hx (hz ▸ he0),hN⟩
    have hcard := Nat.card_congr f
    simp only [Nat.card_coe_set_eq,Set.ncard_coe_finset] at hcard
    have hx := congrArg Int.ofNat hcard
    omega
  · let f : (nonsingular A : Set V) ≃ (hermitianNonzero (K := K) (n := k+1) : Set _) :=
      e.subtypeEquiv fun x => by
        simp only [Finset.mem_coe,nonsingular,Finset.mem_filter,Finset.mem_univ,true_and,
          hermitianNonzero,hlevel,h]
        change (x ≠ 0 ∧ N x = 1) ↔ N x ≠ 0
        constructor
        · rintro ⟨_,hx⟩
          exact hx.trans_ne one_ne_zero
        · intro hx
          refine ⟨fun hz => hx ?_,(htwo (N x)).resolve_left hx⟩
          subst x
          simp [N,he0]
    have hcard := Nat.card_congr f
    simp only [Nat.card_coe_set_eq,Set.ncard_coe_finset] at hcard
    have hx := congrArg Int.ofNat hcard
    omega

end OddPlus
end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
