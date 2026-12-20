import AdditiveDichotomyRebuild.NumberConservingTower
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyLocalAlgebras
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The block charge spaces in the unary eigenbasis and the exact locality
relations for conjugated charge-preserving matrix units. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open GateSemantics NumberConservingTower
open NativeFiniteTowerCliffordAssemblyLocalAlgebras

noncomputable section

set_option backward.isDefEq.respectTransparency false

def charge {n : ℕ} (x : Bits n) : ℕ := weight x % 3

def PreservesCharge {n : ℕ} (A : QubitMatrix n) : Prop :=
  ∀ y x, charge y ≠ charge x → A y x = 0

def BlockCharge {n : ℕ} (S : Set (Fin n)) (A : QubitMatrix n) : Prop :=
  A ∈ localSpace S ∧ PreservesCharge A

theorem preservesCharge_iff_commutes {n : ℕ} (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (A : QubitMatrix n) :
    PreservesCharge A ↔
      A * Matrix.diagonal (fun x => ω ^ weight x) =
        Matrix.diagonal (fun x => ω ^ weight x) * A := by
  classical
  have hphase (y x : Bits n) : ω ^ weight y = ω ^ weight x ↔ charge y = charge x :=
    by rw [(hω.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq, ← hω.eq_orderOf]; rfl
  constructor
  · intro h
    ext y x
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hq : charge y = charge x
    · rw [(hphase y x).mpr hq, mul_comm]
    · simp [h y x hq]
  · intro h y x hq
    have he := congrFun (congrFun h y) x
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hd : ω ^ weight x - ω ^ weight y ≠ 0 :=
      sub_ne_zero.mpr (fun hxy => hq ((hphase y x).mp hxy.symm))
    apply (mul_eq_zero.mp ?_).resolve_right hd
    rw [mul_sub, he, mul_comm, sub_self]

theorem charge_eq_iff_restrict {n r : ℕ} {p : Placement r n} {x y : Bits n}
    (h : AgreeOff p y x) :
    charge y = charge x ↔ charge (restrict p y) = charge (restrict p x) := by
  classical
  have hs :
      (∑ w : Fin n, if w ∉ Set.range p then (y w).val else 0) =
      ∑ w : Fin n, if w ∉ Set.range p then (x w).val else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    split_ifs with hw
    · rfl
    · rw [h w hw]
  unfold charge
  rw [weight_decomposition p y, weight_decomposition p x, hs]
  exact Nat.ModEq.add_iff_right Nat.ModEq.rfl

theorem preservesCharge_place_iff {n r : ℕ} (p : Placement r n) (A : QubitMatrix r) :
    PreservesCharge (place p A) ↔ PreservesCharge A := by
  classical
  constructor
  · intro h y x hq
    let z := vacuum n
    have hoff : AgreeOff p (fillPlacement p z y) (fillPlacement p z x) :=
      (fillPlacement_agreeOff p z y).trans (fillPlacement_agreeOff p z x).symm
    have hne : charge (fillPlacement p z y) ≠ charge (fillPlacement p z x) := by
      intro he
      have hlocal := (charge_eq_iff_restrict hoff).mp he
      exact hq (by simpa only [restrict_fillPlacement] using hlocal)
    simpa only [place, ite_eq_left hoff, restrict_fillPlacement] using h _ _ hne
  · intro h y x hq
    by_cases hoff : AgreeOff p y x
    · simp only [place, ite_eq_left hoff]
      exact h _ _ (fun he => hq ((charge_eq_iff_restrict hoff).mpr he))
    · simp [place, hoff]

theorem blockCharge_range {n r : ℕ} (p : Placement r n) (A : QubitMatrix n) :
    BlockCharge (Set.range p) A ↔ ∃ U, PreservesCharge U ∧ place p U = A := by
  unfold BlockCharge
  rw [localSpace_range_placement]
  constructor
  · rintro ⟨⟨U, rfl⟩, hU⟩
    exact ⟨U, (preservesCharge_place_iff p U).mp hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨⟨U, rfl⟩, (preservesCharge_place_iff p U).mpr hU⟩

private theorem support_iInter {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n) :
    (⋂ J : {J : Finset (Fin n) // L ⊆ J ∧ J.card = k}, (J.val : Set (Fin n))) =
      (L : Set (Fin n)) := by
  classical
  ext i
  simp only [Set.mem_iInter, Finset.mem_coe]
  constructor
  · intro h
    by_contra hi
    let T := Finset.univ.erase i
    have hLT : L ⊆ T := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun hji => hi (hji ▸ hj), Finset.mem_univ _⟩
    have hT : k ≤ T.card := by
      have hcard : T.card = n-1 := by simp [T, Finset.card_erase_of_mem]
      omega
    obtain ⟨J, hLJ, hJT, hJ⟩ := Finset.exists_subsuperset_card_eq hLT hL hT
    exact (Finset.notMem_erase i Finset.univ) (hJT (h ⟨J, hLJ, hJ⟩))
  · intro hi J
    exact J.property.1 hi

/-- Preservation of every size-\(k\) charge space implies preservation of all
smaller ones, by the exact intersection of their physical placement supports. -/
theorem preserves_smaller {n k : ℕ} {F : QubitMatrix n → QubitMatrix n}
    (hk : k < n)
    (hF : ∀ J : Finset (Fin n), J.card = k → ∀ A,
      BlockCharge (J : Set (Fin n)) A → BlockCharge (J : Set (Fin n)) (F A))
    (L : Finset (Fin n)) (hL : L.card ≤ k) {A : QubitMatrix n}
    (hA : BlockCharge (L : Set (Fin n)) A) :
    BlockCharge (L : Set (Fin n)) (F A) := by
  classical
  have hs := support_iInter L hL hk
  let ι := {J : Finset (Fin n) // L ⊆ J ∧ J.card = k}
  have hJ (J : ι) : BlockCharge (J.val : Set (Fin n)) (F A) :=
    hF J J.property.2 A ⟨localSpace_mono J.property.1 hA.1, hA.2⟩
  have hLuniv : L ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  obtain ⟨J, hLJ, _, hcard⟩ := Finset.exists_subsuperset_card_eq hLuniv hL
    (by simpa using hk.le)
  refine ⟨?_, (hJ ⟨J, hLJ, hcard⟩).2⟩
  rw [← hs, localSpace_iInter, Submodule.mem_iInf]
  exact fun J => (hJ J).1

theorem preservesCharge_single {r : ℕ} {u v : Bits r} (h : charge u = charge v) :
    PreservesCharge (Matrix.single u v (1 : ℂ)) := by
  classical
  intro y x hyx
  exact Matrix.single_apply_of_ne _ _ _ _ _ (by
    rintro ⟨rfl, rfl⟩
    exact hyx h)

def SpectatorRatios {n : ℕ} (f : Bits n → ℂ) : Prop :=
  ∀ r ≤ 3, ∀ (p : Placement r n) (u v : Bits r), charge u = charge v →
    ∀ x y : Bits n,
      f (fillPlacement p x u) / f (fillPlacement p x v) =
        f (fillPlacement p y u) / f (fillPlacement p y v)

theorem unitPhase_star_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  apply (mul_left_cancel₀ hn)
  rw [mul_inv_cancel₀ hn]
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj', hz]
  norm_num

/-- Conjugating a placed matrix unit by a diagonal unitary multiplies the
local matrix entry by the phase ratio of the two full computational strings. -/
theorem diagonal_single_entry {n r : ℕ} (f : Bits n → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (p : Placement r n) (u v : Bits r) (x : Bits n) :
    (Matrix.diagonal f * place p (Matrix.single u v (1 : ℂ)) *
        (Matrix.diagonal f).conjTranspose) (fillPlacement p x u) (fillPlacement p x v) =
      f (fillPlacement p x u) / f (fillPlacement p x v) := by
  classical
  have hoff : AgreeOff p (fillPlacement p x u) (fillPlacement p x v) :=
    (fillPlacement_agreeOff p x u).trans (fillPlacement_agreeOff p x v).symm
  have hstar : (Matrix.diagonal f).conjTranspose = Matrix.diagonal (fun z => star (f z)) := by
    ext y z
    by_cases he : y = z
    · subst z
      simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal, he, Ne.symm he]
  rw [hstar, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [place, ite_eq_left hoff, restrict_fillPlacement, Matrix.single_apply_same, mul_one,
    div_eq_mul_inv, unitPhase_star_eq_inv (hf (fillPlacement p x v))]

theorem spectatorRatios_of_diagonal {n : ℕ} (f : Bits n → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (h : ∀ r ≤ 3, ∀ (p : Placement r n) (A : QubitMatrix n), BlockCharge (Set.range p) A →
      BlockCharge (Set.range p) (Matrix.diagonal f * A * (Matrix.diagonal f).conjTranspose)) :
    SpectatorRatios f := by
  classical
  intro r hr p u v huv x y
  let E : QubitMatrix r := Matrix.single u v 1
  have hE : BlockCharge (Set.range p) (place p E) :=
    (blockCharge_range p _).mpr ⟨E, preservesCharge_single huv, rfl⟩
  obtain ⟨V, _, hV⟩ := (blockCharge_range p _).mp (h r hr p _ hE)
  have entry (z : Bits n) :
      (place p V) (fillPlacement p z u) (fillPlacement p z v) = V u v := by
    have hoff := (fillPlacement_agreeOff p z u).trans (fillPlacement_agreeOff p z v).symm
    simp only [place, ite_eq_left hoff, restrict_fillPlacement]
  rw [← diagonal_single_entry f hf p u v x, ← diagonal_single_entry f hf p u v y,
    ← hV, entry x, entry y]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
