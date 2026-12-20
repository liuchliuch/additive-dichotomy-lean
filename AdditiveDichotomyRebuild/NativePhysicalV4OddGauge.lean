import AdditiveDichotomyRebuild.NativePhysicalV4Frame
import AdditiveDichotomyRebuild.NativeParityGlobalSymmetry
import AdditiveDichotomyRebuild.TransverseControlReductionCoordinates

/-! An odd-width physical commutant is exactly the matrix algebra of its even
parity block. The odd parity block is its transported copy under the global flip. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open GateSemantics ProjectiveTower NumberConservingTower NativeParityTranspositionTrace
open NativePauliEvenToUnary TransverseControlReduction PauliSamplingCoordinates Matrix
open OneSitePauliAlgebra (pauliX pauliZ)
open scoped BigOperators Matrix

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem weight_flipAll_add {k : ℕ} (x : Bits k) :
    weight (flipAll x) + weight x = k := by
  have hb (z : Bit) : (flipBit z).val + z.val = 1 := by
    fin_cases z <;> decide
  unfold weight
  rw [← Finset.sum_add_distrib]
  simp [flipAll,hb]

theorem flipAll_parity_odd {k : ℕ} (hk : Odd k) (x : Bits k) :
    weight (flipAll x) % 2 = 1 - weight x % 2 := by
  obtain ⟨d,hd⟩ := hk
  have h := weight_flipAll_add x
  omega

private def flipAllPerm (k : ℕ) : Equiv.Perm (Bits k) :=
  ⟨flipAll,flipAll,flipAll_flipAll,flipAll_flipAll⟩

private theorem unaryX_entry (v u : Bit) :
    pauliX v u = if v = flipBit u then 1 else 0 := by
  fin_cases v <;> fin_cases u <;> simp [pauliX,flipBit]

theorem globalX_eq_flipAllPerm (k : ℕ) :
    globalX k = permutationMatrix (flipAllPerm k) := by
  classical
  ext y x
  change (∏ i : Fin k, pauliX (y i) (x i)) = if y = flipAll x then 1 else 0
  by_cases h : y = flipAll x
  · subst y
    simp [flipAll,unaryX_entry]
  · have hi : ∃ i : Fin k, y i ≠ flipBit (x i) := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hi
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [unaryX_entry,hi])

theorem commutes_globalX_iff_flipAll {k : ℕ} (A : QubitMatrix k) :
    Commute A (globalX k) ↔ ∀ y x, A (flipAll y) (flipAll x) = A y x := by
  rw [globalX_eq_flipAllPerm]
  constructor
  · intro h y x
    have he := congrArg (fun T : QubitMatrix k => T (flipAll y) x) h.eq
    rw [permutationMatrix_right_apply,permutationMatrix_left_apply] at he
    change A (flipAll y) (flipAll x) = A (flipAll (flipAll y)) x at he
    simpa only [flipAll_flipAll] using he
  · intro h
    apply Matrix.ext
    intro y x
    rw [permutationMatrix_right_apply,permutationMatrix_left_apply]
    change A y (flipAll x) = A (flipAll y) x
    simpa only [flipAll_flipAll] using h (flipAll y) x

theorem commutes_globalZ_iff_parity {k : ℕ} (A : QubitMatrix k) :
    Commute A (globalZ k) ↔ PreservesPhysicalParity A :=
  (preservesPhysicalParity_iff_totalZ A).symm

/-- The even-parity label in a two-element orbit of the physical global flip. -/
def evenLogicalLabel {k : ℕ} (hk : Odd k) (x : Bits k) : parityLabels k 0 :=
  if hx : weight x % 2 = 0 then ⟨x,hx⟩
  else ⟨flipAll x,by
    change weight (flipAll x) % 2 = 0
    rw [flipAll_parity_odd hk]
    omega⟩

theorem evenLogicalLabel_of_even {k : ℕ} (hk : Odd k) (x : parityLabels k 0) :
    evenLogicalLabel hk x.val = x := by
  unfold evenLogicalLabel
  rw [dite_eq_left (show weight x.val % 2 = 0 from x.property)]

@[simp] theorem evenLogicalLabel_flipAll {k : ℕ} (hk : Odd k) (x : Bits k) :
    evenLogicalLabel hk (flipAll x) = evenLogicalLabel hk x := by
  have hf := flipAll_parity_odd hk x
  by_cases hx : weight x % 2 = 0
  · have hfx : weight (flipAll x) % 2 ≠ 0 := by omega
    rw [evenLogicalLabel,dite_eq_right hfx,evenLogicalLabel,dite_eq_left hx]
    exact Subtype.ext (flipAll_flipAll x)
  · have hfx : weight (flipAll x) % 2 = 0 := by omega
    rw [evenLogicalLabel,dite_eq_left hfx,evenLogicalLabel,dite_eq_right hx]

/-- Gauge identification separates the parity gauge from the logical block. -/
def oddGaugeEquiv {k : ℕ} (hk : Odd k) : Bits k ≃ Bit × parityLabels k 0 where
  toFun x := (⟨weight x % 2,Nat.mod_lt _ (by decide)⟩,evenLogicalLabel hk x)
  invFun p := if p.1 = 0 then p.2.val else flipAll p.2.val
  left_inv x := by
    change (if (⟨weight x % 2,Nat.mod_lt _ (by decide)⟩ : Bit) = 0 then
      (evenLogicalLabel hk x).val else flipAll (evenLogicalLabel hk x).val) = x
    by_cases hx : weight x % 2 = 0
    · have he : (⟨weight x % 2,Nat.mod_lt _ (by decide)⟩ : Bit) = 0 := Fin.ext hx
      simp [evenLogicalLabel,hx]
    · have he : (⟨weight x % 2,Nat.mod_lt _ (by decide)⟩ : Bit) ≠ 0 :=
        fun h => hx (congrArg Fin.val h)
      simp [he,evenLogicalLabel,hx]
  right_inv := by
    rintro ⟨b,x⟩
    have hx : weight x.val % 2 = 0 := x.property
    fin_cases b
    · apply Prod.ext
      · exact Fin.ext hx
      · exact evenLogicalLabel_of_even hk x
    · change ((⟨weight (flipAll x.val) % 2,Nat.mod_lt _ (by decide)⟩ : Bit),
          evenLogicalLabel hk (flipAll x.val)) = (1,x)
      apply Prod.ext
      · apply Fin.ext
        change weight (flipAll x.val) % 2 = 1
        rw [flipAll_parity_odd hk,hx]
      · rw [evenLogicalLabel_flipAll,evenLogicalLabel_of_even]

/-- The same logical matrix acts on both gauge values, with zero cross-gauge entries. -/
def oddLogicalLift {k : ℕ} (hk : Odd k) (B : Matrix (parityLabels k 0) (parityLabels k 0) ℂ) :
    QubitMatrix k :=
  fun y x => if weight y % 2 = weight x % 2 then B (evenLogicalLabel hk y) (evenLogicalLabel hk x) else 0

def oddLogicalLiftLinear {k : ℕ} (hk : Odd k) :
    Matrix (parityLabels k 0) (parityLabels k 0) ℂ →ₗ[ℂ] QubitMatrix k where
  toFun := oddLogicalLift hk
  map_add' B C := by
    ext y x
    by_cases h : weight y % 2 = weight x % 2 <;> simp [oddLogicalLift,h,Matrix.add_apply]
  map_smul' c B := by
    ext y x
    by_cases h : weight y % 2 = weight x % 2 <;> simp [oddLogicalLift,h,Matrix.smul_apply]

theorem oddLogicalLift_commutes {k : ℕ} (hk : Odd k) (B : Matrix (parityLabels k 0) (parityLabels k 0) ℂ) :
    CommutesWithGlobals (oddLogicalLift hk B) := by
  constructor
  · apply (commutes_globalX_iff_flipAll _).mpr
    intro y x
    have hf : weight (flipAll y) % 2 = weight (flipAll x) % 2 ↔ weight y % 2 = weight x % 2 := by
      rw [flipAll_parity_odd hk,flipAll_parity_odd hk]
      omega
    simp only [oddLogicalLift,hf,evenLogicalLabel_flipAll]
  · apply (commutes_globalZ_iff_parity _).mpr
    intro y x h
    exact ite_eq_right h

@[simp] theorem oddLogicalLift_restriction {k : ℕ} (hk : Odd k)
    (B : Matrix (parityLabels k 0) (parityLabels k 0) ℂ) :
    tensorZParityRestriction 0 (oddLogicalLift hk B) = B := by
  ext y x
  have hy : weight y.val % 2 = 0 := y.property
  have hx : weight x.val % 2 = 0 := x.property
  change oddLogicalLift hk B y.val x.val = B y x
  simp only [oddLogicalLift,hy,hx,ite_true,evenLogicalLabel_of_even]

/-- Every original matrix commuting with both globals is recovered from its
actual even-parity restriction on this same odd block. -/
theorem oddLogicalLift_of_commutes {k : ℕ} (hk : Odd k) {A : QubitMatrix k}
    (hA : CommutesWithGlobals A) : oddLogicalLift hk (tensorZParityRestriction 0 A) = A := by
  ext y x
  by_cases h : weight y % 2 = weight x % 2
  · by_cases hx : weight x % 2 = 0
    · have hy := h.trans hx
      simp [oddLogicalLift,h,evenLogicalLabel,hx,tensorZParityRestriction]
    · have hy : weight y % 2 ≠ 0 := fun he => hx (h.symm.trans he)
      simpa [oddLogicalLift,h,evenLogicalLabel,hy,hx,tensorZParityRestriction] using
        (commutes_globalX_iff_flipAll A).mp hA.1 y x
  · rw [oddLogicalLift,ite_eq_right h, (commutes_globalZ_iff_parity A).mp hA.2 y x h]

theorem oddLogicalLiftLinear_range {k : ℕ} (hk : Odd k) :
    LinearMap.range (oddLogicalLiftLinear hk) = globalCommutingSpace k := by
  apply le_antisymm
  · rintro _ ⟨B,rfl⟩
    exact oddLogicalLift_commutes hk B
  · intro A hA
    exact ⟨tensorZParityRestriction 0 A,oddLogicalLift_of_commutes hk hA⟩

theorem oddLogicalLift_mul {k : ℕ} (hk : Odd k)
    (B C : Matrix (parityLabels k 0) (parityLabels k 0) ℂ) :
    oddLogicalLift hk (B*C) = oddLogicalLift hk B * oddLogicalLift hk C := by
  have hB := oddLogicalLift_commutes hk B
  have hC := oddLogicalLift_commutes hk C
  have hBC := oddLogicalLift_of_commutes hk (hB.mul hC)
  rw [parityRestriction_mul ((commutes_globalZ_iff_parity _).mp hB.2),
    oddLogicalLift_restriction,oddLogicalLift_restriction] at hBC
  exact hBC

theorem oddLogicalLift_one {k : ℕ} (hk : Odd k) : oddLogicalLift hk 1 = 1 := by
  have h := oddLogicalLift_of_commutes hk (CommutesWithGlobals.one (n := k))
  have hres : tensorZParityRestriction 0 (1 : QubitMatrix k) = 1 := by
    classical
    ext y x
    simp [tensorZParityRestriction,Matrix.one_apply,Subtype.val_inj]
  rw [hres] at h
  exact h

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
