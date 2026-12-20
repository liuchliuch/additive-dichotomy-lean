import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductCenter
import AdditiveDichotomyRebuild.NativeParitySubdirectCanonical
import AdditiveDichotomyRebuild.NativeParitySubdirectSeparation

/-! Scalar signs in the literal pair of sector representations recover
the original physical block parity ray. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial

open GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativePauliEvenToUnary OneSitePauliAlgebra
open NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySubdirect NativeParityOrthogonalGraph
open NativeBinaryGLCocycle NativeParitySymplecticRefinements QuadraticMap
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance (d : ℕ) : Fact (∀ p : Label d, p * p = 1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

private def sectorScalarMatrix (n : ℕ) (a b : ℂ) : QubitMatrix n :=
  Matrix.diagonal fun x => if weight x % 2 = 0 then a else b

/-- The two scalar actions are on the original physical sectors. -/
def sectorScalarUnit (n : ℕ) (a b : ℂˣ) : AmbientGroup n where
  val := sectorScalarMatrix n a b
  inv := sectorScalarMatrix n a⁻¹ b⁻¹
  val_inv := by
    rw [sectorScalarMatrix,sectorScalarMatrix,Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst y
      by_cases hx : weight x % 2 = 0 <;> simp [hx]
    · simp [h]
  inv_val := by
    rw [sectorScalarMatrix,sectorScalarMatrix,Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst y
      by_cases hx : weight x % 2 = 0 <;> simp [hx]
    · simp [h]

theorem sectorScalarUnit_commute {n : ℕ} (a b : ℂˣ) (U : AmbientGroup n)
    (hU : PreservesPhysicalParity (U : QubitMatrix n)) :
    Commute (sectorScalarUnit n a b) U := by
  apply Units.ext
  change sectorScalarMatrix n a b * (U : QubitMatrix n) =
    (U : QubitMatrix n) * sectorScalarMatrix n a b
  ext y x
  rw [sectorScalarMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : weight y % 2 = weight x % 2
  · rw [h,mul_comm]
  · rw [hU y x h,zero_mul,mul_zero]

/-- Two literal sector restrictions recover the whole physical matrix
when all off-sector entries are zero. -/
theorem eq_sectorScalarUnit_of_restrictions {n : ℕ} (U : AmbientGroup n)
    (hU : PreservesPhysicalParity (U : QubitMatrix n)) (a b : ℂˣ)
    (h0 : tensorZParityRestriction 0 (U : QubitMatrix n) = (a:ℂ) • 1)
    (h1 : tensorZParityRestriction 1 (U : QubitMatrix n) = (b:ℂ) • 1) :
    U = sectorScalarUnit n a b := by
  apply Units.ext
  change (U : QubitMatrix n) = sectorScalarMatrix n a b
  ext y x
  by_cases h : weight y % 2 = weight x % 2
  · by_cases hx : weight x % 2 = 0
    · let y₀ : parityLabels n 0 := ⟨y,h.trans hx⟩
      let x₀ : parityLabels n 0 := ⟨x,hx⟩
      have he := congrArg (fun S : Mat (parityLabels n 0) => S y₀ x₀) h0
      simpa [sectorScalarMatrix,Matrix.diagonal_apply,Matrix.one_apply,
        tensorZParityRestriction,y₀,x₀,Subtype.val_inj,h.trans hx] using he
    · have hx1 : weight x % 2 = 1 := by omega
      have hy0 : weight y % 2 ≠ 0 := fun he => hx (h.symm.trans he)
      let y₁ : parityLabels n 1 := ⟨y,h.trans hx1⟩
      let x₁ : parityLabels n 1 := ⟨x,hx1⟩
      have he := congrArg (fun S : Mat (parityLabels n 1) => S y₁ x₁) h1
      simpa [sectorScalarMatrix,Matrix.diagonal_apply,Matrix.one_apply,
        tensorZParityRestriction,y₁,x₁,Subtype.val_inj,hy0] using he
  · have hyx : y ≠ x := fun hxy => h (hxy ▸ rfl)
    rw [hU y x h]
    simp [sectorScalarMatrix,hyx]

theorem sectorScalarUnit_same (n : ℕ) (a : ℂˣ) :
    sectorScalarUnit n a a = scalarUnit n a := by
  apply Units.ext
  ext y x
  change sectorScalarMatrix n a a y x = ((a : ℂ) • (1 : QubitMatrix n)) y x
  simp [sectorScalarMatrix,Matrix.diagonal_apply,Matrix.one_apply]

theorem sectorScalarUnit_scalar_mul (n : ℕ) (a b c : ℂˣ) :
    scalarUnit n a * sectorScalarUnit n b c = sectorScalarUnit n (a*b) (a*c) := by
  apply Units.ext
  change ((a:ℂ) • (1 : QubitMatrix n)) * sectorScalarMatrix n b c =
    sectorScalarMatrix n (a*b) (a*c)
  rw [smul_mul_assoc,one_mul]
  ext y x
  by_cases h : y = x
  · subst y
    by_cases hx : weight x % 2 = 0 <;> simp [sectorScalarMatrix,hx]
  · simp [sectorScalarMatrix,h]

/-- The physical block parity, kept as an actual matrix unit. -/
abbrev physicalParityUnit (n : ℕ) := sectorScalarUnit n 1 (-1)

theorem physicalParityUnit_val (n : ℕ) :
    (physicalParityUnit n : QubitMatrix n) = tensorPower pauliZ n := by
  ext y x
  by_cases h : y = x
  · subst y
    by_cases hx : weight x % 2 = 0
    · have he := (tensorZ_diag_eq_iff_parity x (0 : Bit)).mpr hx
      simpa [physicalParityUnit,sectorScalarUnit,sectorScalarMatrix,hx] using he.symm
    · have hx' : weight x % 2 = 1 := by omega
      have he := (tensorZ_diag_eq_iff_parity x (1 : Bit)).mpr hx'
      simpa [physicalParityUnit,sectorScalarUnit,sectorScalarMatrix,hx] using he.symm
  · change sectorScalarMatrix n 1 (-1) y x = _
    simp [sectorScalarMatrix,tensorZ_apply,h]

theorem physicalParityUnit_sq (n : ℕ) : physicalParityUnit n ^ 2 = 1 := by
  apply Units.ext
  change sectorScalarMatrix n 1 (-1) ^ 2 = 1
  rw [pow_two,sectorScalarMatrix,Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases h : y = x
  · subst y
    by_cases hx : weight x % 2 = 0 <;> simp [hx]
  · simp [h]

theorem physicalParityRay_order_two (n : ℕ) (hn : 0 < n) :
    orderOf (projectivize n (physicalParityUnit n)) = 2 := by
  apply orderOf_eq_prime
  · rw [← map_pow, physicalParityUnit_sq, map_one]
  · intro he
    obtain ⟨a,ha⟩ := (projectivize_eq_one_iff _).mp he
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    let _ : Nonempty (parityLabels (d+1) 0) := parityLabels_nonempty
    let _ : Nonempty (parityLabels (d+1) 1) := parityLabels_nonempty
    let x := Classical.choice (inferInstance : Nonempty (parityLabels (d+1) 0))
    let y := Classical.choice (inferInstance : Nonempty (parityLabels (d+1) 1))
    have hx := congrArg (fun S : QubitMatrix (d+1) => S x.val x.val) ha
    have hy := congrArg (fun S : QubitMatrix (d+1) => S y.val y.val) ha
    have hxp : weight x.val % 2 = 0 := x.property
    have hyp : weight y.val % 2 = 1 := y.property
    change sectorScalarMatrix (d+1) 1 (-1) x.val x.val = _ at hx
    change sectorScalarMatrix (d+1) 1 (-1) y.val y.val = _ at hy
    simp [sectorScalarMatrix,hxp] at hx
    simp [sectorScalarMatrix,hyp] at hy
    exact (by norm_num : (1 : ℂ) ≠ -1) (hx.trans hy.symm)

/-- Independently varying the two scalar signs gives their relative
product as the exponent of the original parity ray. -/
theorem sectorScalarSigns_projectivize (n : ℕ) (a b : ZMod 2) :
    projectivize n (sectorScalarUnit n ((-1 : ℂˣ)^a.val) ((-1 : ℂˣ)^b.val)) =
      (projectivize n (physicalParityUnit n)) ^ (a+b).val := by
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) b with rfl | rfl
  · simp [sectorScalarUnit_same]
  · simp only [show (0 : ZMod 2).val = 0 from rfl,show (1 : ZMod 2).val = 1 from rfl,pow_zero,pow_one]
    rw [show (0 + 1 : ZMod 2).val = 1 from rfl,pow_one]
  · simp only [show (0 : ZMod 2).val = 0 from rfl,show (1 : ZMod 2).val = 1 from rfl,pow_zero,pow_one]
    rw [show (1 + 0 : ZMod 2).val = 1 from rfl,pow_one,
      ← show scalarUnit n (-1) * physicalParityUnit n = sectorScalarUnit n (-1) 1 by
        simpa using sectorScalarUnit_scalar_mul n (-1) 1 (-1), projectivize_scalar_mul]
  · simp only [show (1 : ZMod 2).val = 1 from rfl,pow_one]
    rw [sectorScalarUnit_same,projectivize_scalarUnit,show (1 + 1 : ZMod 2).val = 0 from rfl,pow_zero]

private theorem commutator_sector_label {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (s : System P ι)
    {U V : MatUnit ι} {p q : P}
    (hU : project U = labelProjective s p) (hV : project V = labelProjective s q) :
    ⁅U,V⁆ = scalarHom (s.pairing q p) := by
  obtain ⟨c,hc⟩ := (project_eq_iff U (s.representative p)).mp hU
  obtain ⟨d,hd⟩ := (project_eq_iff V (s.representative q)).mp hV
  rw [hc,hd,NativeParityPrimeCore.commutator_scalar_mul,commutatorElement_def,
    s.conjugation,mul_inv_cancel_right]

variable {n : ℕ} (G : GateLibrary)
  (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val : QubitMatrix n))

/-- The original relative-scalar kernel centralizes the full physical
block group, even before projectivizing. -/
theorem width_relative_scalar_commute
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)] (x y : widthGroup G n)
    (h0 : project (parityWidthRepresentation G n 0 hParity x) = 1)
    (h1 : project (parityWidthRepresentation G n 1 hParity x) = 1) : Commute x y := by
  rw [← map_one project] at h0 h1
  obtain ⟨a,ha⟩ := (project_eq_iff _ _).mp h0
  obtain ⟨b,hb⟩ := (project_eq_iff _ _).mp h1
  have hx := eq_sectorScalarUnit_of_restrictions x.val (hParity x) a b
    (by rw [show tensorZParityRestriction 0 (x.val : QubitMatrix n) =
        (parityWidthRepresentation G n 0 hParity x).val from rfl,ha,mul_one]; rfl)
    (by rw [show tensorZParityRestriction 1 (x.val : QubitMatrix n) =
        (parityWidthRepresentation G n 1 hParity x).val from rfl,hb,mul_one]; rfl)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [hx]
  exact sectorScalarUnit_commute a b y.val (hParity y)

/-- The two literal commutator signs recover the actual projective parity
power in the original full block, without choosing relative phases. -/
theorem width_commutator_of_sectorPaulis {d : ℕ}
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)]
    (s : System (Label d) (parityLabels n 0)) (t : System (Label d) (parityLabels n 1))
    (x y : widthGroup G n) (p q r u : Label d)
    (hx0 : project (parityWidthRepresentation G n 0 hParity x) = labelProjective s p)
    (hy0 : project (parityWidthRepresentation G n 0 hParity y) = labelProjective s q)
    (hx1 : project (parityWidthRepresentation G n 1 hParity x) = labelProjective t r)
    (hy1 : project (parityWidthRepresentation G n 1 hParity y) = labelProjective t u) :
    projectivize n (⁅x,y⁆ : widthGroup G n).val =
      (projectivize n (physicalParityUnit n)) ^ (binaryValue s q p + binaryValue t u r).val := by
  let a := binaryValue s q p
  let b := binaryValue t u r
  have hx0' : parityWidthRepresentation G n 0 hParity ⁅x,y⁆ = scalarHom (s.pairing q p) := by
    rw [map_commutatorElement]
    exact commutator_sector_label s hx0 hy0
  have hx1' : parityWidthRepresentation G n 1 hParity ⁅x,y⁆ = scalarHom (t.pairing u r) := by
    rw [map_commutatorElement]
    exact commutator_sector_label t hx1 hy1
  have hs : s.pairing q p = (-1 : ℂˣ)^a.val := by
    apply Units.ext
    rw [← sign_binaryValue s q p]
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) a with h | h
    · change sign a = _
      rw [h]
      simp [sign]
    · change sign a = _
      rw [h]
      norm_num [sign,show (1 : ZMod 2).val = 1 from rfl]
  have ht : t.pairing u r = (-1 : ℂˣ)^b.val := by
    apply Units.ext
    rw [← sign_binaryValue t u r]
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) b with h | h
    · change sign b = _
      rw [h]
      simp [sign]
    · change sign b = _
      rw [h]
      norm_num [sign,show (1 : ZMod 2).val = 1 from rfl]
  have he := eq_sectorScalarUnit_of_restrictions (⁅x,y⁆ : widthGroup G n).val
    (hParity ⁅x,y⁆) ((-1 : ℂˣ)^a.val) ((-1 : ℂˣ)^b.val)
    (by rw [← hs]; exact congrArg Units.val hx0')
    (by rw [← ht]; exact congrArg Units.val hx1')
  rw [he,sectorScalarSigns_projectivize]

/-- The pairing of the two actual Pauli frames on the direct sum of
their label spaces. The argument order follows the commutator convention. -/
def pairedBinaryForm {d : ℕ}
    (s : System (Label d) (parityLabels n 0)) (t : System (Label d) (parityLabels n 1))
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)] :
    LinearMap.BilinForm (ZMod 2) (HyperbolicSpace d × HyperbolicSpace d) :=
  let id₀ : HyperbolicSpace d →+ Additive (Label d) :=
    { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let l := (id₀.toZModLinearMap 2).comp
    (LinearMap.fst (ZMod 2) (HyperbolicSpace d) (HyperbolicSpace d))
  let r := (id₀.toZModLinearMap 2).comp
    (LinearMap.snd (ZMod 2) (HyperbolicSpace d) (HyperbolicSpace d))
  (form s).flip.comp l l + (form t).flip.comp r r

theorem pairedBinaryForm_separatingLeft {d : ℕ}
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)]
    (s : System (Label d) (parityLabels n 0)) (t : System (Label d) (parityLabels n 1)) :
    (pairedBinaryForm s t).SeparatingLeft := by
  intro x hx
  have hp : x.1 = 0 := (form_nondegenerate s).2 _ (fun y => by
    have he := hx (y,0)
    change form s y x.1 + form t 0 x.2 = 0 at he
    simpa only [map_zero,LinearMap.zero_apply,add_zero] using he)
  have hm : x.2 = 0 := (form_nondegenerate t).2 _ (fun y => by
    have he := hx (0,y)
    change form s 0 x.1 + form t y x.2 = 0 at he
    simpa only [map_zero,LinearMap.zero_apply,zero_add] using he)
  exact Prod.ext hp hm

/-- Independent sector Pauli labels realize the physical block parity ray
as a commutator inside the original projective width group. -/
theorem physicalParityRay_mem_of_independentPaulis {d : ℕ}
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)]
    (s : System (Label d) (parityLabels n 0)) (t : System (Label d) (parityLabels n 1))
    (hs : ∀ p, labelProjective s p ∈ sectorImage (parityWidthRepresentation G n 0 hParity))
    (ht : ∀ p, labelProjective t p ∈ sectorImage (parityWidthRepresentation G n 1 hParity))
    (hd : 0 < d)
    (hind : Subgroup.prod (pauliImage s (parityWidthRepresentation G n 0 hParity) hs)
        (pauliImage t (parityWidthRepresentation G n 1 hParity) ht) ≤
      jointProjectiveImage (parityWidthRepresentation G n 0 hParity)
        (parityWidthRepresentation G n 1 hParity)) :
    projectivize n (physicalParityUnit n) ∈ projectiveWidthGroup G n := by
  let u := parityWidthRepresentation G n 0 hParity
  let v := parityWidthRepresentation G n 1 hParity
  let i : Fin d := ⟨0,hd⟩
  let q : Label d := Multiplicative.ofAdd (Pi.single i 1,0)
  have hq : q ≠ 1 := by
    intro h
    have he := congrArg (fun z : Label d => z.toAdd.1 i) h
    simp [q] at he
  obtain ⟨p,hpq⟩ := pairing_separates s hq
  have hpq' : binaryValue s q p = 1 := by
    have he : s.pairing q p ≠ 1 := by simpa using hpq
    simp [binaryValue,he]
  have ht' : binaryValue t 1 1 = 0 := by simp [binaryValue]
  have hx : (sectorPauli s u hs p, sectorPauli t v ht 1) ∈ jointProjectiveImage u v :=
    hind ⟨⟨p,rfl⟩,⟨1,rfl⟩⟩
  have hy : (sectorPauli s u hs q, sectorPauli t v ht 1) ∈ jointProjectiveImage u v :=
    hind ⟨⟨q,rfl⟩,⟨1,rfl⟩⟩
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have hx0 : project (u x) = labelProjective s p :=
    congrArg (fun w : sectorImage u × sectorImage v => w.1.val) hx
  have hx1 : project (v x) = labelProjective t 1 :=
    congrArg (fun w : sectorImage u × sectorImage v => w.2.val) hx
  have hy0 : project (u y) = labelProjective s q :=
    congrArg (fun w : sectorImage u × sectorImage v => w.1.val) hy
  have hy1 : project (v y) = labelProjective t 1 :=
    congrArg (fun w : sectorImage u × sectorImage v => w.2.val) hy
  have hc := width_commutator_of_sectorPaulis G hParity s t x y p q 1 1 hx0 hy0 hx1 hy1
  rw [hpq',ht',add_zero,show (1 : ZMod 2).val = 1 from rfl,pow_one] at hc
  exact hc ▸ projectivize_mem_widthGroup (⁅x,y⁆ : widthGroup G n).property

end
end AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial
