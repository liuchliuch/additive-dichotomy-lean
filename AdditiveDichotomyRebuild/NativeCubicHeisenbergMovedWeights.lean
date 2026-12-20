import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOddOrthogonalWeights

/-! The two nonreal central weights of an ordinary cubic Heisenberg
action each carry at least the cardinality of a full abelian row. -/
namespace AdditiveDichotomyRebuild.NativeCubicHeisenbergMovedWeights

open NativeFiniteFourthMomentOddOrthogonalWeights
open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
open Module

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem conj_ne_of_cube_eq_one {c : ℂ} (hc : c ^ 3 = 1) (hn : c ≠ 1) :
    starRingEnd ℂ c ≠ c := by
  intro h
  have hsum : c ^ 2 + c + 1 = 0 := by
    rcases mul_eq_zero.mp (show (c-1)*(c^2+c+1)=0 by linear_combination hc) with h' | h'
    · exact (hn (sub_eq_zero.mp h')).elim
    · exact h'
  have hreal : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp h
  rw [← hreal] at hsum
  have hsumR : c.re ^ 2 + c.re + 1 = 0 := by exact_mod_cast hsum
  nlinarith [sq_nonneg (c.re + 1/2)]

/-- Cubic nontrivial central weights supply two independent families.
An invariant conjugate-linear equivalence interchanges the two families. -/
theorem cubic_heisenberg_moved_finrank
    {K W H M : Type*} [Field K] [Fintype K] [CharP K 3]
    [AddCommGroup W] [Finite W] [Group H] [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (σ : Representation ℂ H M)
    (Z : Multiplicative K →* H) (X Y : Multiplicative W →* H)
    (b : W → W → K)
    (hb : ∀ ⦃y y'⦄, y ≠ y' → ∀ t : K, ∃ x, b x y - b x y' = t)
    (hXZ : ∀ t x, Commute (Z t) (X x)) (hYZ : ∀ t y, Commute (Z t) (Y y))
    (hYX : ∀ x y, (Y (Multiplicative.ofAdd y))⁻¹ * X (Multiplicative.ofAdd x) *
      Y (Multiplicative.ofAdd y) = Z (Multiplicative.ofAdd (b x y)) * X (Multiplicative.ofAdd x))
    (hZ : σ (Z (Multiplicative.ofAdd 1)) ≠ 1)
    (A : M → M) (hA : Function.Injective A) (hA₀ : A 0 = 0)
    (hAs : ∀ c v, A (c • v) = starRingEnd ℂ c • A v)
    (hAe : ∀ g v, A (σ g v) = σ g (A v)) :
    2 * Nat.card W ≤ finrank ℂ (LinearMap.range (σ (Z (Multiplicative.ofAdd 1)) - 1)) := by
  classical
  let C := Multiplicative K × Multiplicative W
  let ϕ : C →* H :=
    { toFun := fun a => Z a.1 * X a.2
      map_one' := by simp
      map_mul' := by
        intro a a'
        change Z (a.1*a'.1)*X (a.2*a'.2) = (Z a.1*X a.2)*(Z a'.1*X a'.2)
        rw [map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (Z a'.1),
          (hXZ a'.1 a.2).eq,mul_assoc] }
  let c : C := (Multiplicative.ofAdd 1,1)
  have hc : (σ.comp ϕ) c ≠ 1 := by
    change σ (Z (Multiplicative.ofAdd 1) * X 1) ≠ 1
    simpa only [map_one,mul_one] using hZ
  obtain ⟨χ,v,hv,hχ,hweight⟩ := exists_detecting_abelian_weight (σ.comp ϕ) hc
  let χ₀ (t : K) : ℂ := (χ (Multiplicative.ofAdd t,1) : ℂ)
  have hχ₀ (s t : K) : χ₀ (s+t) = χ₀ s * χ₀ t := by
    simpa only [C,χ₀,Prod.mk_mul_mk,← ofAdd_add,one_mul,Units.val_mul]
      using congrArg Units.val
        (χ.map_mul (Multiplicative.ofAdd s,1) (Multiplicative.ofAdd t,1))
  let z := χ₀ 1
  have hz : z ≠ 1 := fun h => hχ (Units.ext h)
  have hzc : z ^ 3 = 1 := by
    have ht : (1:K)+1+1=0 := by
      calc
        (1:K)+1+1 = 3 := by ring
        _ = 0 := CharP.cast_eq_zero K 3
    calc
      z^3 = χ₀ ((1:K)+1+1) := by dsimp only [z]; rw [hχ₀,hχ₀]; ring
      _ = 1 := by rw [ht]; exact congrArg Units.val χ.map_one
  have hzn : starRingEnd ℂ z ≠ z := conj_ne_of_cube_eq_one hzc hz
  have hzs : starRingEnd ℂ z ≠ 1 := fun h =>
    hz (star_injective (h.trans (map_one (starRingEnd ℂ)).symm))
  let F (y : W) := σ (Y (Multiplicative.ofAdd y)) v
  have hF (y : W) : F y ≠ 0 := by
    intro h
    have he := congrArg (σ ((Y (Multiplicative.ofAdd y))⁻¹)) h
    change σ ((Y (Multiplicative.ofAdd y))⁻¹)
      (σ (Y (Multiplicative.ofAdd y)) v) = _ at he
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at he
    exact hv he
  let ℓ (y : W) (a : C) : ℂ := (χ a : ℂ)*χ₀ (b a.2.toAdd y)
  have hFweight (y : W) (a : C) : (σ.comp ϕ) a (F y) = ℓ y a • F y := by
    let Yy := Y (Multiplicative.ofAdd y)
    have hX : X a.2 * Yy = Yy * (Z (Multiplicative.ofAdd (b a.2.toAdd y)) * X a.2) := by
      have he : Yy⁻¹ * X a.2 * Yy =
          Z (Multiplicative.ofAdd (b a.2.toAdd y)) * X a.2 := by
        simpa only [Yy,ofAdd_toAdd] using hYX a.2.toAdd y
      rw [← he]
      group
    have he : ϕ a * Yy = Yy * ϕ (a.1 * Multiplicative.ofAdd (b a.2.toAdd y),a.2) := by
      change (Z a.1*X a.2)*Yy =
        Yy*(Z (a.1*Multiplicative.ofAdd (b a.2.toAdd y))*X a.2)
      rw [mul_assoc,hX,← mul_assoc,(hYZ a.1 _).eq,mul_assoc,map_mul,mul_assoc]
    have hChar : (χ (a.1*Multiplicative.ofAdd (b a.2.toAdd y),a.2) : ℂ) = ℓ y a := by
      have hp : a * (Multiplicative.ofAdd (b a.2.toAdd y),1) =
          (a.1*Multiplicative.ofAdd (b a.2.toAdd y),a.2) :=
        Prod.ext rfl (mul_one _)
      rw [← hp,χ.map_mul,Units.val_mul]
    change σ (ϕ a) (σ Yy v) = _
    rw [← Module.End.mul_apply,← map_mul,he,map_mul,Module.End.mul_apply]
    change σ Yy ((σ.comp ϕ) _ v) = _
    rw [hweight,map_smul,hChar]
  have hFz (y : W) : (σ.comp ϕ) c (F y) = z • F y := by
    change σ (Z (Multiplicative.ofAdd 1)*X 1) (σ (Y (Multiplicative.ofAdd y)) v) = _
    rw [X.map_one,mul_one]
    rw [← Module.End.mul_apply,← map_mul,(hYZ (Multiplicative.ofAdd 1) _).eq,map_mul,Module.End.mul_apply]
    have hvz := hweight c
    change σ (Z (Multiplicative.ofAdd 1)*X 1) v = z • v at hvz
    rw [X.map_one,mul_one] at hvz
    rw [hvz,map_smul]
  have hℓc (y : W) : ℓ y c = z :=
    smul_left_injective ℂ (hF y) ((hFweight y c).symm.trans (hFz y))
  let D := LinearMap.range (σ (Z (Multiplicative.ofAdd 1)) - 1)
  letI : FiniteDimensional ℂ D := by
    dsimp only [D]
    infer_instance
  let space : Bool × W → M := fun j => if j.1 then A (F j.2) else F j.2
  let coeff : Bool × W → C → ℂ := fun j a =>
    if j.1 then starRingEnd ℂ (ℓ j.2 a) else ℓ j.2 a
  have hspace (j : Bool × W) : space j ≠ 0 := by
    rcases j with ⟨_ | _,y⟩
    · exact hF y
    · exact fun h => hF y (hA (h.trans hA₀.symm))
  have heig (j : Bool × W) (a : C) : (σ.comp ϕ) a (space j) = coeff j a • space j := by
    rcases j with ⟨_ | _,y⟩
    · exact hFweight y a
    · change σ (ϕ a) (A (F y)) = starRingEnd ℂ (ℓ y a) • A (F y)
      rw [← hAe,← hAs]
      exact congrArg A (hFweight y a)
  have hℓ : Function.Injective coeff := by
    rintro ⟨i,y⟩ ⟨j,y'⟩ h
    have hij : i = j := by
      have he := congrFun h c
      cases i <;> cases j <;> simp [coeff,hℓc,hzn,Ne.symm hzn] at he ⊢
    subst j
    congr 1
    by_contra hne
    obtain ⟨x,hx⟩ := hb hne (1:K)
    have hP (a : C) : ℓ y a = ℓ y' a := by
      have he := congrFun h a
      cases i
      · exact he
      · exact star_injective he
    have he := hP (1,Multiplicative.ofAdd x)
    have he' : χ₀ (b x y) = χ₀ (b x y') :=
      mul_left_cancel₀ (χ (1,Multiplicative.ofAdd x)).ne_zero he
    have hsum : b x y = 1 + b x y' := by
      linear_combination hx
    rw [hsum,hχ₀] at he'
    exact hz (mul_right_cancel₀ (χ (Multiplicative.ofAdd (b x y'),1)).ne_zero
      (he'.trans (one_mul _).symm))
  have hInd : LinearIndependent ℂ space :=
    linearIndependent_of_eigen (fun a : C => (σ.comp ϕ) a)
      (fun a a' => (Commute.all a a').map (σ.comp ϕ)) coeff hℓ space heig hspace
  have hMem (j : Bool × W) : space j ∈ D := by
    let e := coeff j c
    have he : e ≠ 1 := by
      rcases j with ⟨_ | _,y⟩
      · simpa [e,coeff,hℓc] using hz
      · simpa [e,coeff,hℓc] using hzs
    have hv' := heig j c
    change σ (Z (Multiplicative.ofAdd 1) * X 1) (space j) = e • space j at hv'
    rw [X.map_one,mul_one] at hv'
    refine ⟨(e-1)⁻¹ • space j,?_⟩
    rw [map_smul]
    change (e-1)⁻¹ • (σ (Z (Multiplicative.ofAdd 1)) (space j) - space j) = space j
    have hs : e • space j - space j = (e-1) • space j := by
      rw [sub_smul,one_smul]
    rw [hv',hs,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr he),one_smul]
  have hD : LinearIndependent ℂ (fun j : Bool × W => (⟨space j,hMem j⟩ : D)) :=
    LinearIndependent.of_comp D.subtype hInd
  change 2 * Nat.card W ≤ finrank ℂ D
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
    using (natCard_le_finrank (M := D) hD)

end
end AdditiveDichotomyRebuild.NativeCubicHeisenbergMovedWeights
