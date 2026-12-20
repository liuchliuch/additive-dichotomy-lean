import CFSG.RankThree.PartOne.KC.CommonEigenbasis
import CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Literal additive-root weights and the full root average in a
cross-characteristic representation. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K I H V : Type*} [Field K] [Finite K] [Group H]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem additiveChar_scale_injective (χ : AddChar K ℂ) (hχ : χ 1≠1) :
    Function.Injective χ.mulShift := by
  intro a b h
  by_contra hab
  let t := (a-b)⁻¹
  have ht : a*t=1+b*t := by
    have he : (a-b)*t=1 := mul_inv_cancel₀ (sub_ne_zero.mpr hab)
    rw [sub_mul] at he
    linear_combination he
  have he := DFunLike.congr_fun h t
  change χ (a*t)=χ (b*t) at he
  rw [ht,χ.map_add_eq_mul] at he
  exact hχ (mul_right_cancel₀ (χ.val_isUnit _).ne_zero
    (he.trans (one_mul _).symm))

private theorem additiveChar_scale_surjective (χ : AddChar K ℂ) (hχ : χ 1≠1) :
    Function.Surjective χ.mulShift := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨additiveChar_scale_injective χ hχ,(AddChar.card_eq (α:=K)).symm⟩).2

private theorem additiveParameter_pow_char {p : ℕ} [CharP K p] (t : K) :
    (Multiplicative.ofAdd t : Multiplicative K)^p=1 := by
  apply Multiplicative.toAdd.injective
  change p • t=0
  rw [nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]

private theorem exists_common_root_weight [Finite I]
    {p : ℕ} [CharP K p] (hp : p.Prime) (R : I → Multiplicative K →* H)
    (hR : ∀ i j a b, Commute (R i (Multiplicative.ofAdd a)) (R j (Multiplicative.ofAdd b)))
    (σ : H →* Module.End ℂ V) (i₀ : I) (hn : σ (R i₀ (Multiplicative.ofAdd (1:K)))≠1) :
    ∃ v : V, v≠0 ∧ ∃ μ : I→AddChar K ℂ, μ i₀ 1≠1 ∧
      ∀ i t, σ (R i (Multiplicative.ofAdd t)) v=μ i t • v := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let A (x : I×K) := σ (R x.1 (Multiplicative.ofAdd x.2))
  have hComm (x y : I×K) : Commute (A x) (A y) := (hR _ _ _ _).map σ
  have hPow (x : I×K) : (A x)^p=1 := by
    simp only [A,←map_pow,additiveParameter_pow_char,map_one]
  obtain ⟨B,eigenvalue,hEigen⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp p hp.ne_zero) A hComm hPow
  obtain ⟨j,hj⟩ : ∃ j, eigenvalue (i₀,1) j≠1 := by
    by_contra! h
    apply hn
    apply B.ext
    intro j
    change A (i₀,1) (B j)=_
    rw [hEigen,h j,one_smul,Module.End.one_apply]
  let v := B j
  have hv : v≠0 := B.ne_zero j
  let μ (i : I) : AddChar K ℂ :=
    ⟨fun t => eigenvalue (i,t) j,by
      apply smul_left_injective ℂ hv
      have h := hEigen (i,(0:K)) j
      change σ (R i 1) v = eigenvalue (i,0) j • v at h
      rw [map_one,map_one,Module.End.one_apply] at h
      exact h.symm.trans (one_smul ℂ _).symm,
    fun s t => by
      apply smul_left_injective ℂ hv
      have h := hEigen (i,s+t) j
      change σ (R i (Multiplicative.ofAdd s*Multiplicative.ofAdd t)) v =
        eigenvalue (i,s+t) j • v at h
      rw [map_mul,map_mul,Module.End.mul_apply,hEigen (i,t) j,map_smul,hEigen (i,s) j,
        smul_smul,mul_comm] at h
      exact h.symm⟩
  exact ⟨v,hv,μ,hj,fun i t => hEigen (i,t) j⟩

private theorem apply_group_operator_ne_zero
    (σ : H →* Module.End ℂ V) (g : H) {v : V} (hv : v≠0) : σ g v≠0 := by
  intro h
  apply hv
  have he := congrArg (σ g⁻¹) h
  change (σ g⁻¹*σ g) v=σ g⁻¹ 0 at he
  rwa [←map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at he

private theorem eigen_of_conjugating_root
    (σ : H →* Module.End ℂ V) {g a b : H} {v : V} {c : ℂ}
    (h : g*a*g⁻¹=b) (hv : σ b v=c • v) :
    σ a (σ g⁻¹ v)=c • σ g⁻¹ v := by
  have he : a*g⁻¹=g⁻¹*b := by rw [←h]; group
  change (σ a*σ g⁻¹) v=_
  rw [←map_mul,he,map_mul,Module.End.mul_apply,hv,map_smul]

/-- The distinct middle weights and the nonzero central characters
force at least |K|^|I|(|K|−1) ordinary dimensions. -/
theorem degree_lower_of_contact_weights [Finite I]
    {p : ℕ} [CharP K p] (hp : p.Prime) (R : Option I → Multiplicative K →* H)
    (hR : ∀ i j a b, Commute (R i (Multiplicative.ofAdd a)) (R j (Multiplicative.ofAdd b)))
    (T : Kˣ×(I→K) → H) (scale : Kˣ→I→K)
    (hCenter : ∀ s t, T s*R none (Multiplicative.ofAdd t)*(T s)⁻¹ =
      R none (Multiplicative.ofAdd ((s.1:K)*t)))
    (hMiddle : ∀ s i t, T s*R (some i) (Multiplicative.ofAdd t)*(T s)⁻¹ =
      R (some i) (Multiplicative.ofAdd (scale s.1 i*t)) *
        R none (Multiplicative.ofAdd ((s.1:K)*(s.2 i*t))))
    (σ : H →* Module.End ℂ V) (hn : σ (R none (Multiplicative.ofAdd (1:K)))≠1) :
    (Nat.card K)^(Nat.card I)*(Nat.card K-1) ≤ finrank ℂ V := by
  classical
  obtain ⟨v,hv,μ,hμ,hV⟩ := exists_common_root_weight hp R hR σ none hn
  let Λ (s : Kˣ×(I→K)) (x : Option I×K) :=
    match x.1 with
    | none => μ none ((s.1:K)*x.2)
    | some i => μ (some i) (scale s.1 i*x.2)*μ none ((s.1:K)*(s.2 i*x.2))
  have hχ := additiveChar_scale_injective (μ none) hμ
  have hΛ : Function.Injective Λ := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a=b := by
      apply Units.ext
      apply hχ
      ext t
      exact congrFun h (none,t)
    subst b
    apply congrArg (fun z : I → K => (a,z))
    funext i
    apply mul_left_cancel₀ a.ne_zero
    apply hχ
    ext t
    have he := congrFun h (some i,t)
    change μ (some i) (scale a i*t)*μ none ((a:K)*(x i*t)) =
      μ (some i) (scale a i*t)*μ none ((a:K)*(y i*t)) at he
    simpa only [AddChar.mulShift_apply,mul_assoc] using
      mul_left_cancel₀ ((μ (some i)).val_isUnit _).ne_zero he
  let B (x : Option I×K) := σ (R x.1 (Multiplicative.ofAdd x.2))
  let w (s : Kˣ×(I→K)) := σ (T s)⁻¹ v
  have hw (s : Kˣ×(I→K)) (x : Option I×K) : B x (w s)=Λ s x • w s := by
    rcases x with ⟨i,t⟩
    cases i with
    | none => exact eigen_of_conjugating_root σ (hCenter s t) (hV _ _)
    | some i =>
      apply eigen_of_conjugating_root σ (hMiddle s i t)
      rw [map_mul,Module.End.mul_apply,hV none,map_smul,hV (some i),smul_smul,mul_comm]
  have hD := natCard_le_finrank
    (linearIndependent_of_eigen B (fun _ _ => (hR _ _ _ _).map σ) Λ hΛ w hw
      (fun s => apply_group_operator_ne_zero σ _ hv))
  simpa only [Nat.card_prod,Nat.card_units,Nat.card_fun,mul_comm] using hD

/-- The literal root average is nonzero when a second commuting root
can shear its parameters, and the second root acts nontrivially. -/
theorem root_average_ne_zero_of_shear
    {p : ℕ} [CharP K p] (hp : p.Prime) [Fintype K]
    (A Z : Multiplicative K →* H)
    (hComm : ∀ a b, Commute (A (Multiplicative.ofAdd a)) (Z (Multiplicative.ofAdd b)))
    (T : K→H) (hT : ∀ s t, T s*Z (Multiplicative.ofAdd t)*(T s)⁻¹ =
      Z (Multiplicative.ofAdd t)*A (Multiplicative.ofAdd (s*t)))
    (σ : H →* Module.End ℂ V) (hn : σ (A (Multiplicative.ofAdd (1:K)))≠1) :
    (∑ t : K, σ (Z (Multiplicative.ofAdd t)))≠0 := by
  classical
  let R (i : Bool) := if i then A else Z
  have hR (i j : Bool) (a b : K) :
      Commute (R i (Multiplicative.ofAdd a)) (R j (Multiplicative.ofAdd b)) := by
    cases i <;> cases j
    · exact ((Commute.all (Multiplicative.ofAdd a : Multiplicative K) (Multiplicative.ofAdd b)).map Z)
    · exact (hComm b a).symm
    · exact hComm a b
    · exact ((Commute.all (Multiplicative.ofAdd a : Multiplicative K) (Multiplicative.ofAdd b)).map A)
  obtain ⟨v,hv,μ,hμ,hV⟩ := exists_common_root_weight hp R hR σ true hn
  obtain ⟨s,hs⟩ := additiveChar_scale_surjective (μ true) hμ (μ false)⁻¹
  let w := σ (T s)⁻¹ v
  have hw : w≠0 := apply_group_operator_ne_zero σ _ hv
  have hFix (t : K) : σ (Z (Multiplicative.ofAdd t)) w=w := by
    have hχ : μ true (s*t)=(μ false t)⁻¹ := DFunLike.congr_fun hs t |>.trans (AddChar.inv_apply' _ _)
    have hμ₁ : σ (A (Multiplicative.ofAdd (s*t))) v=μ true (s*t) • v := hV true _
    have hμ₀ : σ (Z (Multiplicative.ofAdd t)) v=μ false t • v := hV false _
    have hz : σ (Z (Multiplicative.ofAdd t)*A (Multiplicative.ofAdd (s*t))) v=(1:ℂ) • v := by
      rw [map_mul,Module.End.mul_apply,hμ₁,map_smul,hμ₀,smul_smul,hχ,
        inv_mul_cancel₀ ((μ false).val_isUnit _).ne_zero]
    exact (eigen_of_conjugating_root σ (hT s t) hz).trans (one_smul ℂ _)
  intro h
  have he := DFunLike.congr_fun h w
  simp only [LinearMap.sum_apply,hFix,Finset.sum_const,Finset.card_univ,LinearMap.zero_apply] at he
  have hd : (Fintype.card K:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heC : (Fintype.card K : ℂ) • w = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using he
  exact hw ((smul_eq_zero.mp heC).resolve_left hd)

/-- A nonzero average of a nontrivially represented additive root
subgroup cannot be scalar in the original ordinary representation. -/
theorem root_average_ne_scalar
    [Fintype K] (Z : Multiplicative K →* H) (σ : H →* Module.End ℂ V)
    (hAve : (∑ t : K, σ (Z (Multiplicative.ofAdd t)))≠0)
    (hn : σ (Z (Multiplicative.ofAdd (1:K)))≠1) (c : ℂ) :
    (∑ t : K, σ (Z (Multiplicative.ofAdd t)))≠c • 1 := by
  classical
  let E : Module.End ℂ V := ∑ t : K, σ (Z (Multiplicative.ofAdd t))
  let A := σ (Z (Multiplicative.ofAdd (1:K)))
  have hEA : E*A=E := by
    change (∑ t : K, σ (Z (Multiplicative.ofAdd t)))*A=_
    rw [Finset.sum_mul]
    have h (t : K) : σ (Z (Multiplicative.ofAdd t))*A =
        σ (Z (Multiplicative.ofAdd (t+1))) := by rw [←map_mul,←map_mul]; rfl
    simp only [h]
    exact Equiv.sum_comp (Equiv.addRight (1:K))
      (fun t : K => σ (Z (Multiplicative.ofAdd t)))
  intro he
  have hc : c≠0 := fun hz => hAve (by simpa [hz] using he)
  change E=c • 1 at he
  rw [he,smul_mul_assoc,one_mul] at hEA
  exact hn (smul_right_injective (Module.End ℂ V) hc hEA)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

