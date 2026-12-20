import AdditiveDichotomyRebuild.NativePauliRankThreeCoreUnitary
import CFSG.ClassicalGroups.UnitaryFlag.GramForm

/-! A literal four-field scalar preserving a binary quadratic form
recovers a nondegenerate Hermitian form with that exact norm. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module QuadraticMap
open CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open CFSG.ClassicalGroups.UnitaryFlag CFSG.ClassicalGroups.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {F V : Type} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
  [AddCommGroup V] [Module F V] [Module (ZMod 2) V] [IsScalarTower (ZMod 2) F V]

private theorem four_field_elements (hF : Nat.card F = 4)
    {ζ : F} (hζ : ζ ≠ 1) (hζ3 : ζ^3 = 1) :
    ∀ c : F, c = 0 ∨ c = 1 ∨ c = ζ ∨ c = ζ^2 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hζ0 : ζ ≠ 0 := by
    intro he
    simp [he] at hζ3
  have hζ₂0 : ζ^2 ≠ 0 := pow_ne_zero _ hζ0
  have hζ₂1 : ζ^2 ≠ 1 := fun he => hζ (by simpa [pow_succ,he] using hζ3)
  have hζ₂ζ : ζ^2 ≠ ζ := by
    intro he
    apply hζ
    have h := mul_left_cancel₀ hζ0 (show ζ*ζ = ζ*1 by simpa [pow_two] using he)
    exact h
  let s : Finset F := {0,1,ζ,ζ^2}
  have hs : s.card = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card,hF]
    simp [s,Ne.symm hζ0,Ne.symm hζ,
      Ne.symm hζ₂0,Ne.symm hζ₂1,Ne.symm hζ₂ζ]
  have hu : s = Finset.univ := Finset.eq_univ_of_card s hs
  intro c
  have h : c ∈ s := hu.symm ▸ Finset.mem_univ c
  simpa [s] using h

/-- The binary form is the Hermitian diagonal when the four-field
nonidentity scalar preserves the original quadratic map. -/
theorem hermitian_form_of_order_three_scalar
    (hF : Nat.card F = 4) (A : QuadraticForm (ZMod 2) V)
    (hA : (polarBilin A).Nondegenerate)
    (ζ : F) (hζ : ζ ≠ 1) (hζ3 : ζ^3 = 1)
    (hζA : ∀ x : V, A (ζ • x) = A x) :
    ∃ B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F,
      B.IsSymm ∧ B.SeparatingLeft ∧
      (∀ x : V, B x x = algebraMap (ZMod 2) F (A x)) ∧
      (∀ x y : V, B x y + sigmaFour F (B x y) =
        algebraMap (ZMod 2) F (polarBilin A x y)) := by
  let i : ZMod 2 →+* F := algebraMap (ZMod 2) F
  let b := polarBilin A
  let σ := sigmaFour F
  have hζ0 : ζ ≠ 0 := by
    intro he
    simp [he] at hζ3
  have hζP : ζ^2+ζ+1 = 0 := (mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by
    linear_combination hζ3)).resolve_left (sub_ne_zero.mpr hζ)
  have hζsum : ζ^2+ζ = 1 := by
    have he := eq_neg_of_add_eq_zero_left hζP
    exact he.trans (CharTwo.neg_eq _)
  have hζ₂ : ζ^2 = 1+ζ := by
    apply (add_right_cancel (b := ζ))
    rw [hζsum,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hζσ : σ ζ = ζ^2 := rfl
  have hiσ (a : ZMod 2) : σ (i a) = i a := by
    fin_cases a <;> simp [i]
  have hm (a : ZMod 2) : i a + i a = 0 := by
    rw [← map_add,show ∀ s : ZMod 2, s+s=0 by decide,map_zero]
  have hbi (x y : V) : b (ζ • x) (ζ • y) = b x y := by
    simp only [b,polarBilin_apply_apply,polar,← smul_add,hζA]
  have hbSym (x y : V) : b x y = b y x := by
    simp only [b,polarBilin_apply_apply,polar_comm]
  have hzAdj (x y : V) : b (ζ • x) y = b x (ζ^2 • y) := by
    have h := hbi x (ζ^2 • y)
    rwa [smul_smul,← pow_succ',hζ3,one_smul] at h
  have hz₂ (x y : V) : b x (ζ^2 • y) = b x y + b x (ζ • y) := by
    rw [hζ₂,add_smul,one_smul,map_add]
  let H (x y : V) : F := i (b x (ζ • y)) + ζ^2 * i (b x y)
  have hSym (x y : V) : H y x = σ (H x y) := by
    dsimp only [H]
    rw [hbSym y (ζ • x),hzAdj,hz₂,hbSym y x,map_add,map_add,map_mul,map_pow,hiσ,hiσ,hζσ]
    have hζ4 : (ζ^2)^2 = ζ := by
      rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,hζ3,one_mul]
    rw [hζ4]
    linear_combination (i (b x y)) * hζP - ζ * hm (b x y)
  have hRightζ (x y : V) : H x (ζ • y) = ζ * H x y := by
    dsimp only [H]
    rw [smul_smul,← pow_two,hz₂,map_add,mul_add]
    have hζmul : ζ*ζ^2 = 1 := by rw [← pow_succ',hζ3]
    rw [← mul_assoc,hζmul,one_mul]
    linear_combination (i (b x (ζ • y))) * hζP - ζ * hm (b x (ζ • y))
  have hRight (c : F) (x y : V) : H x (c • y) = c * H x y := by
    rcases four_field_elements hF hζ hζ3 c with rfl | rfl | rfl | rfl
    · simp [H]
    · simp
    · exact hRightζ x y
    · rw [pow_two,← smul_smul,hRightζ,hRightζ,mul_assoc]
  have hLadd (x y z : V) : H (x+y) z = H x z + H y z := by
    dsimp only [H]
    simp only [map_add,LinearMap.add_apply,mul_add]
    ring
  have hRadd (x y z : V) : H x (y+z) = H x y + H x z := by
    dsimp only [H]
    simp only [smul_add,map_add,mul_add]
    ring
  have hF' : Nat.card F = (2^1)^2 := by simpa using hF
  have hInv := (isUnitaryInvolution_unitaryInvolution hF').invol
  have hLeft (c : F) (x y : V) : H (c • x) y = σ c * H x y := by
    rw [hSym y (c • x),hRight,map_mul,hSym x y,hInv]
  let B : V →ₛₗ[σ.toRingHom] V →ₗ[F] F :=
    { toFun := fun x =>
        { toFun := H x
          map_add' := hRadd x
          map_smul' := fun c y => hRight c x y }
      map_add' := fun x y => LinearMap.ext (hLadd x y)
      map_smul' := fun c x => LinearMap.ext (hLeft c x) }
  have hTrace (x y : V) : H x y + σ (H x y) = i (b x y) := by
    rw [← hSym]
    dsimp only [H]
    rw [hbSym y (ζ • x),hzAdj,hz₂,hbSym y x,map_add]
    have h1 := hm (b x (ζ • y))
    have h2 := hm (b x y)
    linear_combination h1 + ζ^2 * h2
  have hSep : B.SeparatingLeft := by
    intro x hx
    apply hA.1
    intro y
    apply i.injective
    simpa only [show H x y=0 from hx y,map_zero,add_zero] using (hTrace x y).symm
  have hNorm (x : V) : H x x = i (A x) := by
    have hB0 : b x x = 0 := by
      change polarBilin A x x = 0
      rw [polarBilin_apply_apply,polar_self]
      exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) (A x)
    have hzInv' : A (ζ^2 • x) = A x := by rw [pow_two,← smul_smul,hζA,hζA]
    have hsum : ζ^2 • x = x + ζ • x := by rw [hζ₂,add_smul,one_smul]
    rw [hsum,QuadraticMap.map_add A,hζA] at hzInv'
    change A x + A x + b x (ζ • x) = A x at hzInv'
    rw [show A x+A x=0 from (show ∀ s : ZMod 2, s+s=0 by decide) (A x),zero_add] at hzInv'
    simp [H,hB0,hzInv']
  exact ⟨B,⟨fun x y => (hSym x y).symm⟩,hSep,hNorm,hTrace⟩

/-- Every semilinear isometry of the binary polar form transports the
original Hermitian form through its companion automorphism. -/
theorem hermitian_semilinear_covariance_of_binary_trace
    (A : QuadraticForm (ZMod 2) V)
    (B : V →ₛₗ[(sigmaFour F).toRingHom] V →ₗ[F] F)
    (hTrace : ∀ x y : V, B x y + sigmaFour F (B x y) =
      algebraMap (ZMod 2) F (polarBilin A x y))
    (ζ : F) (hz : ζ + sigmaFour F ζ ≠ 0)
    (g : V ≃ₗ[ZMod 2] V) (τ : F ≃+* F)
    (hg : ∀ c : F, ∀ v : V, g (c • v) = τ c • g v)
    (hpolar : ∀ x y : V, polarBilin A (g x) (g y) = polarBilin A x y) :
    ∀ x y : V, B (g x) (g y) = τ (B x y) := by
  let i : ZMod 2 →+* F := algebraMap (ZMod 2) F
  let σ := sigmaFour F
  have hστ (a : F) : σ (τ a) = τ (σ a) := (map_pow τ a 2).symm
  have hτi (a : ZMod 2) : τ (i a) = i a := by
    fin_cases a <;> simp [i]
  intro x y
  have ht (c : F) : c * B (g x) (g y) + σ (c * B (g x) (g y)) =
      c * τ (B x y) + σ (c * τ (B x y)) := by
    obtain ⟨c,rfl⟩ := τ.surjective c
    have hLeft : τ c * B (g x) (g y) = B (g x) (g (c • y)) := by
      rw [hg,map_smul,smul_eq_mul]
    have hRight : τ c * τ (B x y) = τ (B x (c • y)) := by
      rw [map_smul,smul_eq_mul,map_mul]
    rw [hLeft,hRight,hTrace,hστ,← map_add,hTrace,hpolar]
    exact (hτi _).symm
  by_contra hne
  let u := B (g x) (g y) - τ (B x y)
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  let c := ζ * u⁻¹
  have hc : c * u = ζ := by rw [mul_assoc,inv_mul_cancel₀ hu,mul_one]
  have he := ht c
  apply hz
  rw [← hc]
  change c * (B (g x) (g y) - τ (B x y)) +
    σ (c * (B (g x) (g y) - τ (B x y))) = 0
  rw [mul_sub,map_sub]
  linear_combination he

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
