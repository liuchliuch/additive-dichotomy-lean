import AdditiveDichotomyRebuild.NativeFiniteFourthMomentOrthogonalProjectiveWeights

/-! Pull back the actual projective cover to the natural orthogonal
group. Its central kernel is the original one and its pulled-back
representation detects every nonzero Eichler point parameter. -/
namespace AdditiveDichotomyRebuild.NativeOrthogonalProjectiveCoverPullback

open NativeFiniteFourthMomentOddOrthogonalWeights
open NativeFiniteFourthMomentEvenOrthogonalWeights
open NativeFiniteFourthMomentOrthogonalProjectiveWeights
open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V] [Group E]
variable {Q : QuadraticForm K V} (π : E →* ProjElementary Q)

def pullback : Subgroup (E×Gom Q) where
  carrier := {x | π x.1=orthogonalProjectiveProjection Q x.2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change π (x.1*y.1)=orthogonalProjectiveProjection Q (x.2*y.2)
    rw [map_mul,map_mul,show π x.1=_ from hx,show π y.1=_ from hy]
  inv_mem' {x} hx := by
    change π (x.1⁻¹)=orthogonalProjectiveProjection Q (x.2⁻¹)
    rw [map_inv,map_inv,show π x.1=_ from hx]

def first : pullback π →* E :=
  (MonoidHom.fst E (Gom Q)).comp (pullback π).subtype

def geometric : pullback π →* Gom Q :=
  (MonoidHom.snd E (Gom Q)).comp (pullback π).subtype

theorem compatibility (x : pullback π) :
    π (first π x)=orthogonalProjectiveProjection Q (geometric π x) := x.property

theorem geometric_surjective (hπ : Function.Surjective π) :
    Function.Surjective (geometric π) := by
  intro g
  obtain ⟨a,ha⟩ := hπ (orthogonalProjectiveProjection Q g)
  exact ⟨⟨(a,g),ha⟩,rfl⟩

/-- This pullback does not change the central cover kernel. -/
def geometricKernelEquiv : (geometric π).ker ≃* π.ker where
  toFun z := ⟨first π z.val,by
    have h := compatibility π z.val
    rw [show geometric π z.val=1 from z.property,map_one] at h
    exact h⟩
  invFun z := ⟨⟨(z.val,1),by
    change π z.val=orthogonalProjectiveProjection Q 1
    rw [map_one]
    exact z.property⟩,rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show 1=geometric π z.val from (show geometric π z.val=1 from z.property).symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem geometric_kernel_central (hC : π.ker≤Subgroup.center E) :
    (geometric π).ker≤Subgroup.center (pullback π) := by
  intro z hz
  have hz₂ : geometric π z=1 := hz
  have hz₁ : first π z ∈ π.ker := by
    change π (first π z)=1
    rw [compatibility,hz₂,map_one]
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact Subgroup.mem_center_iff.mp (hC hz₁) (first π x)
  · change geometric π x * geometric π z=geometric π z*geometric π x
    rw [hz₂,mul_one,one_mul]

theorem geometric_kernel_coprime {p : ℕ} (hpC : Nat.Coprime p (Nat.card π.ker)) :
    Nat.Coprime p (Nat.card (geometric π).ker) := by
  rwa [Nat.card_congr (geometricKernelEquiv π).toEquiv]

variable {p : ℕ} [Finite K] [CharP K p] [FiniteDimensional K V]

/-- Faithfulness of the original linear image detects the literal
point radical even after the natural pullback. -/
theorem point_lift_detected
    (hπ : Function.Surjective π) (hC : π.ker≤Subgroup.center E)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hpC : Nat.Coprime p (Nat.card π.ker))
    (hQ : (polarBilin Q).Nondegenerate) (P : HypPair Q) {z : P.perp} (hz : z ≠ 0)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (σ : Representation ℂ E M) (hσ : Function.Injective σ) :
    (σ.comp (first π)) (orthogonalPointLift P (geometric π) (geometric_surjective π hπ)
      (geometric_kernel_central π hC) hp (geometric_kernel_coprime π hpC)
      (Multiplicative.ofAdd z)) ≠ 1 := by
  intro h
  let t := orthogonalPointLift P (geometric π) (geometric_surjective π hπ)
    (geometric_kernel_central π hC) hp (geometric_kernel_coprime π hpC)
    (Multiplicative.ofAdd z)
  have ht : first π t=1 := hσ (h.trans σ.map_one.symm)
  have hg : geometric π t=pointRoot P (Multiplicative.ofAdd z) :=
    (orthogonalPointLift_spec P _ (geometric_surjective π hπ)
      (geometric_kernel_central π hC) hp (geometric_kernel_coprime π hpC) z).1
  have he := compatibility π t
  rw [ht,map_one,hg] at he
  have he' : (projectivePointRoot P) (Multiplicative.ofAdd z)=1 := he.symm
  rw [←(projectivePointRoot P).map_one] at he'
  exact hz (congrArg Multiplicative.toAdd (projectivePointRoot_injective hQ P hp hp₂ he'))

/-- The natural pullback can kill a scalar involution, but a lifted
element of exponent an odd prime is still detected. -/
theorem detects_prime_exponent
    (hp : p.Prime) (hp₂ : p ≠ 2) (P : HypPair Q)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (σ : Representation ℂ E M) (hσ : Function.Injective σ) (x : pullback π)
    (hxₚ : x^p=1) (hx : (σ.comp (first π)) x=1) : x=1 := by
  have hfirst : first π x=1 := hσ (hx.trans σ.map_one.symm)
  let y := geometric π x
  have hy : orthogonalProjectiveProjection Q y=1 := by
    have h := compatibility π x
    rwa [hfirst,map_one,eq_comm] at h
  have hZ : y ∈ (scalars K V).subgroupOf (elementaryGroup Q) :=
    (QuotientGroup.eq_one_iff y).mp hy
  have hs : y.val ∈ scalars K V := Subgroup.mem_subgroupOf.mp hZ
  obtain ⟨c,hc⟩ := mem_scalars.mp hs
  have hVal : Q (P.e+P.f)=1 := by
    rw [QuadraticMap.map_add Q,P.Q_e,P.Q_f,P.polar_ef]
    simp
  have hc₂ : c*c=1 := by
    have h := map_of_mem (elementaryGroup_le_orthogonalGroup Q y.property) (P.e+P.f)
    change Q (y.val (P.e+P.f))=Q (P.e+P.f) at h
    rw [hc,hVal,QuadraticMap.map_smul,hVal,smul_eq_mul,mul_one] at h
    exact h
  have hy₂ : y^2=1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change (y.val*y.val) v=v
    rw [LinearEquiv.mul_apply,hc v,map_smul,hc v,smul_smul,hc₂,one_smul]
  have hyp : y^p=1 := by
    rw [show y=geometric π x from rfl,←map_pow,hxₚ,map_one]
  have hOrder := Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp₂))
    (orderOf_dvd_of_pow_eq_one hyp) (orderOf_dvd_of_pow_eq_one hy₂)
  have hy1 : y=1 := orderOf_eq_one_iff.mp hOrder
  exact Subtype.ext (Prod.ext hfirst hy1)

end
end AdditiveDichotomyRebuild.NativeOrthogonalProjectiveCoverPullback
