import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover

/-! Involutions of the standard unitary socle have a canonical lift to
the actual perfect layer. This lift is compatible with conjugation,
including conjugation by elements of the ambient almost-simple group. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open NativeResidualAlmostSimple
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem involution_preimage_unique_of_central_odd_kernel
    {E K : Type*} [Group E] [Finite E] [Group K]
    (f : E →* K) (hcen : f.ker ≤ Subgroup.center E)
    (hc : Nat.Coprime 2 (Nat.card f.ker)) {x y : E}
    (hx : x^2 = 1) (hy : y^2 = 1) (hxy : f x = f y) : x = y := by
  let u := x * y⁻¹
  have hu : u ∈ f.ker := by
    change f (x*y⁻¹) = 1
    rw [map_mul,map_inv,hxy,mul_inv_cancel]
  have hcomm : Commute u y := (Subgroup.mem_center_iff.mp (hcen hu) y).symm
  have hxy' : Commute x y := by
    simpa only [u,inv_mul_cancel_right] using hcomm.mul_left (Commute.refl y)
  have hu₂ : u^2 = 1 := by
    change (x*y⁻¹)^2 = 1
    rw [hxy'.inv_right.mul_pow,hx,inv_pow,hy,inv_one,mul_one]
  have huc : orderOf u ∣ Nat.card f.ker := by
    rw [← Subgroup.orderOf_mk u hu]
    exact orderOf_dvd_natCard _
  have horder : orderOf u ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu₂) huc
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder))

theorem existsUnique_involution_preimage_of_central_odd_kernel
    {E K : Type*} [Group E] [Finite E] [Group K]
    (f : E →* K) (hf : Function.Surjective f) (hcen : f.ker ≤ Subgroup.center E)
    (hc : Nat.Coprime 2 (Nat.card f.ker)) (q : K) (hq : q^2 = 1) :
    ∃! x : E, f x = q ∧ x^2 = 1 := by
  obtain ⟨y, hy⟩ := hf q
  have hy₂ : y^2 ∈ f.ker := by
    change f (y^2) = 1
    rw [map_pow,hy,hq]
  let C := Nat.card f.ker
  have hpow : (y^2)^C = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.mp (by
      rw [← Subgroup.orderOf_mk (y^2) hy₂]
      exact orderOf_dvd_natCard _)
  have hsq : (y^C)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hpow]
  have hqC : q^C = q := by
    obtain ⟨t,ht⟩ := Nat.coprime_two_left.mp hc
    rw [show C = 2*t+1 from ht,pow_succ,pow_mul,hq,one_pow,one_mul]
  have hproj : f (y^C) = q := by rw [map_pow,hy,hqC]
  refine ⟨y^C, ⟨hproj,hsq⟩,fun x hx => ?_⟩
  exact involution_preimage_unique_of_central_odd_kernel f hcen hc hx.2 hsq (hx.1.trans hproj.symm)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
