import AdditiveDichotomyRebuild.NativePauliTransitiveCoreEvenLinear
import CFSG.GroupTheory.WeirSylow.FieldTorus
import Mathlib.FieldTheory.Finite.GaloisField

/-! The actual residual model PSL_d(4) contains a single prime-pair
torus element with a primitive prime from each binary factor. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module Matrix CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.GroupTheory.WeirSylow CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open scoped MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A field-four torus on a subblock supplies every order prime to
three dividing its multiplicative group, even in the projective quotient. -/
theorem exists_order_in_projectiveSL_four_of_torus {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 4) {d m n : ℕ} (hd : 0 < d) (hdm : d ≤ m)
    (hn : n ∣ 2^(2*d)-1) (hc : Nat.Coprime n 3) :
    ∃ g : projectiveSL m K, orderOf g = n := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let E := GaloisField 2 (2*d)
  have hE : Nat.card E = 2 ^ (2*d) := GaloisField.card 2 _ (by omega)
  have hKdim : finrank (ZMod 2) K = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
    change (2:ℕ) ^ finrank (ZMod 2) K = 2 ^ 2
    rw [FiniteField.pow_finrank_eq_natCard,hK]
  obtain ⟨φ⟩ : Nonempty (K →ₐ[ZMod 2] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hKdim,show finrank (ZMod 2) E = 2*d from GaloisField.finrank 2 (by omega)]
    exact dvd_mul_right _ _
  let _ : Algebra K E := φ.toAlgebra
  let _ : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (φ.commutes x).symm)
  have hEdim : finrank K E = d := by
    have h := Module.finrank_mul_finrank (ZMod 2) K E
    rw [hKdim, show finrank (ZMod 2) E = 2*d from GaloisField.finrank 2 (by omega)] at h
    omega
  obtain ⟨t,ht⟩ := exists_units_orderOf_eq (L := E) (show n ∣ Nat.card E - 1 from hE ▸ hn)
  let W := E × (Fin (m-d) → K)
  let θ : Eˣ →* (W ≃ₗ[K] W) :=
    { toFun := fun t => (DistribMulAction.toModuleAut K E t).prodCongr (LinearEquiv.refl K _)
      map_one' := by ext w <;> simp
      map_mul' t u := by
        ext w <;> simp [mul_smul] }
  have hθ : Function.Injective θ := by
    intro x y h
    apply Units.ext
    have he := congrArg (fun f : W ≃ₗ[K] W => (f (1,0)).1) h
    change (x : E) * 1 = (y : E) * 1 at he
    simpa only [mul_one] using he
  have hw : finrank K W = m := by
    rw [Module.finrank_prod,hEdim]
    have h : finrank K (Fin (m-d) → K) = m-d := by simp
    rw [h]
    omega
  let b := Module.finBasisOfFinrankEq K W hw
  let ψ : LinearMap.GeneralLinearGroup K W ≃* GL (Fin m) K :=
    Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMulEquiv
  let c : GL (Fin m) K := ψ ((LinearMap.GeneralLinearGroup.generalLinearEquiv K W).symm (θ t))
  have ho : orderOf c = n := by
    rw [MulEquiv.orderOf_eq,MulEquiv.orderOf_eq,orderOf_injective θ hθ,ht]
  let δ := Matrix.GeneralLinearGroup.det c
  have hδN : orderOf δ ∣ n := ho ▸ (orderOf_map_dvd Matrix.GeneralLinearGroup.det c)
  have hδ3 : orderOf δ ∣ 3 := by
    simpa only [Nat.card_units,hK] using orderOf_dvd_natCard δ
  have hδ : δ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    (show orderOf δ ∣ 1 from hc.gcd_eq_one ▸ Nat.dvd_gcd hδN hδ3))
  let C : Matrix.SpecialLinearGroup (Fin m) K := ⟨c.val,congrArg Units.val hδ⟩
  have hC : orderOf C = n := by
    have hi : Function.Injective (Matrix.SpecialLinearGroup.toGL (n := Fin m) (R := K)) :=
      fun x y h => Subtype.ext (congrArg Units.val h)
    have hc' : Matrix.SpecialLinearGroup.toGL C = c := Units.ext rfl
    rw [← orderOf_injective _ hi, hc', ho]
  let p := proj m K
  let j := orderOf (p C)
  have hpow : p (C^j) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one _
  have hKer : C^j ∈ scalars m K := by
    rw [← ker_proj]
    exact hpow
  let z : scalars m K := ⟨C^j,hKer⟩
  have h3 : orderOf (C^j) ∣ 3 := by
    have hz := orderOf_dvd_natCard z
    rw [← Subgroup.orderOf_coe, card_scalars_eq_gcd K (by omega),hK] at hz
    exact hz.trans (Nat.gcd_dvd_right _ _)
  have hn' : orderOf (C^j) ∣ n := hC ▸ orderOf_pow_dvd (x := C) j
  have hOne : C^j = 1 := orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hn' h3))
  have hl : n ∣ j := hC ▸ orderOf_dvd_of_pow_eq_one hOne
  have hr : j ∣ n := hC ▸ orderOf_map_dvd p C
  exact ⟨p C,Nat.dvd_antisymm hr hl⟩

theorem exists_order_in_projectiveSL_four {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 4) {d n : ℕ} (hd : d.Prime) (hd' : 3 < d)
    (hn : n ∣ 2^(2*d)-1) (hc : Nat.Coprime n 3) :
    ∃ g : projectiveSL d K, orderOf g = n := by
  exact exists_order_in_projectiveSL_four_of_torus hK (by omega) le_rfl hn hc

/-- A residual PSL group over four elements has commuting primes of
binary periods d and 2d in the same cyclic torus. -/
theorem exists_primitive_pair_order_of_linear_four {T : Type} [Group T] {d : ℕ}
    (hd : d.Prime) (hd' : 3 < d) (hT : LieModel T .PSL d 2 2) :
    ∃ r s : ℕ, IsPrimitivePrimeDivisor r (2*d) ∧ IsPrimitivePrimeDivisor s d ∧
      ∃ g : T, orderOf g = r*s := by
  have hd6 : d ≠ 6 := fun h => by subst d; exact (by decide : ¬Nat.Prime 6) hd
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  obtain ⟨s,hs⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) hd6
  have hrs : r ≠ s := by
    rintro rfl
    have h := (primitive_binary_order (by omega : 0 < d) hs).symm.trans
      (primitive_binary_order (by omega : 0 < 2*d) hr)
    omega
  have hs' : s ∣ 2^(2*d)-1 := by
    apply (dvd_two_pow_sub_one_iff (2*d)).mpr
    rw [Nat.mul_comm 2 d,pow_mul,(dvd_two_pow_sub_one_iff d).mp hs.2.1,one_pow]
  have hdiv := ((hr.prime.coprime_iff_not_dvd).mpr fun h =>
    hrs ((Nat.prime_dvd_prime_iff_eq hr.prime hs.prime).mp h)).mul_dvd_of_dvd_of_dvd hr.2.1 hs'
  have hr3 : r ≠ 3 := fun h => hr.2.2 2 (by omega) (by omega)
    (h.symm ▸ (by decide : 3 ∣ 2^2-1))
  have hs3 : s ≠ 3 := fun h => hs.2.2 2 (by omega) (by omega)
    (h.symm ▸ (by decide : 3 ∣ 2^2-1))
  have hc : Nat.Coprime (r*s) 3 := Nat.Coprime.mul_left
    ((hr.prime.coprime_iff_not_dvd.mpr fun h =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr.prime Nat.prime_three).mp h)))
    ((hs.prime.coprime_iff_not_dvd.mpr fun h =>
      hs3 ((Nat.prime_dvd_prime_iff_eq hs.prime Nat.prime_three).mp h)))
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hT
  have hK' : Nat.card K = 4 := hK
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card,hK])
  obtain ⟨g,hg⟩ := exists_order_in_projectiveSL_four hK' hd hd' hdiv hc
  exact ⟨r,s,hr,hs,e.symm g,(MulEquiv.orderOf_eq e.symm g).trans hg⟩

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
