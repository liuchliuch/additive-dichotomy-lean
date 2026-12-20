import AdditiveDichotomyRebuild.NativePhysicalV4UnitaryEvenClassicalParameters
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSingerOrder

/-! A single cyclic torus rules out every remaining higher even linear
model, including the non-prime ranks and larger fields at dyadic width. -/
namespace AdditiveDichotomyRebuild.NativePhysicalV4Sector

open Module Matrix QuadraticMap
open NativeBinaryGLCocycle NativeParitySymplecticRefinements NativePauliTransitiveCore
open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.GroupTheory.WeirSylow CFSG.Timmesfeld CFSG.Timmesfeld.Bang
open scoped MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- For a torus element whose order is coprime to the order of the scalar
field units, taking determinant and passing to projective matrices both
preserve the necessary order. -/
private theorem projective_linear_torus_order
    {K : Type} [Field K] [Finite K] [CharP K 2]
    {f n m : ℕ} (hf : 0 < f) (hn : 0 < n) (hK : Nat.card K = 2^f)
    (hm : m ∣ 2^(f*n)-1) (hcop : Nat.Coprime m (2^f-1)) :
    ∃ g : projectiveSL n K, orderOf g = m := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let E := GaloisField 2 (f*n)
  have hfn0 : f*n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hf hn)
  have hE : Nat.card E = 2 ^ (f*n) := GaloisField.card 2 _ hfn0
  have hKdim : finrank (ZMod 2) K = f := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
    change 2 ^ finrank (ZMod 2) K = 2^f
    rw [FiniteField.pow_finrank_eq_natCard,hK]
  obtain ⟨φ⟩ : Nonempty (K →ₐ[ZMod 2] E) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [hKdim,show finrank (ZMod 2) E = f*n from GaloisField.finrank 2 hfn0]
    exact dvd_mul_right _ _
  let _ : Algebra K E := φ.toAlgebra
  let _ : IsScalarTower (ZMod 2) K E := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (φ.commutes x).symm)
  have hEdim : finrank K E = n := by
    have h := Module.finrank_mul_finrank (ZMod 2) K E
    rw [hKdim,show finrank (ZMod 2) E = f*n from GaloisField.finrank 2 hfn0] at h
    exact Nat.eq_of_mul_eq_mul_left hf h
  obtain ⟨t,ht⟩ := exists_units_orderOf_eq (L := E) (show m ∣ Nat.card E-1 from hE ▸ hm)
  let a := DistribMulAction.toModuleAut K E t
  let b := Module.finBasisOfFinrankEq K E hEdim
  let ψ : LinearMap.GeneralLinearGroup K E ≃* GL (Fin n) K :=
    Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMulEquiv
  let c : GL (Fin n) K := ψ ((LinearMap.GeneralLinearGroup.generalLinearEquiv K E).symm a)
  have ho : orderOf c = m := by
    rw [MulEquiv.orderOf_eq,MulEquiv.orderOf_eq,orderOf_toModuleAut,ht]
  let δ := Matrix.GeneralLinearGroup.det c
  have hδN : orderOf δ ∣ m := ho ▸ (orderOf_map_dvd Matrix.GeneralLinearGroup.det c)
  have hδK : orderOf δ ∣ 2^f-1 := by
    simpa only [Nat.card_units,hK] using orderOf_dvd_natCard δ
  have hδ : δ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hδN hδK)
  let C : Matrix.SpecialLinearGroup (Fin n) K := ⟨c.val,congrArg Units.val hδ⟩
  have hC : orderOf C = m := by
    have hi : Function.Injective (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := K)) :=
      fun x y h => Subtype.ext (congrArg Units.val h)
    have hc' : Matrix.SpecialLinearGroup.toGL C = c := Units.ext rfl
    rw [← orderOf_injective _ hi,hc',ho]
  refine ⟨proj n K C,Nat.dvd_antisymm (hC ▸ orderOf_map_dvd (proj n K) C) ?_⟩
  let j := orderOf (proj n K C)
  have hj : C^j ∈ scalars n K := by
    rw [← ker_proj,MonoidHom.mem_ker,map_pow]
    exact pow_orderOf_eq_one _
  let D : scalars n K := ⟨C^j,hj⟩
  have hD : orderOf D = orderOf (C^j) :=
    (orderOf_injective (scalars n K).subtype (scalars n K).subtype_injective D).symm
  have hD₁ : orderOf D ∣ m := by
    rw [hD,← hC]
    exact orderOf_pow_dvd _
  have hD₂ : orderOf D ∣ 2^f-1 := by
    apply (orderOf_dvd_natCard D).trans
    rw [card_scalars_eq_gcd K hn,hK]
    exact Nat.gcd_dvd_right _ _
  have hOne := Nat.eq_one_of_dvd_coprimes hcop hD₁ hD₂
  rw [← hC]
  exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp (hD ▸ hOne))

/-- The full-rank torus in an even linear group of degree at least three
contains commuting primes of both boundary periods. -/
private theorem linear_model_has_dyadic_primitive_pair {S : Type} [Group S]
    {d n f : ℕ} (hd : 16 ≤ d) (hn : 3 ≤ n) (hfn : f*n = 2*d)
    (hM : LieModel S .PSL n 2 f) :
    ∃ r t : ℕ, IsPrimitivePrimeDivisor r (2*d) ∧ IsPrimitivePrimeDivisor t d ∧
      ∃ g : S, orderOf g = r*t := by
  have hf : 0 < f := hM.admissible.2.1
  have hfd : f < d := by
    have hmul := Nat.mul_le_mul_left f hn
    omega
  obtain ⟨r,hr⟩ := exists_isPrimitivePrimeDivisor (k := 2*d) (by omega) (by omega)
  obtain ⟨t,ht⟩ := exists_isPrimitivePrimeDivisor (k := d) (by omega) (by omega)
  have hrt : r ≠ t := by
    rintro rfl
    have he := (primitive_binary_order (by omega : 0 < d) ht).symm.trans
      (primitive_binary_order (by omega : 0 < 2*d) hr)
    omega
  have ht' : t ∣ 2^(2*d)-1 := by
    apply (dvd_two_pow_sub_one_iff (2*d)).mpr
    rw [Nat.mul_comm 2 d,pow_mul,(dvd_two_pow_sub_one_iff d).mp ht.dvd,one_pow]
  have hdiv := ((hr.prime.coprime_iff_not_dvd).mpr fun h =>
    hrt ((Nat.prime_dvd_prime_iff_eq hr.prime ht.prime).mp h)).mul_dvd_of_dvd_of_dvd hr.dvd ht'
  have hc : Nat.Coprime (r*t) (2^f-1) := Nat.Coprime.mul_left
    (hr.prime.coprime_iff_not_dvd.mpr (fun h => hr.2.2 f hf (by omega) h))
    (ht.prime.coprime_iff_not_dvd.mpr (fun h => ht.2.2 f hf hfd h))
  obtain ⟨K,_,_,hK,⟨e⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hM
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card,hK])
  obtain ⟨g,hg⟩ := projective_linear_torus_order hf (by omega) hK
    (show r*t ∣ 2^(f*n)-1 by rwa [hfn]) hc
  exact ⟨r,t,hr,ht,e.symm g,(MulEquiv.orderOf_eq e.symm g).trans hg⟩

/-- The actual binary isometry representation excludes the higher linear
profile, since its full primitive torus has an impossible centralizer. -/
theorem no_even_linear_higher_of_full_dyadic_primitive
    {S : Type} [Group S] [Finite S] {d n f r : ℕ}
    (hd : 16 ≤ d) (hpow : ∃ b : ℕ, d = 2^b) (hn : 3 ≤ n)
    (hM : LieModel S .PSL n 2 f) (hr : IsPrimitivePrimeDivisor r (2*d))
    (hAut : r ∣ Nat.card (MulAut S))
    (ρ : S →* HyperbolicLinear d) (hρ : Function.Injective ρ)
    (hPolar : ∀ g, ρ g ∈ hyperbolicSymplectic d) : False := by
  have hSp := card_dvd_statedSp_of_binary_symplectic_embedding ρ hρ hPolar
  have hfn := (even_linear_dyadic_parameters_of_full_period hd hpow hn hM hr hAut hSp).1
  obtain ⟨p,q,hp,hq,g,hg⟩ := linear_model_has_dyadic_primitive_pair hd hn hfn hM
  let B := polarBilin (hyperbolicForm d)
  let E := LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (HyperbolicSpace d)
  let c := E.symm.toMonoidHom.comp ρ
  have hc : Function.Injective c := E.symm.injective.comp hρ
  have hForm (x y : HyperbolicSpace d) : B ((c g).val x) ((c g).val y) = B x y := by
    change B (ρ g x) (ρ g y) = B x y
    simpa only [B,polarBilin_apply_apply] using hPolar g x y
  have hDim : finrank (ZMod 2) (HyperbolicSpace d) = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  exact binary_symplectic_excludes_primitive_pair (by omega) hDim hp hq B
    (polar_hyperbolicForm_nondegenerate d) (c g) hForm
    ((orderOf_injective c hc g).trans hg)

end
end AdditiveDichotomyRebuild.NativePhysicalV4Sector
