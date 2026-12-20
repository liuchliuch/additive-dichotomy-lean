import AdditiveDichotomyRebuild.NativePauliRankThreeCorePrimeConjugationKernel
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreScalarHermitian
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreScalarTransvection
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreScalarSUGeneration
import CFSG.LocalAnalysis.ComponentInitial.FieldUnitaryHermitian

/-! A nontrivial centralizer of the actual irreducible simple label
core supplies the Hermitian structure directly on the physical labels. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation QuadraticMap
open GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeParitySubdirect NativePauliEvenToUnary
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliTransitiveCore (extension_degree_dvd_two_of_rank_two)
open CFSG.QuasithinUnique.Setup.Offender CFSG.LocalAnalysis.ComponentInitial
open CFSG.ClassicalGroups.Unitary

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The actual rank-two wire involution, rank-three moment action and a
nontrivial conjugation kernel force the natural four-field unitary core. -/
theorem natural_unitary_core_of_nontrivial_conjugation_kernel
    {d : ℕ} (hd : 4 ≤ d)
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace d)) (hA : (polarBilin A).Nondegenerate)
    (Q : Subgroup (HyperbolicLinear d)) (hO : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hT : ∀ x y : HyperbolicSpace d, x ≠ 0 → y ≠ 0 → A x = A y → ∃ q : Q, q.val x = y)
    (g : Q) (hgs : g^2 = 1)
    (hgRank : finrank (ZMod 2) (g.val.toLinearMap - LinearMap.id).range = 2)
    (N : Subgroup Q) [N.Normal]
    (hI : Representation.IsIrreducible ((labelRepresentation Q).comp N.subtype))
    (hnot : ¬ Function.Injective (MulAut.conjNormal (H := N))) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2),
      Nat.card F = 4 ∧ NaturalUnitaryCore F d Q := by
  classical
  let C := (MulAut.conjNormal : Q →* MulAut N).ker
  let V := HyperbolicSpace d
  have hV : finrank (ZMod 2) V = 2*d := by
    change finrank (ZMod 2) (HyperbolicSpace d) = _
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let H := N.map Q.subtype
  have hHQ : H ≤ Q := Subgroup.map_subtype_le _
  have hHN : (H.subgroupOf Q).Normal := by
    change ((N.map Q.subtype).comap Q.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective Q.subtype_injective]
    infer_instance
  have hNorm := (Subgroup.normal_subgroupOf_iff_le_normalizer hHQ).mp hHN
  let ρ := (labelRepresentation Q).comp N.subtype
  let : IsIrreducible ρ := hI
  have hIrr : IsIrrAct H := by
    intro W hW
    let S : Subrepresentation ρ := ⟨W,fun n _ hv =>
      hW n.val.val ⟨n.val,n.property,rfl⟩ _ hv⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  obtain ⟨F,_,_,_,_,_,hComm,hFDim,_,hSemi⟩ := finite_irreducible_endomorphism_field_core H hIrr
  let : FiniteDimensional F V := hFDim
  let : FiniteDimensional (ZMod 2) F := Module.Finite.of_finite
  obtain ⟨σ,hσ⟩ := hSemi g.val (hNorm g.property)
  have hInv : Function.Involutive g.val := by
    intro v
    have h := congrArg (fun x : Q => x.val v) hgs
    rw [pow_two] at h
    exact h
  obtain ⟨hσ1,hD⟩ :=
    extension_degree_dvd_two_of_rank_two g.val hInv σ.toRingEquiv hσ (by omega) hV hgRank
  let : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hscalar (z : C) : ∃ a : F, ∀ v : V, z.val.val v = a • v := by
    apply (hComm z.val.val.toLinearMap).mp
    rintro _ ⟨n,hn,rfl⟩ v
    have he := congrArg (fun m : MulAut N => ((m ⟨n,hn⟩ : N) : Q))
      (show MulAut.conjNormal z.val = 1 from z.property)
    rw [MulAut.conjNormal_apply] at he
    change z.val * n * z.val⁻¹ = n at he
    exact congrArg (fun x : Q => x.val v) (mul_inv_eq_iff_eq_mul.mp he)
  let a (z : C) : F := (hscalar z).choose
  have ha (z : C) (v : V) : z.val.val v = a z • v := (hscalar z).choose_spec v
  obtain ⟨v₀,hv₀⟩ := exists_ne (0 : V)
  let ϕ : C →* F :=
    { toFun := a
      map_one' := (smul_left_injective F hv₀) (by
        change a 1 • v₀ = (1:F) • v₀
        rw [← ha,one_smul]
        rfl)
      map_mul' x y := (smul_left_injective F hv₀) (by
        change a (x*y) • v₀ = (a x*a y) • v₀
        calc
          _ = (x*y).val.val v₀ := (ha _ _).symm
          _ = x.val.val (y.val.val v₀) := rfl
          _ = a x • (y.val.val v₀) := ha _ _
          _ = _ := by rw [ha y,mul_smul]) }
  have hϕ : Function.Injective ϕ := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change a x = a y at h
    rw [ha,ha,h]
  have hunit : Function.Injective ϕ.toHomUnits :=
    fun _ _ h => hϕ (congrArg Units.val h)
  have hCd := Subgroup.card_dvd_of_injective ϕ.toHomUnits hunit
  have hCne : Nat.card C ≠ 1 := fun h =>
    hnot ((MonoidHom.ker_eq_bot_iff _).mp (Subgroup.card_eq_one.mp h))
  have hD₂ : finrank (ZMod 2) F = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hD with h | h
    · rw [Nat.card_units,Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
        Nat.card_zmod,h] at hCd
      exact (hCne (Nat.dvd_one.mp hCd)).elim
    · exact h
  have hF : Nat.card F = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hD₂]
    decide
  have hC : Nat.card C = 3 := by
    rw [Nat.card_units,hF] at hCd
    exact ((Nat.dvd_prime Nat.prime_three).mp hCd).resolve_left hCne
  have hDim : finrank F V = d := by
    have h := Module.finrank_mul_finrank (ZMod 2) F V
    rw [hD₂,hV] at h
    omega
  let : Finite C := Finite.of_injective (fun z : C => (z.val.val : V → V))
    (fun _ _ h => Subtype.ext (Subtype.ext (LinearEquiv.ext (congrFun h))))
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC]; decide)
  obtain ⟨z,hz⟩ := exists_ne (1:C)
  let ζ : F := ϕ z
  have hζ : ζ ≠ 1 := fun hh => hz (hϕ (hh.trans (map_one ϕ).symm))
  have hz₃ : z^3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [← hC]; exact orderOf_dvd_natCard z)
  have hζ₃ : ζ^3 = 1 := by
    change (ϕ z)^3 = 1
    rw [← map_pow,hz₃,map_one]
  have hAq (q : Q) (x : V) : A (q.val x) = A x :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hO q.property) x
  have hζA (x : V) : A (ζ • x) = A x := by
    change A (a z • x) = A x
    rw [← ha]
    exact hAq z.val x
  obtain ⟨B,hB,hSep,hBnorm,hBtrace⟩ := hermitian_form_of_order_three_scalar hF A hA ζ hζ hζ₃ hζA
  have hζtrace : ζ + sigmaFour F ζ ≠ 0 := by
    change ζ + ζ^2 ≠ 0
    have h := mul_eq_zero.mp (show (ζ-1)*(ζ^2+ζ+1)=0 by linear_combination hζ₃)
    have he := h.resolve_left (sub_ne_zero.mpr hζ)
    intro hz0
    have h1 : (1:F) = 0 := by linear_combination he - hz0
    exact one_ne_zero h1
  have hcov (q : Q) (τ : F ≃+* F)
      (hq : ∀ c : F, ∀ x : V, q.val (c • x) = τ c • q.val x) (x y : V) :
      B (q.val x) (q.val y) = τ (B x y) := by
    apply hermitian_semilinear_covariance_of_binary_trace A B hBtrace ζ hζtrace q.val τ hq
    intro x y
    simp only [polarBilin_apply_apply,polar,← map_add q.val,hAq]
  have hSemiB (q : Q) : ∃ τ : F ≃+* F,
      (∀ c : F, ∀ x : V, q.val (c • x) = τ c • q.val x) ∧
      ∀ x y : V, B (q.val x) (q.val y) = τ (B x y) := by
    obtain ⟨τ,hτ⟩ := hSemi q.val (hNorm q.property)
    exact ⟨τ.toRingEquiv,hτ,hcov q τ.toRingEquiv hτ⟩
  let gF : V ≃ₗ[F] V := g.val.toAddEquiv.toLinearEquiv (fun c x => by
    have h := hσ c x
    change g.val (c • x) = σ.toRingEquiv c • g.val x at h
    rw [hσ1] at h
    exact h)
  let D : V →ₗ[F] V := gF.toLinearMap - LinearMap.id
  have hrest : D.restrictScalars (ZMod 2) = g.val.toLinearMap - LinearMap.id :=
    LinearMap.ext fun _ => rfl
  have hBr : finrank (ZMod 2) D.range = 2 := by
    change finrank (ZMod 2) ↥(D.range.restrictScalars (ZMod 2)) = 2
    rw [← LinearMap.range_restrictScalars,hrest]
    exact hgRank
  have hFr : finrank F D.range = 1 := by
    have h := Module.finrank_mul_finrank (ZMod 2) F D.range
    rw [hD₂,hBr] at h
    omega
  have hgB (x y : V) : B (gF x) (gF y) = B x y := by
    have h := hcov g σ.toRingEquiv hσ x y
    rw [hσ1] at h
    exact h
  obtain ⟨v,hv,hIso,hFormula⟩ := hermitian_rank_one_involution_formula B hB hSep gF hInv hgB hFr
  have hζnotFixed : sigmaFour F ζ ≠ ζ := by
    intro h
    exact hζtrace (by rw [h]; exact CharTwo.add_self_eq_zero ζ)
  have hnrm (c : F) (hc : sigmaFour F c = c) (hc0 : c ≠ 0) :
      ∃ a : F, sigmaFour F a * a = c := by
    have hc' : c^2 = c := hc
    have h := (mul_eq_zero.mp (show c*(c-1)=0 by linear_combination hc')).resolve_left hc0
    refine ⟨1,?_⟩
    rw [map_one,one_mul,sub_eq_zero.mp h]
  obtain ⟨b₀,hb₀⟩ := exists_orthonormal_basis_of_norm hB hSep hζnotFixed hnrm
  let b := b₀.reindex (finCongr hDim)
  have hb (i j : Fin d) : B (b i) (b j) = if i = j then 1 else 0 := by
    simpa [b,Module.Basis.reindex_apply] using hb₀ ((finCongr hDim).symm i) ((finCongr hDim).symm j)
  let e : V ≃ₗ[F] (Fin d → F) := b.equivFun
  have he₁ (x : V) (j : Fin d) : B x (b j) = sigmaFour F (e x j) := by
    calc
      B x (b j) = B (∑ i, (b.repr x i) • b i) (b j) := by rw [b.sum_repr]
      _ = ∑ i, sigmaFour F (b.repr x i) * B (b i) (b j) := by
        simp only [map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,
          RingEquiv.coe_toRingHom] <;> rfl
      _ = sigmaFour F (e x j) := by
        simp [hb,e,Module.Basis.equivFun_apply,mul_ite] <;> rfl
  have he (x y : V) : B x y = herm (sigmaFour F) (e x) (e y) := by
    calc
      B x y = B x (∑ i, (b.repr y i) • b i) := by rw [b.sum_repr]
      _ = ∑ i, (b.repr y i) * B x (b i) := by simp only [map_sum,map_smul,smul_eq_mul]
      _ = herm (sigmaFour F) (e x) (e y) := by
        simp only [he₁,herm_def,e,Module.Basis.equivFun_apply,mul_comm] <;> rfl
  exact ⟨F,_,_,_,hF,natural_unitary_core_of_actual_hermitian_transvection
    hd hF A B hBnorm e he Q hT hSemiB g v hv hIso hFormula⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
