import AdditiveDichotomyRebuild.NativePauliTwoBlockSUBinaryDegree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Descent of the low-dimensional binary special unitary module via a
simple quotient of its actual scalar extension. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open Module Representation
open NativeCFSGUnitaryModularDegrees NativePauliTwoBlockSUBinaryDegree
open NativePauliTwoBlockSUTraceWitness NativePauliTwoBlockSUScalarDescent
open CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits
open scoped TensorProduct Matrix MonoidAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem binary_irreducible_of_minimal_SU_degree {F V : Type}
    [Field F] [Finite F] [CharP F 2] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V] {n : ℕ} [IsSimpleGroup (StandardSU F n)]
    (hF : Nat.card F = 4) (hn : 5 ≤ n)
    (ρ : Representation Binary (StandardSU F n) V)
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : finrank Binary V = 2*n) : IsIrreducible ρ := by
  obtain ⟨g,hcube,h₁,_⟩ := exists_su_trace_witness_inverse hF (by omega : 3 ≤ n)
  have hg := ne_one_at_detector ρ (detector_ne_one h₁) hnt
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := Binary) (by omega)
  let : Nontrivial (Subrepresentation ρ) := ⟨⊥,⊤,fun he => bot_ne_top
    (congrArg (fun W : Subrepresentation ρ => W.toSubmodule) he :
      (⊥ : Submodule Binary V) = ⊤)⟩
  refine ⟨fun W => ?_⟩
  by_cases hbot : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  by_cases htop : W.toSubmodule = ⊤
  · exact Or.inr (Subrepresentation.toSubmodule_injective htop)
  exfalso
  have hadd := W.toSubmodule.finrank_quotient_add_finrank
  have hlt := Submodule.finrank_lt htop
  have hpos : 0 < finrank Binary W.toSubmodule :=
    Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
  rcases action_sub_or_quot W hcube hg with hl | hq
  · have hnt₁ : ∃ a v, W.toRepresentation a v ≠ v := by
      refine ⟨g,?_⟩
      by_contra! h
      exact hl (LinearMap.ext h)
    have hbound := binary_su_finrank_ge_twice hF hn W.toRepresentation hnt₁
    omega
  · have hnt₁ : ∃ a v, W.quotient a v ≠ v := by
      refine ⟨g,?_⟩
      by_contra! h
      exact hq (LinearMap.ext h)
    have hbound := binary_su_finrank_ge_twice hF hn W.quotient hnt₁
    omega

private structure SimpleQuotient {K G V : Type} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) where
  W : Type
  [add : AddCommGroup W]
  [mod : Module K W]
  [finite : FiniteDimensional K W]
  τ : Representation K G W
  irreducible : IsIrreducible τ
  π : V →ₗ[K] W
  surj : Function.Surjective π
  covariance : ∀ g v, π (ρ g v) = τ g (π v)

attribute [local instance] SimpleQuotient.add SimpleQuotient.mod SimpleQuotient.finite

private theorem exists_simple_quotient {K G V : Type} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (hpos : 0 < finrank K V) :
    Nonempty (SimpleQuotient ρ) := by
  suffices H : ∀ (m : ℕ) {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
      (σ : Representation K G X), finrank K X = m → 0 < m → Nonempty (SimpleQuotient σ) by
    exact H _ ρ rfl hpos
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X _ _ _ σ hd hm
    by_cases hirr : IsIrreducible σ
    · exact ⟨{
        W := X
        τ := σ
        irreducible := hirr
        π := LinearMap.id
        surj := Function.surjective_id
        covariance := fun _ _ => rfl }⟩
    let : Nontrivial X := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    let : Nontrivial (Subrepresentation σ) := ⟨⊥,⊤,fun he => bot_ne_top
      (congrArg (fun W : Subrepresentation σ => W.toSubmodule) he :
        (⊥ : Submodule K X) = ⊤)⟩
    obtain ⟨W,hbot,htop⟩ : ∃ W : Subrepresentation σ,
        W.toSubmodule ≠ ⊥ ∧ W.toSubmodule ≠ ⊤ := by
      by_contra! hh
      apply hirr
      refine ⟨fun W => ?_⟩
      by_cases hb : W.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
      · exact Or.inr (Subrepresentation.toSubmodule_injective (hh W hb))
    have hadd := W.toSubmodule.finrank_quotient_add_finrank
    have hlt := Submodule.finrank_lt htop
    have hWpos : 0 < finrank K W.toSubmodule :=
      Nat.pos_of_ne_zero (fun h0 => hbot (Submodule.finrank_eq_zero.mp h0))
    obtain ⟨D⟩ := ih _ (by omega) W.quotient rfl (by omega)
    refine ⟨{
      W := D.W
      τ := D.τ
      irreducible := D.irreducible
      π := D.π.comp W.toSubmodule.mkQ
      surj := D.surj.comp W.toSubmodule.mkQ_surjective
      covariance := fun g v => ?_ }⟩
    change D.π (W.toSubmodule.mkQ (σ g v)) = D.τ g (D.π (W.toSubmodule.mkQ v))
    exact (congrArg D.π (W.quotient_apply_mk g v)).symm.trans (D.covariance g _)

private theorem pure_tensor_detects_nonzero_quotient {V W : Type}
    [AddCommGroup V] [Module Binary V] [AddCommGroup W] [Module BinaryClosure W]
    [Nontrivial W]
    (π : (BinaryClosure ⊗[Binary] V) →ₗ[BinaryClosure] W)
    (hπ : Function.Surjective π) : ∃ v : V, π (1 ⊗ₜ[Binary] v) ≠ 0 := by
  by_contra! h
  have hz (x : BinaryClosure ⊗[Binary] V) : π x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
        have he : a • (1 ⊗ₜ[Binary] v : BinaryClosure ⊗[Binary] V) = a ⊗ₜ[Binary] v := by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
        rw [← he,map_smul,h,smul_zero]
    | add x y hx hy => rw [map_add,hx,hy,add_zero]
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨v,rfl⟩ := hπ w
  exact hw (hz v)

private theorem injective_of_binary_irreducible_kernel {G V W : Type} [Group G]
    [AddCommGroup V] [Module Binary V] [AddCommGroup W] [Module Binary W]
    (ρ : Representation Binary G V) [IsIrreducible ρ]
    (P : V →ₗ[Binary] W) (hne : ∃ v, P v ≠ 0)
    (hP : ∀ g v, P v = 0 → P (ρ g v) = 0) : Function.Injective P := by
  let U : Subrepresentation ρ :=
    ⟨P.ker,fun g v hv => LinearMap.mem_ker.mpr (hP g v (LinearMap.mem_ker.mp hv))⟩
  apply LinearMap.ker_eq_bot.mp
  rcases eq_bot_or_eq_top U with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · obtain ⟨v,hv⟩ := hne
    exact (hv (LinearMap.mem_ker.mp (show v ∈ U.toSubmodule from h.symm ▸ Submodule.mem_top))).elim

private theorem pure_quotient_covariant {G V : Type} [Group G]
    [AddCommGroup V] [Module Binary V]
    (ρ : Representation Binary G V) (D : SimpleQuotient (extendBinary ρ))
    (g : G) (v : V) : D.π (1 ⊗ₜ[Binary] (ρ g v)) = D.τ g (D.π (1 ⊗ₜ[Binary] v)) := by
  have h := D.covariance g (1 ⊗ₜ[Binary] v)
  change D.π ((ρ g).baseChange BinaryClosure (1 ⊗ₜ[Binary] v)) = _ at h
  rw [LinearMap.baseChange_tmul] at h
  exact h

private theorem quotient_action_nontrivial {G V : Type} [Group G]
    [AddCommGroup V] [Module Binary V] (ρ : Representation Binary G V) [IsIrreducible ρ]
    (hnt : ∃ g v, ρ g v ≠ v) (D : SimpleQuotient (extendBinary ρ)) :
    ∃ g w, D.τ g w ≠ w := by
  let : Representation.IsIrreducible D.τ := D.irreducible
  let : Nontrivial D.W := IsSimpleModule.nontrivial (BinaryClosure[G]) D.τ.asModule
  let : Module Binary D.W := Module.compHom D.W (algebraMap Binary BinaryClosure)
  let P : V →ₗ[Binary] D.W :=
    (show V →+ D.W from
      { toFun := fun v => D.π (1 ⊗ₜ[Binary] v)
        map_zero' := by rw [TensorProduct.tmul_zero,map_zero]
        map_add' := fun v w => by rw [TensorProduct.tmul_add,map_add] }).toZModLinearMap 2
  have hp : ∃ v, P v ≠ 0 := pure_tensor_detects_nonzero_quotient D.π D.surj
  have hP (g : G) (v : V) : P (ρ g v) = D.τ g (P v) := pure_quotient_covariant ρ D g v
  have hinj := injective_of_binary_irreducible_kernel ρ P hp (fun g v h => by rw [hP,h,map_zero])
  by_contra! h
  obtain ⟨g,v,hv⟩ := hnt
  exact hv (hinj ((hP g v).trans (h g (P v))))

private theorem descend_quotient_coordinates {F G V : Type} [Field F] [Finite F] [CharP F 2]
    [Group G] [AddCommGroup V] [Module Binary V] [FiniteDimensional Binary V] {n : ℕ}
    (hF : Nat.card F = 4) (hd : finrank Binary V = 2*n)
    (ρ : Representation Binary G V) [IsIrreducible ρ]
    (D : SimpleQuotient (extendBinary ρ)) (φ : F →+* BinaryClosure)
    (M : G → Matrix (Fin n) (Fin n) F)
    (E : D.W ≃ₗ[BinaryClosure] (Fin n → BinaryClosure))
    (hE : ∀ g w, E (D.τ g w) = (M g).map φ *ᵥ E w) :
    let _ : Module Binary F := Module.compHom F (ZMod.castHom (dvd_refl 2) F)
    ∃ e : V ≃ₗ[Binary] (Fin n → F), ∀ g v, e (ρ g v) = M g *ᵥ e v := by
  classical
  let : Representation.IsIrreducible D.τ := D.irreducible
  let : Nontrivial D.W := IsSimpleModule.nontrivial (BinaryClosure[G]) D.τ.asModule
  let : Algebra F BinaryClosure := φ.toAlgebra
  let : Module Binary F := Module.compHom F (ZMod.castHom (dvd_refl 2) F)
  let b (v : V) := E (D.π (1 ⊗ₜ[Binary] v))
  obtain ⟨v,hv⟩ := pure_tensor_detects_nonzero_quotient D.π D.surj
  obtain ⟨i,hi⟩ : ∃ i, b v i ≠ 0 := by
    by_contra! h
    exact hv (E.injective ((funext h : b v = 0).trans E.map_zero.symm))
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero F hi
  let e₀ : V →+ (Fin n → F) :=
    { toFun := fun v i => ℓ (b v i)
      map_zero' := by ext i; simp [b]
      map_add' := fun x y => by
        ext i
        simp [b,TensorProduct.tmul_add,map_add] }
  let e := e₀.toZModLinearMap 2
  have hc (g : G) (v : V) : e (ρ g v) = M g *ᵥ e v := by
    funext i
    have hb : b (ρ g v) = (M g).map φ *ᵥ b v := by
      change E (D.π (1 ⊗ₜ[Binary] (ρ g v))) = _
      rw [pure_quotient_covariant]
      exact hE g (D.π (1 ⊗ₜ[Binary] v))
    change ℓ (b (ρ g v) i) = (M g *ᵥ fun j => ℓ (b v j)) i
    rw [hb]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact ℓ.map_smul (M g i j) (b v j)
  have hi' : Function.Injective e :=
    injective_of_binary_irreducible_kernel ρ e
      ⟨v,fun h => hℓ (congrFun h i)⟩ (fun g v h => by rw [hc,h,Matrix.mulVec_zero])
  let : FiniteDimensional Binary F := Module.Finite.of_finite
  have hFdim := Module.natCard_eq_pow_finrank (K := Binary) (V := F)
  rw [hF,Nat.card_zmod,show (4:ℕ) = 2^2 by decide] at hFdim
  have h₂ := (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) hFdim).symm
  have hD : finrank Binary V = finrank Binary (Fin n → F) := by
    rw [hd,Module.finrank_pi_fintype]
    simp [h₂,Nat.mul_comm]
  exact ⟨LinearEquiv.ofBijective e ⟨hi',
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hD).mp hi'⟩,hc⟩

/-- The original binary module at the minimum unitary degree is actually
the restriction of scalars of the natural or contragredient module. -/
theorem binary_minimal_SU_natural_or_dual {F V : Type}
    [Field F] [Finite F] [CharP F 2] [AddCommGroup V] [Module Binary V]
    [FiniteDimensional Binary V] {n : ℕ} [IsSimpleGroup (StandardSU F n)]
    (hF : Nat.card F = 4) (hn : 7 ≤ n)
    (ρ : Representation Binary (StandardSU F n) V)
    (hnt : ∃ (g : StandardSU F n) (v : V), ρ g v ≠ v)
    (hd : finrank Binary V = 2*n) :
    let _ : Module Binary F := Module.compHom F (ZMod.castHom (dvd_refl 2) F)
    (∃ e : V ≃ₗ[Binary] (Fin n → F), ∀ g v, e (ρ g v) = suNatural g *ᵥ e v) ∨
      (∃ e : V ≃ₗ[Binary] (Fin n → F), ∀ g v, e (ρ g v) = (suNatural g)⁻¹ᵀ *ᵥ e v) := by
  let : IsIrreducible ρ := binary_irreducible_of_minimal_SU_degree hF (by omega) ρ hnt hd
  have hdim : finrank BinaryClosure (BinaryClosure ⊗[Binary] V) = 2*n := by
    rw [Module.finrank_baseChange,hd]
  obtain ⟨D⟩ := exists_simple_quotient (extendBinary ρ) (by omega)
  let : Representation.IsIrreducible D.τ := D.irreducible
  have hnt' := quotient_action_nontrivial ρ hnt D
  have hle := D.π.finrank_le_finrank_of_surjective D.surj
  have hchoose : 2*n < n.choose 2 := by
    have h := choose_two_ge_mul_width (n := n) (k := 3) (by omega)
    omega
  have hsmall : finrank BinaryClosure D.W < n.choose 2 := by omega
  obtain ⟨φ,h | h⟩ := algClosed_low_dimension_natural_or_dual hF (by omega) D.τ hnt' hsmall
  · obtain ⟨E,hE⟩ := h
    exact Or.inl (descend_quotient_coordinates hF hd ρ D φ suNatural E hE)
  · obtain ⟨E,hE⟩ := h
    have hE' (g : StandardSU F n) (v : D.W) :
        E (D.τ g v) = ((suNatural g)⁻¹ᵀ).map φ *ᵥ E v := by
      have hInv : (suNatural g)⁻¹ = suNatural g⁻¹ := by
        simpa using su_matrix_map_inv (RingHom.id F) g
      rw [hE,Matrix.transpose_map,hInv,su_matrix_map_inv]
    exact Or.inr (descend_quotient_coordinates hF hd ρ D φ (fun g => (suNatural g)⁻¹ᵀ) E hE')


end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
