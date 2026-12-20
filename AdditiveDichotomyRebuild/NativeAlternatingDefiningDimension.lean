import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddDefiningDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.Flat.Basic

/-! Disjoint three-cycles give a defining-degree bound in characteristic two.
Combined with the bound from double transpositions, this excludes the
alternating wire subgroup of size `2^19` in every field at degree `248^2`. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module Module.End Polynomial
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private def threeCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def threeSlotAction : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3) where
  toFun x := threeCycle ^ (Multiplicative.toAdd x).val
  map_one' := by decide
  map_mul' := by decide +kernel

private theorem threeSlotAction_injective : Function.Injective threeSlotAction := by
  decide +kernel

private theorem threeSlotAction_even (x : Multiplicative (ZMod 3)) :
    Equiv.Perm.sign (threeSlotAction x) = 1 := by
  change Equiv.Perm.sign (threeCycle ^ (Multiplicative.toAdd x).val) = 1
  have h : Equiv.Perm.sign threeCycle = 1 := by
    rw [threeCycle, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  rw [map_pow,h,one_pow]

/-- Each block of three letters supplies one independent cyclic factor of
order three in the alternating group. -/
theorem exists_alternating_elementary_ternary_embedding {k n : ℕ} (hkn : 3*k ≤ n) :
    ∃ φ : (Fin k → Multiplicative (ZMod 3)) →* alternatingGroup (Fin n),
      Function.Injective φ := by
  classical
  let e : Fin k × Fin 3 ↪ Fin n :=
    ⟨fun a => ⟨3*a.1.val+a.2.val,by
        have := a.1.isLt
        have := a.2.isLt
        omega⟩,fun a b h => by
      have := a.2.isLt
      have := b.2.isLt
      have hab := congrArg Fin.val h
      change 3*a.1.val+a.2.val = 3*b.1.val+b.2.val at hab
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  let slots : (Fin k → Multiplicative (ZMod 3)) →* Equiv.Perm (Fin k × Fin 3) :=
    { toFun := fun x => Equiv.prodCongrRight (threeSlotAction ∘ x)
      map_one' := by
        apply Equiv.ext
        rintro ⟨i,j⟩
        change (i,threeSlotAction 1 j) = (i,j)
        simp only [map_one,Equiv.Perm.one_apply]
      map_mul' := by
        intro x y
        apply Equiv.ext
        rintro ⟨i,j⟩
        change (i,threeSlotAction (x i * y i) j) =
          (i,threeSlotAction (x i) (threeSlotAction (y i) j))
        simp only [map_mul,Equiv.Perm.mul_apply] }
  have hinj : Function.Injective slots := fun x y h => by
    funext i
    apply threeSlotAction_injective
    apply Equiv.ext
    intro j
    exact congrArg Prod.snd (congrArg (fun t : Equiv.Perm (Fin k × Fin 3) => t (i,j)) h)
  let s := (Equiv.Perm.viaEmbeddingHom e).comp slots
  have hs (x : Fin k → Multiplicative (ZMod 3)) : s x ∈ alternatingGroup (Fin n) := by
    apply Equiv.Perm.mem_alternatingGroup.mpr
    change Equiv.Perm.sign
      (Equiv.Perm.viaEmbedding (Equiv.prodCongrRight (threeSlotAction ∘ x)) e) = 1
    rw [Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_prodCongrRight]
    simp [threeSlotAction_even]
  refine ⟨s.codRestrict _ hs,fun x y h => ?_⟩
  exact hinj (Equiv.Perm.viaEmbeddingHom_injective e (congrArg Subtype.val h))

/-- Commuting operators killed by `X^3 - 1` have a common eigenbasis over
an algebraically closed field in characteristic different from three. -/
private theorem exists_basis_common_eigenvectors_of_cube_eq_one
    {ι K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h3 : (3 : K) ≠ 0) (f : ι → End K V)
    (hcomm : ∀ i j, Commute (f i) (f j)) (hcube : ∀ i, f i ^ 3 = 1) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (μ : ι → Fin (finrank K V) → K),
      ∀ i j, f i (b j) = μ i j • b j := by
  classical
  have hss (i : ι) : (f i).IsSemisimple := by
    refine isSemisimple_of_squarefree_aeval_eq_zero
      (p := X ^ 3 - C (1 : K)) ?_ ?_
    · have h3' : ((3 : ℕ) : K) ≠ 0 := by simpa using h3
      exact (separable_X_pow_sub_C (1 : K) h3' one_ne_zero).squarefree
    · rw [map_sub, map_pow, aeval_X, aeval_C, map_one, hcube, sub_self]
  let W : (ι → K) → Submodule K V := fun χ => ⨅ i, (f i).maxGenEigenspace (χ i)
  have hW (χ : ι → K) (i : ι) :
      (f i).maxGenEigenspace (χ i) = (f i).eigenspace (χ i) :=
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _
  have htop : ⨆ χ, W χ = ⊤ :=
    iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => hcomm i j) (fun i => iSup_maxGenEigenspace_eq_top (f i))
  have hind : iSupIndep W :=
    independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let bW := fun χ => Basis.ofVectorSpace K (W χ)
  let b₀ := hint.collectedBasis bW
  have : Finite (Σ χ, Basis.ofVectorSpaceIndex K (W χ)) := Module.Finite.finite_basis b₀
  let e₀ : (Σ χ, Basis.ofVectorSpaceIndex K (W χ)) ≃ Fin (finrank K V) :=
    (Finite.equivFin _).trans (finCongr (finrank_eq_nat_card_basis b₀).symm)
  refine ⟨b₀.reindex e₀, fun i j => (e₀.symm j).1 i, fun i j => ?_⟩
  have hmem : b₀ (e₀.symm j) ∈ W (e₀.symm j).1 := hint.collectedBasis_mem bW (e₀.symm j)
  rw [Basis.reindex_apply]
  have hi := (Submodule.mem_iInf _).mp hmem i
  rw [hW] at hi
  exact mem_eigenspace_iff.mp hi

/-- The joint eigenvalues of a faithful elementary abelian three-group
inject into one choice of a cube root of unity for each basis vector. -/
private theorem card_elementary_three_le_pow_defining_degree_algClosed
    {A K V : Type*} [CommGroup A] [Finite A] [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h3 : (3 : K) ≠ 0) (hcube : ∀ a : A, a^3 = 1)
    (ρ : A →* End K V) (hρ : Function.Injective ρ) : Nat.card A ≤ 3^(finrank K V) := by
  classical
  have hpow (a : A) : ρ a ^ 3 = 1 := by rw [← map_pow,hcube,map_one]
  obtain ⟨b,μ,hμ⟩ := exists_basis_common_eigenvectors_of_cube_eq_one h3 ρ
    (fun a c => by rw [commute_iff_eq,← map_mul,← map_mul,mul_comm a c]) hpow
  let S : Finset K := (nthRoots 3 (1 : K)).toFinset
  have hroot (a : A) (i : Fin (finrank K V)) : μ a i ∈ S := by
    have heval (r : ℕ) : (ρ a ^ r) (b i) = μ a i ^ r • b i := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hμ, smul_smul, pow_succ]
    have h : μ a i ^ 3 • b i = b i := by
      rw [← heval, hpow, Module.End.one_apply]
    have hz : (μ a i ^ 3 - 1) • b i = 0 := by rw [sub_smul,h,one_smul,sub_self]
    have hscalar : μ a i ^ 3 = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (b.ne_zero i))
    exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide : 0 < 3)).mpr hscalar)
  let f : A → (Fin (finrank K V) → S) := fun a i => ⟨μ a i,hroot a i⟩
  have hf : Function.Injective f := fun a c h => by
    apply hρ
    apply b.ext
    intro i
    have he : μ a i = μ c i := congrArg Subtype.val (congrFun h i)
    rw [hμ,hμ,he]
  have hS : Nat.card S ≤ 3 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots 3 (1 : K))
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun,Nat.card_fin] at hle
  exact hle.trans (Nat.pow_le_pow_left hS _)

private theorem card_elementary_three_le_pow_defining_degree
    {A K V : Type*} [CommGroup A] [Finite A] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h3 : (3 : K) ≠ 0) (hcube : ∀ a : A, a^3 = 1)
    (ρ : A →* End K V) (hρ : Function.Injective ρ) : Nat.card A ≤ 3^(finrank K V) := by
  let L := AlgebraicClosure K
  let σ : A →* End L (L ⊗[K] V) := (Module.End.baseChangeHom K L V).toMonoidHom.comp ρ
  have hσ : Function.Injective σ := fun a c h => by
    apply hρ
    exact LinearMap.baseChangeHom_injective (R := K) (S := L) (M := V) (N := V) h
  have h3L : (3 : L) ≠ 0 := by
    intro h
    have he : (algebraMap K L) (3 : K) = (algebraMap K L) 0 := by
      rw [map_ofNat (algebraMap K L) 3, map_zero, h]
    exact h3 ((algebraMap K L).injective he)
  have h := card_elementary_three_le_pow_defining_degree_algClosed h3L hcube σ hσ
  rwa [Module.finrank_baseChange] at h

/-- Restricting to disjoint cycles of length three bounds the defining
dimension over any field of characteristic different from three. -/
theorem defining_degree_lower_bound_of_alternating_embedding_of_three_ne_zero
    {N : Type} [Group N] {n : ℕ} (a : alternatingGroup (Fin n) →* N)
    (ha : Function.Injective a) {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h3 : (3 : K) ≠ 0) (ρ : N →* End K V)
    (hρ : Function.Injective ρ) : n/3 ≤ finrank K V := by
  let k := n/3
  obtain ⟨φ,hφ⟩ := exists_alternating_elementary_ternary_embedding (k := k) (n := n) (by omega)
  let R := (ρ.comp a).comp φ
  have hR : Function.Injective R := hρ.comp (ha.comp hφ)
  have hbit : ∀ x : Multiplicative (ZMod 3), x^3 = 1 := by decide +kernel
  have hcub (x : Fin k → Multiplicative (ZMod 3)) : x^3 = 1 := by
    funext i
    exact hbit (x i)
  have hc := card_elementary_three_le_pow_defining_degree h3 hcub R hR
  rw [Nat.card_fun,Nat.card_fin] at hc
  change Nat.card (ZMod 3) ^ k ≤ _ at hc
  rw [Nat.card_zmod] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp hc

/-- The specified alternating wire group cannot occur inside a faithful
defining action of dimension at most `248^2`, in any characteristic. -/
theorem no_big_alternating_in_small_defining_degree {N : Type} [Group N]
    (a : alternatingGroup (Fin (2^19)) →* N) (ha : Function.Injective a)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : N →* End K V) (hρ : Function.Injective ρ) (hd : finrank K V ≤ 248^2) : False := by
  by_cases h2 : (2 : K) = 0
  · have h3 : (3 : K) ≠ 0 := by
      rw [show (3 : K) = 2 + 1 by norm_num,h2,zero_add]
      exact one_ne_zero
    have h := defining_degree_lower_bound_of_alternating_embedding_of_three_ne_zero a ha h3 ρ hρ
    exact (Nat.not_lt_of_ge (h.trans hd)) (by decide : (248 : ℕ)^2 < (2^19)/3)
  · have h := defining_degree_lower_bound_of_alternating_embedding (d := 524287) a ha h2 ρ hρ
    exact (Nat.not_lt_of_ge (h.trans hd)) (by decide : (248 : ℕ)^2 < (524287+1)/4)

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
