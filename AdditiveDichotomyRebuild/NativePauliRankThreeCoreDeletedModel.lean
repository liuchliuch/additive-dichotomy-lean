import AdditiveDichotomyRebuild.NativeParityActualRankThree
import CFSG.Quasithin.SteinbergBNA7DeletedModule

/-! A fully deleted binary permutation module has too many nonzero
orbits to be the original rank-three Pauli action at the required rank. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.Quasithin.SteinbergBN
open CFSG.ClassicalGroups.Orthogonal CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open Module
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def supportWeight {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  Fintype.card {i : Fin m // x i ≠ 0}

private theorem supportWeight_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → ZMod 2) :
    supportWeight (permL m σ x) = supportWeight x :=
  Fintype.card_congr (σ.symm.subtypeEquiv fun _ => Iff.rfl)

private theorem supportWeight_complement {m : ℕ} (x : Fin m → ZMod 2) :
    supportWeight (fun i => x i + 1) + supportWeight x = m := by
  have h (i : Fin m) : x i + 1 ≠ 0 ↔ ¬ (x i ≠ 0) := by
    rcases zero_or_one_zmod (x i) with hi | hi
    · simp [hi]
    · rw [hi]
      decide
  change Fintype.card {i : Fin m // x i + 1 ≠ 0} + supportWeight x = m
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_compl,
    Fintype.card_fin]
  have hle : supportWeight x ≤ m := by
    simpa only [supportWeight,Fintype.card_fin] using Fintype.card_subtype_le (fun i => x i ≠ 0)
  exact Nat.sub_add_cancel hle

private theorem supportWeight_of_quotient_eq {m : ℕ} {x y : deltaSub m}
    (h : (Submodule.Quotient.mk x : deletedW m) = Submodule.Quotient.mk y) :
    supportWeight (x : Fin m → ZMod 2) = supportWeight (y : Fin m → ZMod 2) ∨
      supportWeight (x : Fin m → ZMod 2) + supportWeight (y : Fin m → ZMod 2) = m := by
  rw [Submodule.Quotient.eq,mem_radSub] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  change c • onesV m = (x : Fin m → ZMod 2) - (y : Fin m → ZMod 2) at hc
  rcases zero_or_one_zmod c with h₀ | h₁
  · rw [h₀,zero_smul] at hc
    exact Or.inl (congrArg supportWeight (sub_eq_zero.mp hc.symm))
  · rw [h₁,one_smul] at hc
    have he : (x : Fin m → ZMod 2) = fun i => (y : Fin m → ZMod 2) i + 1 := by
      funext i
      have hi : (x : Fin m → ZMod 2) i - (y : Fin m → ZMod 2) i = 1 :=
        congrFun hc.symm i
      exact (sub_eq_iff_eq_add.mp hi).trans (add_comm _ _)
    exact Or.inr (by rw [he]; exact supportWeight_complement (y : Fin m → ZMod 2))

private def prefixSetEquiv {m r : ℕ} (hr : r ≤ m) : {i : Fin m // i.val < r} ≃ Fin r where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le hr⟩,i.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private def prefixVector (m r : ℕ) : Fin m → ZMod 2 :=
  fun i => if i.val < r then 1 else 0

private theorem prefixVector_weight {m r : ℕ} (hr : r ≤ m) :
    supportWeight (prefixVector m r) = r := by
  have h (i : Fin m) : prefixVector m r i ≠ 0 ↔ i.val < r := by
    by_cases hi : i.val < r <;> simp [prefixVector,hi]
  change Fintype.card {i : Fin m // prefixVector m r i ≠ 0} = r
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h),
    Fintype.card_congr (prefixSetEquiv hr), Fintype.card_fin]

private def prefixDelta {m r : ℕ} (hr : r ≤ m) (he : Even r) : deltaSub m :=
  ⟨prefixVector m r,by
    rw [mem_deltaSub]
    simp only [prefixVector,Finset.sum_boole,← Fintype.card_subtype,
      Fintype.card_congr (prefixSetEquiv hr), Fintype.card_fin]
    exact he.natCast_zmod_two⟩

private def prefixDeleted {m r : ℕ} (hr : r ≤ m) (he : Even r) : deletedW m :=
  Submodule.Quotient.mk (prefixDelta hr he)

private theorem prefixDeleted_ne_zero {m r : ℕ} (hr : r < m) (hr₀ : 0 < r) (he : Even r) :
    prefixDeleted hr.le he ≠ 0 := by
  intro h
  have hs := supportWeight_of_quotient_eq
    (show prefixDeleted hr.le he = Submodule.Quotient.mk (0 : deltaSub m) from h)
  change supportWeight (prefixVector m r) = supportWeight (0 : Fin m → ZMod 2) ∨
    supportWeight (prefixVector m r) + supportWeight (0 : Fin m → ZMod 2) = m at hs
  have hz : supportWeight (0 : Fin m → ZMod 2) = 0 := by simp [supportWeight]
  rw [prefixVector_weight hr.le,hz] at hs
  omega

private theorem prefixDeleted_orbit_ne {m r s : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    (hre : Even r) (hse : Even s) (hrs : r ≠ s) (hcom : r + s ≠ m)
    (σ : Equiv.Perm (Fin m)) :
    (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) (prefixDeleted hr hre) ≠
      prefixDeleted hs hse := by
  intro h
  rw [prefixDeleted,wRep_apply_mk,prefixDeleted] at h
  have hw := supportWeight_of_quotient_eq h
  rw [deltaEnd_coe,supportWeight_perm] at hw
  change supportWeight (prefixVector m r) = supportWeight (prefixVector m s) ∨
    supportWeight (prefixVector m r) + supportWeight (prefixVector m s) = m at hw
  rw [prefixVector_weight hr,prefixVector_weight hs] at hw
  exact hw.elim hrs hcom

/-- At least three nonzero orbits on the actual fully deleted permutation
module. The quotient by the radical can only identify complementary
weights, which does not merge the three chosen weights in this range. -/
theorem deleted_permutation_has_three_nonzero_orbits {m : ℕ} (hm : 11 ≤ m) :
    ∃ x y z : deletedW m, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      ∀ σ : Equiv.Perm (Fin m),
        (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) x ≠ y ∧
        (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) x ≠ z ∧
        (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) y ≠ z := by
  refine ⟨prefixDeleted (by omega : 2 ≤ m) (by decide),
    prefixDeleted (by omega : 4 ≤ m) (by decide),prefixDeleted (by omega : 6 ≤ m) (by decide),
    prefixDeleted_ne_zero (by omega) (by decide) (by decide),
    prefixDeleted_ne_zero (by omega) (by decide) (by decide),
    prefixDeleted_ne_zero (by omega) (by decide) (by decide),fun σ => ?_⟩
  exact ⟨prefixDeleted_orbit_ne _ _ _ _ (by decide) (by omega) σ,
    prefixDeleted_orbit_ne _ _ _ _ (by decide) (by omega) σ,
    prefixDeleted_orbit_ne _ _ _ _ (by decide) (by omega) σ⟩

/-- In binary dimension at least ten, an action transitive on the
nonzero quadratic levels cannot be modeled by any subgroup of the
permutation group on its fully deleted module. -/
theorem no_deleted_permutation_model_of_level_transitive
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hd : 10 ≤ finrank (ZMod 2) V) (A : QuadraticForm (ZMod 2) V)
    (Q : Subgroup (V ≃ₗ[ZMod 2] V))
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    {m : ℕ} (a : V ≃ₗ[ZMod 2] deletedW m)
    (hmodel : ∀ g : Q, ∃ σ : Equiv.Perm (Fin m), ∀ x,
      a (g.val x) = (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) (a x)) : False := by
  have hdim := a.finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (radSub m)
  have hle := (deltaSub m).finrank_le
  rw [Module.finrank_fin_fun] at hle
  change finrank (ZMod 2) (deletedW m) + finrank (ZMod 2) (radSub m) =
    finrank (ZMod 2) (deltaSub m) at hquot
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  rw [finrank_deltaSub] at hquot
  obtain ⟨x,y,z,hx,hy,hz,hsep⟩ := deleted_permutation_has_three_nonzero_orbits (by omega : 11 ≤ j+1)
  have hn (v : deletedW (j+1)) (hv : v ≠ 0) : a.symm v ≠ 0 :=
    fun h => hv (by simpa using congrArg a h)
  have hnoto (u v : deletedW (j+1)) (hu : u ≠ 0) (hv : v ≠ 0)
      (hsep' : ∀ σ : Equiv.Perm (Fin (j+1)),
        (wRep (j+1) σ : deletedW (j+1) →ₗ[ZMod 2] deletedW (j+1)) u ≠ v) :
      A (a.symm u) ≠ A (a.symm v) := by
    intro he
    obtain ⟨g,hg⟩ := htrans (a.symm u) (a.symm v) (hn u hu) (hn v hv) he
    obtain ⟨σ,hσ⟩ := hmodel g
    have he' := hσ (a.symm u)
    rw [hg,a.apply_symm_apply,a.apply_symm_apply] at he'
    exact hsep' σ he'.symm
  have hp : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide
  rcases hp (A (a.symm x)) (A (a.symm y)) (A (a.symm z)) with h | h | h
  · exact hnoto x y hx hy (fun σ => (hsep σ).1) h
  · exact hnoto x z hx hz (fun σ => (hsep σ).2.1) h
  · exact hnoto y z hy hz (fun σ => (hsep σ).2.2) h

open NativeParitySubdirect NativeBinaryGLCocycle NativeParityOrthogonalGraph
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective

/-- The alternating or symmetric fully deleted model is excluded for the
actual canonical Pauli quotient directly from the original fourth moment. -/
theorem no_deleted_permutation_model_of_actual_moment_three
    {ι Γ : Type} {d m : ℕ} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Group Γ] [Fintype Γ] (hd : 4 ≤ d) {ε : Bool}
    (A : QuadraticForm (ZMod 2) (HyperbolicSpace (d+1))) (hA : IsStdSpace ε A (d+1))
    (s : System (Label (d+1)) ι) (u : Γ →* MatUnit ι)
    (hn : ∀ g, project (u g) ∈ Subgroup.normalizer ((labelProjective s).range : Set _))
    (hO : canonicalLabelQuotient s u hn ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (hU : ∀ g, FiniteFormExtension.IsUnitaryMatrix (u g : Mat ι))
    (hm : FiniteMoment.fourthMoment (FiniteMomentCommutant.matrixValue u) = 3)
    (a : HyperbolicSpace (d+1) ≃ₗ[ZMod 2] deletedW m)
    (hmodel : ∀ g : canonicalLabelQuotient s u hn, ∃ σ : Equiv.Perm (Fin m), ∀ x,
      a (g.val x) = (wRep m σ : deletedW m →ₗ[ZMod 2] deletedW m) (a x)) : False := by
  have hdim : finrank (ZMod 2) (HyperbolicSpace (d+1)) = 2*(d+1) := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  exact no_deleted_permutation_model_of_level_transitive (by omega) A
    (canonicalLabelQuotient s u hn)
    (canonical_rank_three_transitive_of_moment_three (by omega) hA s u hn hO hU hm) a hmodel

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
