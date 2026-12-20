import AdditiveDichotomyRebuild.NativePauliRankThreeCoreSUActual
import AdditiveDichotomyRebuild.NativePauliRankThreeCoreReductionOrthogonal

/-! The two concrete normal cores and their index and centralizer bounds
in the affine rank-three cases used for the Pauli quotient. -/
namespace AdditiveDichotomyRebuild.NativePauliRankThreeCore

open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.ClassicalGroups.Orthogonal CFSG.LocalAnalysis.GLTheoremB
open QuadraticMap Module

noncomputable section

variable {V K : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {k : ℕ} {ε : Bool} {A : QuadraticForm (ZMod 2) V} {Q : Subgroup (V ≃ₗ[ZMod 2] V)}

/-- The exact orthogonal endpoint is a normal copy of the standard
orthogonal core, with index dividing two and trivial centralizer. -/
theorem actual_orthogonal_core_endpoints (hk : 2 ≤ k) (hstd : IsStdSpace ε A (k+1))
    (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A) (hE : elementaryGroup A ≤ Q)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y) :
    let S := (elementaryGroup A).subgroupOf Q
    ∃ _ : S.Normal, IsOmegaTwo ε (k+1) S ∧ IsSimpleGroup S ∧ (∃ a b : S, a*b ≠ b*a) ∧
      S.index ∣ 2 ∧ Subgroup.centralizer (S : Set Q) = ⊥ ∧ Group.IsSolvable (Q ⧸ S) := by
  obtain ⟨hfd,hd,hnd⟩ : FiniteDimensional (ZMod 2) V ∧
      finrank (ZMod 2) V = 2*(k+1) ∧ A.polarBilin.Nondegenerate := by
    cases ε
    · obtain ⟨e,he⟩ := hstd
      exact isometry_minus_facts (by omega) e he
    · obtain ⟨e,he⟩ := hstd
      exact isometry_plus_facts e he
  let _ := hfd
  obtain ⟨hN,hModel,hSimp,a,b,hab⟩ := orthogonal_core_of_containment hk A hstd Q
    (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hQ g.property) x) hE
  let e := Subgroup.subgroupOfEquivOfLe hE
  have hmodel : IsOmegaTwo ε (k+1) ((elementaryGroup A).subgroupOf Q) := by
    cases ε <;> obtain ⟨u⟩ := hModel <;> exact ⟨e.trans u⟩
  have hab' : e.symm a * e.symm b ≠ e.symm b * e.symm a :=
    fun h => hab (e.symm.injective (by simpa only [map_mul] using h))
  exact ⟨hN,hmodel,e.isSimpleGroup_congr.mpr hSimp,⟨e.symm a,e.symm b,hab'⟩,
    orthogonal_core_index_dvd_two hnd (by omega) hQ hE,
    orthogonal_core_centralizer_eq_bot hk hstd hQ hE htrans,
    orthogonal_core_quotient_solvable hnd (by omega) hQ hE⟩

variable [Fintype V] [DecidableEq V]

/-- In the odd rank coprime to three and in the large power-of-two rank
ranges, either remaining affine rank-three model supplies the complete
normal core conclusions. The classification alternatives are explicit. -/
theorem simple_core_of_rank_three_alternatives (hK : Fintype.card K = 4) (hk : 4 ≤ k)
    (hr : (Odd (k+1) ∧ ¬ 3 ∣ k+1) ∨ ∃ a, 4 ≤ a ∧ k+1 = 2^a)
    (hstd : IsStdSpace ε A (k+1)) (hQ : Q ≤ TauCeti.QuadraticMap.orthogonalGroup A)
    (htrans : ∀ x y : V, x ≠ 0 → y ≠ 0 → A x = A y → ∃ g : Q, g.val x = y)
    (halt : RankThreeAlternatives K A (k+1) Q) :
    ∃ (S : Subgroup Q) (_ : S.Normal),
      (IsOmegaTwo ε (k+1) S ∨ Nonempty (S ≃* naturalSU K (k+1))) ∧
        IsSimpleGroup S ∧ (∃ a b : S, a*b ≠ b*a) ∧ S.index ∣ 6 ∧
          Nat.card (Subgroup.centralizer (S : Set Q)) ∣ 3 ∧ Group.IsSolvable (Q ⧸ S) := by
  have hRange : Odd (k+1) ∨ ∃ a, 4 ≤ a ∧ k+1 = 2^a := hr.imp And.left id
  have h3 : ¬ 3 ∣ k+1 := by
    rcases hr with ⟨_,h⟩ | ⟨a,_,ha⟩
    · exact h
    · rw [ha]
      exact Nat.prime_three.coprime_iff_not_dvd.mp ((show Nat.Coprime 3 2 by decide).pow_right a)
  rcases omega_or_naturalUnitary_of_rank_three_alternatives hk hRange A hstd Q
    (fun g x => TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp (hQ g.property) x) htrans halt
    with hE | hSU
  · obtain ⟨hN,hModel,hSimp,hNC,hIdx,hCent,hSolv⟩ := actual_orthogonal_core_endpoints (by omega) hstd hQ hE htrans
    refine ⟨_,hN,Or.inl hModel,hSimp,hNC,hIdx.trans (by decide),?_,hSolv⟩
    rw [hCent]
    simp
  · obtain ⟨S,hN,hModel,hSimp,hNC,hIdx,hCent,hSolv⟩ :=
      actual_naturalSU_core_endpoints hK (by omega : 4 ≤ k+1) h3 Q hSU
    exact ⟨S,hN,Or.inr hModel,hSimp,hNC,hIdx,hCent,hSolv⟩

end
end AdditiveDichotomyRebuild.NativePauliRankThreeCore
