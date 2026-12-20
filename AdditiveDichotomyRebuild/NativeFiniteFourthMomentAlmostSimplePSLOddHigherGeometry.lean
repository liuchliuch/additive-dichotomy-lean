import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddPSL2Degree
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUCover
import CFSG.LieType.SpecialLinear.EndNode.Parabolic
import CFSG.LinearAlgebra.UnipotentRadical
import CFSG.LieType.Steinberg.CentralExt.SLCentrallyClosed
import CFSG.LieType.Steinberg.CentralExt.SLThree
import CFSG.RankThree.GF2n.Stroth80.Sec311SLTorus

/-! The standard line radical and its Levi action in the actual odd
linear socle. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial NativeResidualAlmostSimple
open CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.CentralExt
open CFSG.Assembly.LowTwoRank Matrix
open scoped Matrix MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

section Row

variable {F : Type} [Field F] {m : ℕ}

abbrev LineRow (m : ℕ) (F : Type) := Fin (m+1) → F

private def rowBlock (v : LineRow m F) : Matrix (Fin 1) (Fin (m+1)) F :=
  Matrix.of fun _ j => v j

/-- The actual first-row translation in the standard special linear group. -/
def slRowTranslation (v : LineRow m F) : SL(m+2,F) :=
  ⟨fromBlocksFirst m F 1 (rowBlock v) 0 1, by
    unfold fromBlocksFirst
    rw [Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    simp⟩

@[simp] theorem slRowTranslation_apply_zero_succ (v : LineRow m F) (j : Fin (m+1)) :
    (slRowTranslation v : Matrix (Fin (m+2)) (Fin (m+2)) F) 0 j.succ = v j := by
  change fromBlocksFirst m F 1 (rowBlock v) 0 1 0 j.succ = v j
  rw [fromBlocksFirst_apply_zero_succ]
  rfl

@[simp] theorem slRowTranslation_zero : slRowTranslation (0 : LineRow m F) = 1 := by
  apply Subtype.ext
  change fromBlocksFirst m F 1 (rowBlock 0) 0 1 = 1
  rw [show rowBlock (0 : LineRow m F) = 0 from rfl]
  unfold fromBlocksFirst
  rw [Matrix.fromBlocks_one,map_one]

theorem slRowTranslation_add (v w : LineRow m F) :
    slRowTranslation (v+w) = slRowTranslation v * slRowTranslation w := by
  apply Subtype.ext
  change fromBlocksFirst m F 1 (rowBlock (v+w)) 0 1 =
    fromBlocksFirst m F 1 (rowBlock v) 0 1 * fromBlocksFirst m F 1 (rowBlock w) 0 1
  have hrow : rowBlock (v+w) = rowBlock w + rowBlock v := by
    ext i j
    exact add_comm (v j) (w j)
  unfold fromBlocksFirst
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hrow]

/-- Additive parametrization of the represented line radical. -/
def slRowTranslationHom : Multiplicative (LineRow m F) →* SL(m+2,F) where
  toFun v := slRowTranslation v.toAdd
  map_one' := slRowTranslation_zero
  map_mul' v w := slRowTranslation_add v.toAdd w.toAdd

theorem slRowTranslation_injective : Function.Injective (slRowTranslation (m := m) (F := F)) := by
  intro v w h
  ext j
  have he := congrArg (fun x : SL(m+2,F) =>
    (x : Matrix (Fin (m+2)) (Fin (m+2)) F) 0 j.succ) h
  simpa only [slRowTranslation_apply_zero_succ] using he

theorem slRowTranslation_mem_firstRowRadical [Finite F] (v : LineRow m F) :
    slRowTranslation v ∈ firstRowRadical m F := by
  apply (mem_rowRadical (m := m) (F := F)).mpr
  constructor
  · change fromBlocksFirst m F 1 (rowBlock v) 0 1 0 0 = 1
    rw [fromBlocksFirst_apply_zero_zero, Matrix.one_apply_eq]
  · intro i j hi
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    refine Fin.cases ?_ (fun j => ?_) j
    · change fromBlocksFirst m F 1 (rowBlock v) 0 1 i.succ 0 = _
      rw [fromBlocksFirst_apply_succ_zero, Matrix.zero_apply,
        Matrix.one_apply_ne (Fin.succ_ne_zero _)]
    · change fromBlocksFirst m F 1 (rowBlock v) 0 1 i.succ j.succ = _
      rw [fromBlocksFirst_apply_succ_succ]
      simp [Matrix.one_apply]

theorem slRowTranslation_range_eq_firstRowRadical [Finite F] :
    (slRowTranslationHom (m := m) (F := F)).range = firstRowRadical m F := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact slRowTranslation_mem_firstRowRadical v.toAdd
  · intro g hg
    refine ⟨Multiplicative.ofAdd (fun j => rowPart m F g 0 j), Subtype.ext ?_⟩
    change fromBlocksFirst m F 1 (rowBlock (fun j => rowPart m F g 0 j)) 0 1 = _
    rw [coe_eq_fromBlocksFirst_of_mem_firstRow m F hg]
    congr 1

/-- The block Levi acts on the entire row parameter by right multiplication. -/
theorem slRowTranslation_mul_embedSucc (v : LineRow m F) (A : SL(m+1,F)) :
    slRowTranslation v * embedSucc m F A =
      embedSucc m F A * slRowTranslation
        (v ᵥ* (A : Matrix (Fin (m+1)) (Fin (m+1)) F)) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
    coe_embedSucc_eq_fromBlocksFirst m F A]
  change
    fromBlocksFirst m F 1 (rowBlock v) 0 1 * fromBlocksFirst m F 1 0 0 A =
      fromBlocksFirst m F 1 0 0 A * fromBlocksFirst m F 1 (rowBlock (v ᵥ* ↑A)) 0 1
  have hrow : rowBlock (v ᵥ* (A : Matrix (Fin (m+1)) (Fin (m+1)) F)) =
      rowBlock v * (A : Matrix (Fin (m+1)) (Fin (m+1)) F) := by
    ext i j
    rfl
  unfold fromBlocksFirst
  simp only [← map_mul,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hrow]

theorem slRowTranslation_pow_prime {p : ℕ} [CharP F p] (v : LineRow m F) :
    slRowTranslation v ^ p = 1 := by
  change (slRowTranslationHom (Multiplicative.ofAdd v)) ^ p = 1
  rw [← map_pow]
  have he : Multiplicative.ofAdd v ^ p = 1 := by
    change p • v = (0 : LineRow m F)
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]
  rw [he,map_one]

theorem projective_slRowTranslation_ne_one {v : LineRow m F} (hv : v ≠ 0) :
    LinearFlag.proj (m+2) F (slRowTranslation v) ≠ 1 := by
  intro h
  change QuotientGroup.mk' (LinearFlag.scalars (m+2) F) (slRowTranslation v) = 1 at h
  obtain ⟨z,_,hz⟩ := (QuotientGroup.eq_one_iff _).mp h
  apply hv
  ext j
  have he := congrArg (fun A : Matrix (Fin (m+2)) (Fin (m+2)) F => A 0 j.succ) hz
  simpa [Matrix.scalar_apply, Ne.symm (Fin.succ_ne_zero j)] using he

/-- The first coordinate line in the standard natural module. -/
def slFirstLine (m : ℕ) (F : Type) [Field F] : Submodule F (Fin (m+2) → F) :=
  Submodule.span F {Pi.single (0 : Fin (m+2)) 1}

theorem slFirstLine_finrank :
    Module.finrank F (slFirstLine m F) = 1 := by
  apply _root_.finrank_span_singleton
  intro h
  have he := congrFun h (0 : Fin (m+2))
  simp at he

/-- The concrete first-row radical is the canonical unipotent radical
of the first coordinate line, inside the standard special linear group. -/
theorem firstRowRadical_eq_unipotent_comap [Finite F] :
    firstRowRadical m F =
      (CFSG.LinearAlgebra.unipotentRadical (slFirstLine m F)).comap
        (Matrix.SpecialLinearGroup.toGL : SL(m+2,F) →* GL (Fin (m+2)) F) := by
  classical
  ext g
  rw [Subgroup.mem_comap, CFSG.LinearAlgebra.mem_unipotentRadical_iff,
    mem_rowRadical]
  let e : Fin (m+2) → F := Pi.single 0 1
  let M : Matrix (Fin (m+2)) (Fin (m+2)) F := g
  change (M 0 0 = 1 ∧ ∀ i j, i ≠ 0 → M i j = (1 : Matrix _ _ F) i j) ↔
    (∀ x, M *ᵥ x - x ∈ slFirstLine m F) ∧
      ∀ x ∈ slFirstLine m F, M *ᵥ x = x
  constructor
  · rintro ⟨h00,hrow⟩
    have hMe : M *ᵥ e = e := by
      ext i
      change (M *ᵥ Pi.single (0 : Fin (m+2)) 1) i = _
      rw [Matrix.mulVec_single_one]
      by_cases hi : i=0
      · subst i
        simpa only [e,Pi.single_eq_same,Matrix.col_apply] using h00
      · simpa only [e,Pi.single_eq_of_ne hi,Matrix.one_apply_ne hi,Matrix.col_apply] using hrow i 0 hi
    refine ⟨fun x => ?_, ?_⟩
    · apply Submodule.mem_span_singleton.mpr
      refine ⟨(M *ᵥ x - x) 0,?_⟩
      ext i
      by_cases hi : i=0
      · subst i
        simp [e]
      · have hgx : (M *ᵥ x) i = ((1 : Matrix _ _ F) *ᵥ x) i := by
          simp only [Matrix.mulVec,dotProduct]
          exact Finset.sum_congr rfl (fun j _ => congrArg (fun z : F => z * x j) (hrow i j hi))
        simp only [e,Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero,Pi.sub_apply,
          hgx,Matrix.one_mulVec,sub_self]
    · intro x hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [Matrix.mulVec_smul,hMe]
  · intro hg
    have hMe := hg.2 e (Submodule.mem_span_singleton_self _)
    refine ⟨?_,fun i j hi => ?_⟩
    · have he := congrFun hMe (0 : Fin (m+2))
      simpa only [e,Matrix.mulVec_single_one,Matrix.col_apply,Pi.single_eq_same] using he
    · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
        (hg.1 (Pi.single j (1 : F)))
      have hci := congrFun hc i
      have hMij : M i j = (Pi.single j (1 : F) : Fin (m+2) → F) i := by
        apply sub_eq_zero.mp
        simpa only [Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero,e,Pi.sub_apply,
          Matrix.mulVec_single_one,Matrix.col_apply] using hci.symm
      rw [hMij, ← Matrix.one_mulVec (Pi.single j (1 : F) : Fin (m+2) → F),
        Matrix.mulVec_single_one,Matrix.col_apply]

/-- Every element of the genuine line stabilizer normalizes its first-row radical. -/
theorem slFirstRow_normalized_by_stabilizer [Finite F]
    {g : SL(m+2,F)} (hg : g ∈ LinearFlag.stabilizer (slFirstLine m F)) :
    g ∈ Subgroup.normalizer (firstRowRadical m F : Set SL(m+2,F)) := by
  have hW : ∀ x ∈ slFirstLine m F, (g : Matrix (Fin (m+2)) (Fin (m+2)) F) *ᵥ x ∈ slFirstLine m F := by
    intro x hx
    let M := (g : Matrix (Fin (m+2)) (Fin (m+2)) F).mulVecLin
    have he : (slFirstLine m F).map M = slFirstLine m F := hg
    rw [← he]
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  have he := CFSG.LinearAlgebra.mem_normalizer_unipotentRadical
    (h := Matrix.SpecialLinearGroup.toGL g) hW
  rw [Subgroup.mem_normalizer_iff] at he ⊢
  intro x
  rw [firstRowRadical_eq_unipotent_comap,Subgroup.mem_comap,Subgroup.mem_comap,map_mul,map_mul,map_inv]
  exact he (Matrix.SpecialLinearGroup.toGL x)

end Row

section Cover

/-- Pull back the actual projective image to the standard special linear
group and apply the available Axiom central-section theorem. -/
theorem psl_higher_actual_odd_cover {G : Type*} [Group G]
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {K : Type} [Group K] (e : A.simpleSubgroup ≃* K)
    {n p f : ℕ} (hn : 3 ≤ n) (hp2 : p ≠ 2) (hsmall : p^f = 3 → 4 ≤ n)
    (hK : LieModel K .PSL n p f) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = p^f ∧
      ∃ (u : A.simpleSubgroup ≃* LinearFlag.projectiveSL n F)
        (b : SL(n,F) →* socleLift A),
        u.toMonoidHom.comp ((socleLiftProjection A).comp b) = LinearFlag.proj n F := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+1 := ⟨n-1,by omega⟩
  obtain ⟨F,_,_,hF,⟨e₀⟩⟩ := LinearCover.exists_mulEquiv_projectiveSL_of_lieModel hK
  have hp := hK.admissible.1
  have hf := hK.admissible.2.1
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ p^f := hp3.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hf)
  have hodd : Odd (p^f) := (hp.odd_of_ne_two hp2).pow
  let S := SL(k+1,F)
  let E := socleLift A
  let u := e.trans e₀
  let q := LinearFlag.proj (k+1) F
  let φ := u.toMonoidHom.comp (socleLiftProjection A)
  have hφ : Function.Surjective φ := u.surjective.comp (socleLiftProjection_surjective A)
  have hφker : φ.ker = (socleLiftProjection A).ker := by
    ext x
    exact u.map_eq_one_iff
  have hφc : φ.ker ≤ Subgroup.center E := hφker.symm ▸ socleLiftProjection_ker_central A
  let D := (q.comp (MonoidHom.fst S E)).eqLocus (φ.comp (MonoidHom.snd S E))
  let π : D →* S := (MonoidHom.fst S E).comp D.subtype
  have hπ : Function.Surjective π := by
    intro s
    obtain ⟨x,hx⟩ := hφ (q s)
    exact ⟨⟨(s,x),hx.symm⟩,rfl⟩
  have hπc : π.ker ≤ Subgroup.center D := by
    rintro ⟨⟨s,x⟩, h⟩ hker
    change q s = φ x at h
    change s = 1 at hker
    subst s
    have hx : x ∈ φ.ker := MonoidHom.mem_ker.mpr (by simpa using h.symm)
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    apply Prod.ext
    · change y.val.1 * 1 = 1 * y.val.1
      simp
    · exact Subgroup.mem_center_iff.mp (hφc hx) y.val.2
  obtain ⟨b,hb⟩ : ∃ b : S →* D, ∀ g, π (b g) = g := by
    by_cases he : p^f = 3
    · have hk : 3 ≤ k := by have := hsmall he; omega
      exact SLClosed.sl_exists_section_of_card_three hk (hF.trans he) hπ hπc
    · have hq : 5 ≤ Nat.card F := by
        obtain ⟨k,hk⟩ := hodd
        omega
      exact SLClosed.sl_exists_section_of_central (by omega) hq hπ hπc
  refine ⟨F,inferInstance,inferInstance,hF,u,(MonoidHom.snd S E).comp (D.subtype.comp b),
    MonoidHom.ext fun s => ?_⟩
  have he : q (π (b s)) = φ (b s).val.2 := (b s).property
  rw [hb] at he
  exact he.symm

end Cover

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
