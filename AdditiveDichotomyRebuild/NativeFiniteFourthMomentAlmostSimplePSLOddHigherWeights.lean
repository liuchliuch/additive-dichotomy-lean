import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSLOddHigherGeometry
import CFSG.CharacterTheory.DefectZeroSylow.Spherical
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The nonzero Fourier spaces of the line radical have the same
positive dimension under the actual block Levi action. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LieType.SpecialLinear CFSG.RankThree.GF2n.Stroth80
open CFSG.Assembly.LowTwoRank CFSG.Open.StatedAPI Matrix Module AddChar
open scoped Matrix MatrixGroups BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {F : Type} [Field F] [Fintype F] {m : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private def rowAddChar (ψ : AddChar F ℂ) (w : LineRow m F) : AddChar (LineRow m F) ℂ :=
  ψ.compAddMonoidHom
    { toFun := fun v => v ⬝ᵥ w
      map_zero' := _root_.zero_dotProduct _
      map_add' := fun x y => _root_.add_dotProduct x y w }

private theorem rowAddChar_nontrivial (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    {w : LineRow m F} (hw : w ≠ 0) : rowAddChar ψ w ≠ 1 := by
  classical
  intro h
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! hzero
    exact hw (funext hzero)
  apply hψ hj
  ext t
  have ht := congrArg (fun η : AddChar (LineRow m F) ℂ => η (Pi.single j t)) h
  change ψ ((Pi.single j t) ⬝ᵥ w) = 1 at ht
  simpa only [_root_.single_dotProduct,AddChar.mulShift_apply,AddChar.one_apply,mul_comm] using ht

/-- The unweighted average in the actual representation. -/
def slRowAverage (σ : SL(m+2,F) →* Module.End ℂ V) : Module.End ℂ V :=
  (Fintype.card (LineRow m F) : ℂ)⁻¹ • ∑ v : LineRow m F, σ (slRowTranslation v)

/-- The projector for one literal additive row character. -/
def slRowFourier (σ : SL(m+2,F) →* Module.End ℂ V) (w : LineRow m F) : Module.End ℂ V :=
  (Fintype.card (LineRow m F) : ℂ)⁻¹ • ∑ t : LineRow m F,
    AddChar.FiniteField.primitiveChar_to_Complex F (-(t ⬝ᵥ w)) • σ (slRowTranslation t)

/-- The block Levi transports the literal Fourier projections. -/
theorem slRowFourier_mul_embedSucc (σ : SL(m+2,F) →* Module.End ℂ V)
    (A : SL(m+1,F)) (w : LineRow m F) :
    slRowFourier σ ((A : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ w) * σ (embedSucc m F A) =
      σ (embedSucc m F A) * slRowFourier σ w := by
  classical
  let I := LineRow m F
  let C : ℂ := Fintype.card I
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  let T (x : I) := σ (slRowTranslation x)
  let P := slRowFourier σ
  have hMoveLevi (A : SL(m+1,F)) (v : I) :
      T v * σ (embedSucc m F A) =
        σ (embedSucc m F A) * T (v ᵥ* (A : Matrix (Fin (m+1)) (Fin (m+1)) F)) := by
    simp only [T,← map_mul,slRowTranslation_mul_embedSucc]
  let B : Matrix (Fin (m+1)) (Fin (m+1)) F := A
  let B' : Matrix (Fin (m+1)) (Fin (m+1)) F := (A⁻¹ : SL(m+1,F))
  let e : Equiv.Perm I :=
    { toFun := fun x => x ᵥ* B
      invFun := fun x => x ᵥ* B'
      left_inv := fun x => by
        change (x ᵥ* B) ᵥ* B' = x
        rw [Matrix.vecMul_vecMul, show B * B' = 1 from by
          change ((A * A⁻¹ : SL(m+1,F)) : Matrix (Fin (m+1)) (Fin (m+1)) F) = _
          rw [mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one],Matrix.vecMul_one]
      right_inv := fun x => by
        change (x ᵥ* B') ᵥ* B = x
        rw [Matrix.vecMul_vecMul, show B' * B = 1 from by
          change ((A⁻¹ * A : SL(m+1,F)) : Matrix (Fin (m+1)) (Fin (m+1)) F) = _
          rw [inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one],Matrix.vecMul_one] }
  let H := σ (embedSucc m F A)
  let H' := σ ((embedSucc m F A)⁻¹)
  have hHH' : H*H'=1 := by dsimp only [H,H']; rw [← map_mul,mul_inv_cancel,map_one]
  have hH'H : H'*H=1 := by dsimp only [H,H']; rw [← map_mul,inv_mul_cancel,map_one]
  have hE : P (B *ᵥ w) * H = H * P w := by
    change (C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ (B *ᵥ w))) • T x) * H =
      H * (C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x)
    rw [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
    simp_rw [smul_mul_assoc,mul_smul_comm,Matrix.dotProduct_mulVec,
      show ∀ x : I, T x*H=H*T (e x) from hMoveLevi A]
    exact congrArg (fun X : Module.End ℂ V => C⁻¹ • X)
      (e.bijective.sum_comp (fun x : I => ψ (-(x ⬝ᵥ w)) • (H*T x)))
  exact hE

/-- The actual Fourier weight dimensions have one common positive
multiplicity on the nonzero weights. The remaining multiplicity is that
of the unweighted row average. -/
theorem slRow_degree_and_weight_ranks
    (hm : 1 ≤ m) (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1) :
    ∃ k a : ℕ, 0 < k ∧ ((Fintype.card F)^(m+1)-1)*k+a = finrank ℂ V ∧
      (slRowAverage σ = 0 → a = 0) ∧
      (∀ w : LineRow m F, w ≠ 0 → finrank ℂ (slRowFourier σ w).range = k) ∧
      ∀ w : LineRow m F, w ≠ 0 → ∃ x : V, x ≠ 0 ∧ ∀ t : LineRow m F,
        σ (slRowTranslation t) x =
          AddChar.FiniteField.primitiveChar_to_Complex F (t ⬝ᵥ w) • x := by
  classical
  let I := LineRow m F
  let C : ℂ := Fintype.card I
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let T (x : I) := σ (slRowTranslation x)
  have hT (x y : I) : T (x+y) = T x*T y := by
    dsimp only [T]
    rw [slRowTranslation_add,map_mul]
  have hT0 : T 0 = 1 := by simp [T]
  let P (w : I) : Module.End ℂ V := C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x
  have hsum (w : I) : (∑ x : I, ψ (-(x ⬝ᵥ w))) = if w=0 then C else 0 := by
    by_cases hw : w=0
    · subst w
      simp [C, AddChar.map_zero_eq_one]
    · have h := AddChar.sum_eq_zero_of_ne_one (rowAddChar_nontrivial ψ hψ (neg_ne_zero.mpr hw))
      change (∑ x : I, ψ (x ⬝ᵥ -w)) = 0 at h
      rw [ite_eq_right hw]
      calc
        _ = ∑ x : I, ψ (x ⬝ᵥ -w) := by
          apply Finset.sum_congr rfl
          intro x _
          exact congrArg ψ (_root_.dotProduct_neg x w).symm
        _ = 0 := h
  have hPsum : ∑ w : I, P w = 1 := by
    change (∑ w : I, C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x) = _
    rw [← Finset.smul_sum,Finset.sum_comm]
    have hsum' (x : I) : (∑ w : I, ψ (-(x ⬝ᵥ w))) = if x=0 then C else 0 := by
      calc
        _ = ∑ w : I, ψ (-(w ⬝ᵥ x)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [_root_.dotProduct_comm x w]
        _ = _ := hsum x
    simp_rw [← Finset.sum_smul,hsum']
    rw [Finset.sum_eq_single (0 : I)]
    · rw [if_pos rfl,hT0,smul_smul,inv_mul_cancel₀ hC,one_smul]
    · intro x _ hx
      simp [hx]
    · simp
  have hMove (u w : I) : T u * P w = ψ (u ⬝ᵥ w) • P w := by
    have hscale (x : I) :
        ψ (u ⬝ᵥ w) * ψ (-((u+x) ⬝ᵥ w)) = ψ (-(x ⬝ᵥ w)) := by
      rw [← AddChar.map_add_eq_mul, _root_.add_dotProduct]
      congr 1
      ring
    have he : (∑ x : I, ψ (-((u+x) ⬝ᵥ w)) • T (u+x)) =
        ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x :=
      (Equiv.addLeft u).bijective.sum_comp (fun x : I => ψ (-(x ⬝ᵥ w)) • T x)
    change T u * (C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x) = _
    rw [mul_smul_comm,Finset.mul_sum]
    simp_rw [mul_smul_comm,← hT]
    calc
      _ = C⁻¹ • (ψ (u ⬝ᵥ w) • ∑ x : I, ψ (-((u+x) ⬝ᵥ w)) • T (u+x)) := by
        congr 1
        rw [Finset.smul_sum]
        simp_rw [smul_smul,hscale]
      _ = ψ (u ⬝ᵥ w) • P w := by
        rw [he]
        change C⁻¹ • (ψ (u ⬝ᵥ w) • _) = ψ (u ⬝ᵥ w) • (C⁻¹ • _)
        rw [smul_smul,smul_smul,mul_comm]
  have hIdem (w : I) : P w * P w = P w := by
    change (C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ w)) • T x) * P w = P w
    rw [smul_mul_assoc,Finset.sum_mul]
    simp_rw [smul_mul_assoc,hMove,smul_smul,← AddChar.map_add_eq_mul,neg_add_cancel,
      AddChar.map_zero_eq_one,one_smul]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      show (Fintype.card I : ℂ) = C from rfl, inv_mul_cancel₀ hC,one_smul]
  have hTraceLevi (A : SL(m+1,F)) (w : I) :
      LinearMap.trace ℂ V (P ((A : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ w)) =
        LinearMap.trace ℂ V (P w) := by
    let H := σ (embedSucc m F A)
    let H' := σ ((embedSucc m F A)⁻¹)
    have hHH' : H*H'=1 := by dsimp only [H,H']; rw [← map_mul,mul_inv_cancel,map_one]
    have hH'H : H'*H=1 := by dsimp only [H,H']; rw [← map_mul,inv_mul_cancel,map_one]
    have hE : P ((A : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ w)*H = H*P w :=
      slRowFourier_mul_embedSucc σ A w
    have hEq : P ((A : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ w) = H * P w * H' := by
      rw [← hE,mul_assoc,hHH',mul_one]
    rw [hEq,LinearMap.trace_mul_cycle,hH'H,one_mul]
  let r (w : I) := finrank ℂ (LinearMap.range (P w))
  have hrTrace (w : I) : LinearMap.trace ℂ V (P w) = (r w : ℂ) :=
    CFSG.DefectZeroSylow.trace_eq_finrank_range_of_mul_self (hIdem w)
  have htrans {v w : I} (hv : v ≠ 0) (hw : w ≠ 0) : r v = r w := by
    obtain ⟨g,hg,hgv⟩ := exists_statedSL_mulVec_eq_of_ne_zero (by omega : 2 ≤ m+1) hv hw
    let A : SL(m+1,F) := ⟨g.val, det_of_mem_statedSL hg⟩
    have h := hTraceLevi A v
    change LinearMap.trace ℂ V (P ((g : Matrix (Fin (m+1)) (Fin (m+1)) F) *ᵥ v)) = _ at h
    rw [hgv,hrTrace,hrTrace] at h
    exact (Nat.cast_injective h).symm
  have hdim : ∑ w : I, r w = finrank ℂ V := by
    have he := congrArg (LinearMap.trace ℂ V) hPsum
    rw [map_sum,LinearMap.trace_one] at he
    simp_rw [hrTrace] at he
    exact_mod_cast he
  obtain ⟨w₀,hw₀,hPw₀⟩ : ∃ w : I, w ≠ 0 ∧ P w ≠ 0 := by
    by_contra! h
    have he : P 0 = 1 := by
      rw [Finset.sum_eq_single (0 : I)] at hPsum
      · exact hPsum
      · intro w _ hw
        exact h w hw
      · simp
    obtain ⟨t,ht⟩ := hn
    apply ht
    have hx := hMove t (0 : I)
    simpa only [he,_root_.dotProduct_zero,AddChar.map_zero_eq_one,mul_one,one_smul] using hx
  have hr0 : 0 < r w₀ := by
    obtain ⟨x,hx⟩ : ∃ x : V, P w₀ x ≠ 0 := by
      by_contra! he
      exact hPw₀ (LinearMap.ext he)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨P w₀ x,LinearMap.mem_range_self _ _⟩,fun h => hx (congrArg Subtype.val h)⟩
  have hsumr : ∑ w ∈ Finset.univ.erase (0 : I), r w = (Fintype.card I - 1)*r w₀ := by
    calc
      _ = ∑ _w ∈ Finset.univ.erase (0 : I), r w₀ := by
        apply Finset.sum_congr rfl
        intro w hw
        exact htrans (Finset.mem_erase.mp hw).1 hw₀
      _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have hd' : (Fintype.card I - 1)*r w₀ + r 0 = finrank ℂ V := by
    rw [← hsumr, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact hdim
  have hCI : Fintype.card I = (Fintype.card F)^(m+1) := by simp [I, LineRow]
  refine ⟨r w₀,r 0,hr0,?_,?_,?_,?_⟩
  · rwa [← hCI]
  · intro hAvg
    have hP0 : P 0 = slRowAverage σ := by
      change (C⁻¹ • ∑ x : I, ψ (-(x ⬝ᵥ (0 : I))) • T x) = C⁻¹ • ∑ x : I, T x
      simp only [_root_.dotProduct_zero,neg_zero,AddChar.map_zero_eq_one,one_smul]
    simp [r,hP0,hAvg]
  · exact fun w hw => htrans hw hw₀
  · intro w hw
    have hpos : 0 < r w := by rw [htrans hw hw₀]; exact hr0
    obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨x,hx⟩ := y.property
    refine ⟨y.val,fun h => hy (Subtype.ext h),fun t => ?_⟩
    have h := DFunLike.congr_fun (hMove t w) x
    change T t (P w x) = ψ (t ⬝ᵥ w) • P w x at h
    rw [hx] at h
    exact h

/-- The common nonzero Fourier multiplicity also gives an actual
eigenvector in every nonzero weight. -/
theorem slRow_degree_and_nonzero_weights
    (hm : 1 ≤ m) (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1) :
    ∃ k a : ℕ, 0 < k ∧ ((Fintype.card F)^(m+1)-1)*k+a = finrank ℂ V ∧
      (slRowAverage σ = 0 → a = 0) ∧
      ∀ w : LineRow m F, w ≠ 0 → ∃ x : V, x ≠ 0 ∧ ∀ t : LineRow m F,
        σ (slRowTranslation t) x =
          AddChar.FiniteField.primitiveChar_to_Complex F (t ⬝ᵥ w) • x := by
  obtain ⟨k,a,hk,hD,hAvg,_,hW⟩ := slRow_degree_and_weight_ranks hm σ hn
  exact ⟨k,a,hk,hD,hAvg,hW⟩

/-- In the minimum row degree the actual nonzero projectors have rank one. -/
theorem slRow_weight_rank_one_of_minimum
    (hm : 1 ≤ m) (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1)
    (hD : finrank ℂ V = (Fintype.card F)^(m+1)-1)
    {w : LineRow m F} (hw : w ≠ 0) : finrank ℂ (slRowFourier σ w).range = 1 := by
  obtain ⟨k,a,hk,hDim,_,hRanks,_⟩ := slRow_degree_and_weight_ranks hm σ hn
  rw [hRanks w hw]
  by_contra h
  let x := (Fintype.card F)^(m+1)-1
  have hx : 0 < x := by
    apply Nat.sub_pos_of_lt
    exact one_lt_pow₀ Fintype.one_lt_card (by omega)
  have hMul := Nat.mul_le_mul_left x (show 2 ≤ k by omega)
  change x*k+a = finrank ℂ V at hDim
  change finrank ℂ V = x at hD
  omega

/-- The common nonzero Fourier multiplicity and the unweighted average. -/
theorem slRow_degree_data
    (hm : 1 ≤ m) (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1) :
    ∃ k a : ℕ, 0 < k ∧ ((Fintype.card F)^(m+1)-1)*k+a = finrank ℂ V ∧
      (slRowAverage σ = 0 → a = 0) := by
  obtain ⟨k,a,hk,hDim,hAvg,_⟩ := slRow_degree_and_nonzero_weights hm σ hn
  exact ⟨k,a,hk,hDim,hAvg⟩

/-- A represented line radical supplies the full degree lower bound over
any finite defining field. -/
theorem slRow_degree_lower (hm : 1 ≤ m) (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1) :
    (Fintype.card F)^(m+1)-1 ≤ finrank ℂ V := by
  obtain ⟨k,a,hk,hDim,_⟩ := slRow_degree_data hm σ hn
  rw [← hDim]
  have hmul : (Fintype.card F)^(m+1)-1 ≤ ((Fintype.card F)^(m+1)-1)*k := by
    simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left ((Fintype.card F)^(m+1)-1) (show 1 ≤ k by omega))
  exact hmul.trans (Nat.le_add_right _ _)

/-- If the degree and field order are odd, the trivial weight occurs as well. -/
theorem slRow_degree_and_average_of_odd
    (hq : Odd (Fintype.card F)) (hm : 1 ≤ m)
    (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1)
    (hd : Odd (finrank ℂ V)) :
    (Fintype.card F)^(m+1)-1 ≤ finrank ℂ V ∧ slRowAverage σ ≠ 0 := by
  refine ⟨slRow_degree_lower hm σ hn,?_⟩
  intro hAvg
  obtain ⟨k,a,hk,hDim,ha⟩ := slRow_degree_data hm σ hn
  rw [ha hAvg,add_zero] at hDim
  have hEven : Even ((Fintype.card F)^(m+1)-1) := Nat.Odd.sub_odd hq.pow odd_one
  exact (Nat.not_even_iff_odd.mpr hd) (hDim ▸ hEven.mul_right k)

/-- A nonzero row average is nonscalar whenever the represented
translations act nontrivially. -/
theorem slRowAverage_not_scalar (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1)
    (hAvg : slRowAverage σ ≠ 0) (c : ℂ) :
    slRowAverage σ ≠ c • (1 : Module.End ℂ V) := by
  intro h
  have hc : c ≠ 0 := by
    rintro rfl
    exact hAvg (by simpa only [zero_smul] using h)
  obtain ⟨t,ht⟩ := hn
  have hfix : σ (slRowTranslation t) * slRowAverage σ = slRowAverage σ := by
    unfold slRowAverage
    rw [mul_smul_comm,Finset.mul_sum]
    simp_rw [← map_mul,← slRowTranslation_add]
    exact congrArg ((Fintype.card (LineRow m F) : ℂ)⁻¹ • ·)
      ((Equiv.addLeft t).bijective.sum_comp (fun v : LineRow m F => σ (slRowTranslation v)))
  apply ht
  rw [h,mul_smul_comm,mul_one] at hfix
  exact smul_right_injective _ hc hfix


/-- The one-parameter subgroup of the line radical on coordinate `i`. -/
def slRootAverage (σ : SL(m+2,F) →* Module.End ℂ V) (i : Fin (m+1)) :
    Module.End ℂ V :=
  (Fintype.card F : ℂ)⁻¹ • ∑ t : F, σ (slRowTranslation (Pi.single i t))

/-- A single root subgroup has both a nonzero fixed weight and a
nontrivial weight, over every finite defining field. -/
theorem slRootAverage_nonscalar_of_row_action (hm : 1 ≤ m)
    (σ : SL(m+2,F) →* Module.End ℂ V)
    (hn : ∃ t : LineRow m F, σ (slRowTranslation t) ≠ 1)
    (i : Fin (m+1)) (c : ℂ) : slRootAverage σ i ≠ c • (1 : Module.End ℂ V) := by
  classical
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨_,_,_,_,_,hW⟩ := slRow_degree_and_nonzero_weights hm σ hn
  have h₀ : (Pi.single j (1:F) : LineRow m F) ≠ 0 :=
    Pi.single_ne_zero_iff.mpr one_ne_zero
  have h₁ : (Pi.single i (1:F) : LineRow m F) ≠ 0 :=
    Pi.single_ne_zero_iff.mpr one_ne_zero
  obtain ⟨x,hx,hX⟩ := hW _ h₀
  obtain ⟨y,hy,hY⟩ := hW _ h₁
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ ≠ 1 := by
    intro h
    apply (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
      (show (1:F) ≠ 0 by exact one_ne_zero)
    ext t
    simpa only [AddChar.mulShift_apply,one_mul] using DFunLike.congr_fun h t
  have hxFix (t : F) : σ (slRowTranslation (Pi.single i t)) x = x := by
    rw [hX,_root_.single_dotProduct,Pi.single_eq_of_ne hji.symm,
      mul_zero,AddChar.map_zero_eq_one,one_smul]
  have hyEig (t : F) : σ (slRowTranslation (Pi.single i t)) y = ψ t • y := by
    rw [hY,_root_.single_dotProduct,Pi.single_eq_same,mul_one]
  have hXavg : slRootAverage σ i x = x := by
    have hCard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [slRootAverage,LinearMap.smul_apply,LinearMap.sum_apply,hxFix,Finset.sum_const,
      Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hCard,one_smul]
  have hYavg : slRootAverage σ i y = 0 := by
    simp only [slRootAverage,LinearMap.smul_apply,LinearMap.sum_apply,hyEig,← Finset.sum_smul]
    rw [AddChar.sum_eq_zero_of_ne_one hψ,zero_smul,smul_zero]
  intro h
  rw [h,LinearMap.smul_apply,Module.End.one_apply] at hXavg hYavg
  have hc : c ≠ 0 := by
    rintro rfl
    exact hx (by simpa only [zero_smul] using hXavg.symm)
  exact hy ((smul_eq_zero.mp hYavg).resolve_left hc)

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
