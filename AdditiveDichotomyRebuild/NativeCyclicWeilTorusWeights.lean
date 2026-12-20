import AdditiveDichotomyRebuild.NativeCyclicBlockCenterIncidence
import Mathlib.Data.Finset.Prod

/-! A permutation-stable family of at most n nonzero characters of the
sum-zero torus consists of the coordinate characters with one common scale. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open scoped BigOperators

noncomputable section

variable {n : ℕ}

abbrev TorusWeight (n : ℕ) := sumZero n →ₗ[ZMod 3] ZMod 3

def coordinateWeight (i : Fin n) : TorusWeight n :=
  (LinearMap.proj i).comp (sumZero n).subtype

def coefficientsWeight (c : Exponents n) : TorusWeight n :=
  ∑ i : Fin n, c i • coordinateWeight i

theorem coordinateWeight_apply (i : Fin n) (t : sumZero n) :
    coordinateWeight i t = t.val i := rfl

theorem coefficientsWeight_apply (c : Exponents n) (t : sumZero n) :
    coefficientsWeight c t = ∑ i, c i * t.val i := by
  simp [coefficientsWeight, coordinateWeight_apply]

def coordinateDifference (i j : Fin n) : sumZero n :=
  ⟨Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3), by
    change (∑ k : Fin n, ((Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3)) : Exponents n) k) = 0
    simp [Pi.sub_apply, Finset.sum_sub_distrib]⟩

private theorem coefficientsWeight_difference (c : Exponents n) (i j : Fin n) :
    coefficientsWeight c (coordinateDifference i j) = c i - c j := by
  rw [coefficientsWeight_apply]
  simp only [coordinateDifference, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have ht (m : Fin n) : (∑ k : Fin n, c k * Pi.single (M := fun _ => ZMod 3) m 1 k) = c m := by
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    · simp
    · intro k _ hkm
      simp [Pi.single_eq_of_ne hkm]
  rw [ht,ht]

theorem coefficientsWeight_eq_iff (c d : Exponents n) :
    coefficientsWeight c = coefficientsWeight d ↔ ∃ a : ZMod 3, ∀ i, c i - d i = a := by
  constructor
  · intro h
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨j⟩ := hn
      refine ⟨c j - d j,fun i => ?_⟩
      have hi := congrArg (fun w : TorusWeight n => w (coordinateDifference i j)) h
      rw [coefficientsWeight_difference,coefficientsWeight_difference] at hi
      linear_combination hi
    · exact ⟨0,fun i => (hn ⟨i⟩).elim⟩
  · rintro ⟨a,ha⟩
    ext t
    rw [coefficientsWeight_apply,coefficientsWeight_apply,← sub_eq_zero,← Finset.sum_sub_distrib]
    simp_rw [← sub_mul,ha,← Finset.mul_sum]
    exact mul_eq_zero_of_right a t.property

theorem coefficientsWeight_surjective (hn : 0 < n) :
    Function.Surjective (coefficientsWeight (n := n)) := by
  intro w
  let j : Fin n := ⟨0,hn⟩
  refine ⟨fun i => w (coordinateDifference i j),?_⟩
  ext t
  rw [coefficientsWeight_apply]
  have he : t = ∑ i : Fin n, t.val i • coordinateDifference i j := by
    apply Subtype.ext
    funext k
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      coordinateDifference, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, show (∑ i, t.val i) = 0 from t.property, zero_mul, sub_zero,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
  conv_rhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem coefficientsWeight_constant_add (a : ZMod 3) (c : Exponents n) :
    coefficientsWeight (fun i => a + c i) = coefficientsWeight c :=
  (coefficientsWeight_eq_iff _ _).mpr ⟨a,fun _ => add_sub_cancel_right _ _⟩

theorem coefficientsWeight_single (i : Fin n) (a : ZMod 3) :
    coefficientsWeight (Pi.single i a) = a • coordinateWeight i := by
  ext t
  rw [coefficientsWeight_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [coordinateWeight_apply]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]

private theorem exists_wire_ne_four (hn : 5 ≤ n) (i j k l : Fin n) :
    ∃ m : Fin n, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  let S : Finset (Fin n) := {i,j,k,l}
  have hs : S.card ≤ 4 := Finset.card_le_four
  have hcard : S.card < (Finset.univ : Finset (Fin n)).card := by
    simpa using hs.trans_lt (show 4 < n by omega)
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨m, by simpa [S, not_or] using hm⟩

private theorem swapWeight_injective_on_color (hn : 5 ≤ n) (c : Exponents n) (a : ZMod 3) :
    Set.InjOn (fun p : Fin n × Fin n => coefficientsWeight (c ∘ Equiv.swap p.1 p.2))
      {p | c p.1 = a ∧ c p.2 ≠ a} := by
  intro p hp q hq he
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  change c i = a ∧ c j ≠ a at hp
  change c k = a ∧ c l ≠ a at hq
  have hij : i ≠ j := fun e => hp.2 (e ▸ hp.1)
  have hkl : k ≠ l := fun e => hq.2 (e ▸ hq.1)
  obtain ⟨b,hb⟩ := (coefficientsWeight_eq_iff _ _).mp he
  obtain ⟨m,hmi,hmj,hmk,hml⟩ := exists_wire_ne_four hn i j k l
  have hb0 : b = 0 := by
    simpa [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hmi hmj,
      Equiv.swap_apply_of_ne_of_ne hmk hml] using (hb m).symm
  have hfun (m : Fin n) : c (Equiv.swap i j m) = c (Equiv.swap k l m) :=
    sub_eq_zero.mp ((hb m).trans hb0)
  have hik : i = k := by
    by_contra hik
    have hil : i ≠ l := fun e => hq.2 (e ▸ hp.1)
    have hi := hfun i
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hik hil,hp.1] at hi
    exact hp.2 hi
  have hjl : j = l := by
    by_contra hjl
    have hjk : j ≠ k := fun e => hp.2 (e.symm ▸ hq.1)
    have hj := hfun j
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hjk hjl,hp.1] at hj
    exact hp.2 hj.symm
  exact Prod.ext hik hjl

/-- Transpositions that exchange a coordinate of one color with a coordinate
of another give distinct characters, even modulo constant coefficients. -/
private theorem color_bound (hn : 5 ≤ n) (c : Exponents n) (a : ZMod 3)
    (W : Finset (TorusWeight n)) (hW : W.card ≤ n)
    (hperm : ∀ π : Equiv.Perm (Fin n), coefficientsWeight (c ∘ π) ∈ W) :
    let S := Finset.univ.filter (fun i => c i = a)
    let U := Finset.univ.filter (fun i => c i ≠ a)
    S.card * U.card ≤ n := by
  classical
  intro S U
  let f := fun p : Fin n × Fin n => coefficientsWeight (c ∘ Equiv.swap p.1 p.2)
  have hi : Set.InjOn f (↑(S ×ˢ U) : Set (Fin n × Fin n)) := by
    apply (swapWeight_injective_on_color hn c a).mono
    intro p hp
    simpa [S,U] using hp
  have hsub : (S ×ˢ U).image f ⊆ W := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact hperm _
  calc
    S.card * U.card = (S ×ˢ U).card := (Finset.card_product _ _).symm
    _ = ((S ×ˢ U).image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ n := (Finset.card_le_card hsub).trans hW

private theorem singleton_color (hn : 5 ≤ n) (c : Exponents n)
    (W : Finset (TorusWeight n)) (hW : W.card ≤ n)
    (hw : coefficientsWeight c ≠ 0)
    (hperm : ∀ π : Equiv.Perm (Fin n), coefficientsWeight (c ∘ π) ∈ W) :
    ∃ (b : ZMod 3) (i : Fin n) (a : ZMod 3), a ≠ 0 ∧
      c = fun j => b + Pi.single (M := fun _ => ZMod 3) i a j := by
  classical
  have hnot : ¬ Function.Injective c := by
    intro hi
    have hcard := Fintype.card_le_of_injective c hi
    rw [Fintype.card_fin,ZMod.card] at hcard
    omega
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hnot
  let b := c i
  let S := Finset.univ.filter (fun l => c l = b)
  let U := Finset.univ.filter (fun l => c l ≠ b)
  have hsum : S.card + U.card = n := by
    simpa [S,U] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun l => c l = b)
  have hS : 2 ≤ S.card := by
    have hs : {i,j} ⊆ S := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [S,b]
      · have hlj := Finset.mem_singleton.mp hl
        subst l
        simp [S,b,hij]
    simpa [Finset.card_pair hne] using Finset.card_le_card hs
  have hU : U.card ≠ 0 := by
    intro he
    have he' := Finset.card_eq_zero.mp he
    apply hw
    have hz : coefficientsWeight (0 : Exponents n) = 0 := by
      ext t
      simp [coefficientsWeight_apply]
    rw [← hz]
    apply (coefficientsWeight_eq_iff c 0).mpr
    refine ⟨b,fun l => ?_⟩
    simpa [U] using (show l ∉ U from by rw [he']; simp)
  have hmul : S.card * U.card ≤ n := color_bound hn c b W hW hperm
  have hU₁ : U.card = 1 := by
    by_contra h
    have hs : S.card = (S.card - 2) + 2 := by omega
    have hu : U.card = (U.card - 2) + 2 := by omega
    have hprod : S.card * U.card =
        (S.card - 2) * (U.card - 2) + 2 * ((S.card - 2) + (U.card - 2)) + 4 := by
      conv_lhs => rw [hs,hu]
      ring
    omega
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp hU₁
  have hlb : c l ≠ b := by
    have hm : l ∈ U := by simp [hl]
    simpa [U] using hm
  refine ⟨b,l,c l - b,sub_ne_zero.mpr hlb,?_⟩
  funext m
  by_cases he : m = l
  · subst m
    simp
  · have hm : c m = b := by
      have hnot : m ∉ U := by simp [hl,he]
      simpa [U] using hnot
    simp [Pi.single_eq_of_ne he,hm]

theorem scaledCoordinateWeight_injective (hn : 5 ≤ n) {a : ZMod 3} (ha : a ≠ 0) :
    Function.Injective (fun j : Fin n => a • coordinateWeight j) := by
  intro j k he
  by_contra hjk
  obtain ⟨m,hmj,hmk,_,_⟩ := exists_wire_ne_four hn j k j k
  have hz := congrArg (fun w : TorusWeight n => w (coordinateDifference j m)) he
  simp [coordinateWeight_apply,coordinateDifference,Pi.single_eq_of_ne,
    hjk,Ne.symm hjk,hmj,Ne.symm hmj,hmk,Ne.symm hmk] at hz
  exact ha hz

/-- A nonzero represented character in an invariant family of cardinality
at most n forces that family to be precisely the scaled coordinate orbit. -/
theorem torusWeights_eq_coordinates (hn : 5 ≤ n)
    (W : Finset (TorusWeight n)) (hW : W.card ≤ n)
    (c : Exponents n) (hc : coefficientsWeight c ≠ 0)
    (hperm : ∀ π : Equiv.Perm (Fin n), coefficientsWeight (c ∘ π) ∈ W) :
    ∃ a : ZMod 3, a ≠ 0 ∧ ∀ w : TorusWeight n, w ∈ W ↔ ∃ i : Fin n, w = a • coordinateWeight i := by
  classical
  obtain ⟨b,i,a,ha,he⟩ := singleton_color hn c W hW hc hperm
  let U := Finset.univ.image (fun j : Fin n => a • coordinateWeight j)
  have hUW : U ⊆ W := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    have hj : c ∘ Equiv.swap i j = fun l => b + Pi.single (M := fun _ => ZMod 3) j a l := by
      funext l
      rw [Function.comp_apply,he]
      congr 1
      generalize hπ : Equiv.swap i j = π
      have hpi : π j = i := by rw [← hπ,Equiv.swap_apply_right]
      by_cases hl : l = j
      · subst l
        rw [hpi]
        simp
      · have hli : π l ≠ i := fun eq => hl (π.injective (eq.trans hpi.symm))
        simp [Pi.single_eq_of_ne hli,Pi.single_eq_of_ne hl]
    have hm := hperm (Equiv.swap i j)
    rwa [hj,coefficientsWeight_constant_add,coefficientsWeight_single] at hm
  have hUC : W.card ≤ U.card := by
    simpa [U,Finset.card_image_of_injective _ (scaledCoordinateWeight_injective hn ha)] using hW
  refine ⟨a,ha,fun w => ?_⟩
  rw [← Finset.eq_of_subset_of_card_le hUW hUC]
  simp [U,eq_comm]

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
