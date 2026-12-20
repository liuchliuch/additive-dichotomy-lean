import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! A commutator carrying a large negative eigenspace forces the
involution inducing the binary orthogonal shear to move enough vectors. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module LinearMap

section

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]

private theorem end_rank_neg (Y : Module.End K M) : LinearMap.rank (-Y)=LinearMap.rank Y :=
  congrArg (fun S : Submodule K M => Module.rank K S) (LinearMap.range_neg Y)

private theorem end_rank_sub_le (X Y : Module.End K M) :
    LinearMap.rank (X-Y) ≤ LinearMap.rank X + LinearMap.rank Y := by
  calc
    LinearMap.rank (X-Y) = LinearMap.rank (X + -Y) :=
      congrArg (fun T : Module.End K M => LinearMap.rank T) (sub_eq_add_neg X Y)
    _ ≤ LinearMap.rank X + LinearMap.rank (-Y) := LinearMap.rank_add_le X (-Y)
    _ = LinearMap.rank X + LinearMap.rank Y :=
      congrArg (fun c : Cardinal => LinearMap.rank X + c) (end_rank_neg Y)

private theorem end_rank_eq_finrank (X : Module.End K M) :
    LinearMap.rank X=(finrank K (LinearMap.range X) : Cardinal) :=
  (Submodule.finrank_eq_rank K M (LinearMap.range X)).symm

private theorem involutive_commutator_identity
    (A B : Module.End K M) (hA : A*A = 1) (hB : B*B = 1) :
    A*B*A*B-1 = (((A-1)*B)-B*(A-1))*(A*B) := by
  calc
    _ = A*B*A*B - B*(A*A)*B := by rw [hA,mul_one,hB]
    _ = _ := by noncomm_ring

/-- The moved rank of the commutator of two involutions is at most
twice the moved rank of the first involution. -/
theorem involutive_commutator_moved_rank_le_twice
    (A B : Module.End K M) (hA : A*A = 1) (hB : B*B = 1) :
    finrank K (LinearMap.range (A*B*A*B-1)) ≤ 2*finrank K (LinearMap.range (A-1)) := by
  have h : LinearMap.rank (A*B*A*B-1) ≤
      LinearMap.rank (A-1) + LinearMap.rank (A-1) := calc
    _ = LinearMap.rank ((((A-1)*B)-B*(A-1))*(A*B)) :=
      congrArg (fun T : Module.End K M => LinearMap.rank T) (involutive_commutator_identity A B hA hB)
    _ ≤ LinearMap.rank (((A-1)*B)-B*(A-1)) :=
      LinearMap.rank_comp_le_left (A*B) (((A-1)*B)-B*(A-1))
    _ ≤ LinearMap.rank ((A-1)*B) + LinearMap.rank (B*(A-1)) := end_rank_sub_le _ _
    _ ≤ _ := add_le_add (LinearMap.rank_comp_le_left B (A-1))
      (LinearMap.rank_comp_le_right (A-1) B)
  simp only [end_rank_eq_finrank,← Nat.cast_add] at h
  have h' : finrank K (LinearMap.range (A*B*A*B-1)) ≤
      finrank K (LinearMap.range (A-1)) + finrank K (LinearMap.range (A-1)) := by exact_mod_cast h
  simpa only [two_mul] using h'

end

/-- A binary singular-plane count of at most six square tail sizes
puts the degree below seven halves of the tail size. -/
theorem binary_degree_lt_seven_halves_tail {m d : ℕ} (hm : 32 ≤ m)
    (hBound : d*(d-1)-2 ≤ 12*m^2) : 2*d < 7*m := by
  by_contra! hBig
  have hd : 100 ≤ d := by omega
  have hD : 2 ≤ d*(d-1) := by
    have h := Nat.mul_le_mul hd (show 99 ≤ d-1 by omega)
    omega
  have hSQ : 63*d^2 ≤ 64*(d*(d-1)-2) := by
    zify [show 1 ≤ d by omega,hD]
    have hd' : (100:ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg ((d:ℤ)-100)]
  have h' : 49*m^2 ≤ 4*d^2 := by
    calc
      _ = (7*m)*(7*m) := by ring
      _ ≤ (2*d)*(2*d) := Nat.mul_le_mul hBig hBig
      _ = _ := by ring
  have h'' : 3087*m^2 ≤ 3072*m^2 := calc
    _ = 63*(49*m^2) := by ring
    _ ≤ 63*(4*d^2) := Nat.mul_le_mul_left _ h'
    _ = 4*(63*d^2) := by ring
    _ ≤ 4*(64*(d*(d-1)-2)) := Nat.mul_le_mul_left _ hSQ
    _ = 256*(d*(d-1)-2) := by ring
    _ ≤ 256*(12*m^2) := Nat.mul_le_mul_left _ hBound
    _ = _ := by ring
  have hNum := Nat.le_of_mul_le_mul_right h'' (show 0 < m^2 by positivity)
  omega

/-- The two nonzero point-radical shells cannot both occur, and either
one must occur with multiplicity one, within the binary moment degree bound. -/
theorem binary_shells_cannot_both_occur {m d u v : ℕ} (hm : 16 ≤ m)
    (hd : 2*d < 7*m) (hu : 15*m ≤ 8*(u+1)) (hv : 15*m ≤ 8*(v+1)) :
    ¬u+v ≤ d := by omega

/-- The three images of a rank-one weight already exceed the entire
positive sector after the common long root has extracted a full tail. -/
theorem binary_rank_one_weight_count_exceeds_positive_sector {m d w : ℕ}
    (hm : 16 ≤ m) (hd : 8*d ≤ 17*m) (hw : 15*m ≤ 32*(w+1)) :
    ¬3*w ≤ d-m := by omega

/-- The contribution of the whole positive sector and a quarter of the
negative sector exceeds the negative rank of the common long root. -/
theorem binary_shear_rank_contradiction {m d n : ℕ}
    (hm : 16 ≤ m) (hd : 15*m ≤ 8*(d+1))
    (hn : m ≤ 4*n) (hTotal : d-m+n ≤ m) : False := by
  omega

end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
