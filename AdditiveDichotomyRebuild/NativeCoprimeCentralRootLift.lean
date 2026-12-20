import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-! A central extension whose kernel is prime to (p) has unique literal
lifts of elements of exponent (p), and these lifts respect every
elementary abelian root subgroup. -/
namespace AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift

open scoped commutatorElement

section
variable {E Q : Type*} [Group E] [Group Q] {π : E →* Q}
variable (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
variable {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime p (Nat.card π.ker))

include hc in
private theorem eq_one_of_pow_mem_ker {x : E} (hx : x ∈ π.ker) (hxp : x ^ p = 1) :
    x = 1 := by
  have hm : x ^ Nat.card π.ker = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : π.ker)))
  have he := Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hxp)
    (orderOf_dvd_of_pow_eq_one hm)
  exact orderOf_eq_one_iff.mp he

include hC hc in
/-- Any two lifts of the same element with exponent dividing (p)
are equal. -/
theorem unique_pow_lift {a b : E} (hab : π a = π b) (ha : a ^ p = 1) (hb : b ^ p = 1) :
    a = b := by
  have hz : a * b⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv,hab,mul_inv_cancel]
  have hcomm : Commute (a*b⁻¹) b := (Subgroup.mem_center_iff.mp (hC hz) b).symm
  have hpow : (a*b⁻¹)^p = 1 := by
    have h := hcomm.mul_pow p
    rw [inv_mul_cancel_right,ha,hb,mul_one] at h
    exact h.symm
  exact mul_inv_eq_one.mp (eq_one_of_pow_mem_ker hc hz hpow)

include hπ hC hp hc in
/-- Every quotient element of exponent dividing (p) has a unique lift
of exponent dividing (p). -/
theorem existsUnique_pow_lift {x : Q} (hx : x ^ p = 1) :
    ∃! a : E, π a = x ∧ a ^ p = 1 := by
  let m := Nat.card π.ker
  obtain ⟨a,ha⟩ := hπ x
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hp.one_lt
  have hK : a^p ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow,ha,hx]
  let z := a^(m*b)
  have hz : π z = x := by
    change π (a^(m*b)) = x
    rw [map_pow,ha,← Nat.mod_add_div (m*b) p, pow_add, pow_mul,hx,one_pow,mul_one,hb,pow_one]
  have hz' : z ^ p = 1 := by
    have hm := congrArg Subtype.val (pow_card_eq_one' (x := (⟨a^p,hK⟩ : π.ker)))
    change (a^p)^m = 1 at hm
    change (a^(m*b))^p = 1
    rw [← pow_mul, mul_comm (m*b) p, pow_mul, pow_mul,hm,one_pow]
  exact ⟨z,⟨hz,hz'⟩,fun y hy => unique_pow_lift hC hc (hy.1.trans hz.symm) hy.2 hz'⟩

include hC hc in
/-- Product of commuting quotient roots lifts as an ordinary product
when the two lifts have exponent dividing (p). -/
theorem commute_of_pow_lifts {a b : E}
    (hab : Commute (π a) (π b)) (ha : a ^ p = 1) : Commute a b := by
  have hk : ⁅a,b⁆ ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_commutatorElement]
    exact hab.commutator_eq
  have hz : Commute a ⁅a,b⁆ := Subgroup.mem_center_iff.mp (hC hk) a
  have hp' : ⁅a,b⁆ ^ p = 1 := by
    rw [hz.commutatorElement_pow_left p,ha,commutatorElement_one_left]
  exact (commutatorElement_eq_one_iff_mul_comm.mp (eq_one_of_pow_mem_ker hc hk hp'))

section Root
variable {C : Type*} [CommGroup C] (ι : C →* Q) (hpow : ∀ x : C, x ^ p = 1)

private noncomputable def rootLift (x : C) : E :=
  (existsUnique_pow_lift hπ hC hp hc (show ι x ^ p = 1 by rw [← map_pow,hpow,map_one])).exists.choose

private theorem rootLift_spec (x : C) :
    π (rootLift hπ hC hp hc ι hpow x) = ι x ∧ rootLift hπ hC hp hc ι hpow x ^ p = 1 :=
  (existsUnique_pow_lift hπ hC hp hc (show ι x ^ p = 1 by rw [← map_pow,hpow,map_one])).exists.choose_spec

/-- Restricting to an elementary abelian root subgroup produces a
canonical ordinary group homomorphism into the given central extension. -/
noncomputable def liftRootHom : C →* E where
  toFun := rootLift hπ hC hp hc ι hpow
  map_one' := by
    have h := rootLift_spec hπ hC hp hc ι hpow 1
    exact unique_pow_lift hC hc (h.1.trans (by rw [map_one, map_one])) h.2 (one_pow _)
  map_mul' x y := by
    let l := rootLift hπ hC hp hc ι hpow
    have H (w : C) : π (l w) = ι w ∧ l w ^ p = 1 := rootLift_spec hπ hC hp hc ι hpow w
    have hEq : π (l (x*y)) = π (l x*l y) := calc
      π (l (x*y)) = ι (x*y) := (H (x*y)).1
      _ = ι x * ι y := ι.map_mul _ _
      _ = π (l x*l y) := by rw [map_mul,(H x).1,(H y).1]
    have hcomm : Commute (l x) (l y) := by
      apply commute_of_pow_lifts hC hc _ (H x).2
      rw [(H x).1,(H y).1]
      exact (Commute.all x y).map ι
    exact unique_pow_lift hC hc hEq (H (x*y)).2
      ((hcomm.mul_pow p).trans (by rw [(H x).2,(H y).2,mul_one]))

/-- The lift has the specified projection and exponent at each root. -/
theorem liftRootHom_spec (x : C) :
    π (liftRootHom hπ hC hp hc ι hpow x) = ι x ∧ liftRootHom hπ hC hp hc ι hpow x ^ p = 1 :=
  rootLift_spec hπ hC hp hc ι hpow x

end Root
end
end AdditiveDichotomyRebuild.NativeCoprimeCentralRootLift
