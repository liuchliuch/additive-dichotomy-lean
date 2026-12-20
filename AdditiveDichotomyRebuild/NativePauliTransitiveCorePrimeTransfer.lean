import AdditiveDichotomyRebuild.NativePauliTransitiveCoreSemilinear
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

/-! In prime half-dimension, a normal subgroup of the predicted outer
index is itself transitive: its index is coprime to the number of
nonzero Pauli labels. This does not assume a natural-module identification. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A normal subgroup with index coprime to the size of a transitive set
already acts transitively on that set. -/
theorem normal_pretransitive_of_coprime_index {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (N : Subgroup G) [N.Normal]
    (hcop : Nat.Coprime N.index (Nat.card X)) : MulAction.IsPretransitive N X := by
  constructor
  intro x y
  let S := MulAction.stabilizer G x
  have hS : S.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x
  have hind : (N ⊔ S).index = 1 := Nat.eq_one_of_dvd_coprimes hcop
    (Subgroup.index_dvd_of_le le_sup_left) (hS ▸ Subgroup.index_dvd_of_le le_sup_right)
  have htop : N ⊔ S = ⊤ := Subgroup.index_eq_one.mp hind
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G x y
  obtain ⟨n,hn,s,hs,hns⟩ := Subgroup.mem_sup_of_normal_left.mp (show g ∈ N ⊔ S by rw [htop]; trivial)
  have hs' : s • x = x := MulAction.mem_stabilizer_iff.mp hs
  exact ⟨⟨n,hn⟩,by change n • x = y; rw [← hs',← mul_smul,hns,hg]⟩

/-- Fermat's identity gives `2^(2*d)-1 ≡ 3 (mod d)`, which is nonzero
when `d` is an odd prime greater than three. -/
theorem prime_coprime_binary_nonzero_card {d : ℕ} (hp : d.Prime) (hd : 3 < d) :
    Nat.Coprime d (2^(2*d)-1) := by
  let : Fact d.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (2^(2*d)-1) d).mpr h
  have hb : 1 ≤ (2:ℕ)^(2*d) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hb,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.mul_comm 2 d,pow_mul,ZMod.pow_card] at hz
  have hz' : ((3:ℕ) : ZMod d) = 0 := by linear_combination hz
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 d).mp hz'))

/-- The punctured binary `2*d`-dimensional module has the required
cardinality on its literal nonzero elements. -/
theorem card_nonzero_binary_space {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {d : ℕ} (hV : finrank (ZMod 2) V = 2*d) :
    Nat.card {v : V // v ≠ 0} = 2^(2*d)-1 := by
  classical
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fintype V := Fintype.ofFinite V
  have hc : Fintype.card V = 2^(2*d) := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hV]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun v : V => v = 0),hc]
  have hone : Fintype.card {x : V // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0,rfl⟩,fun x => Subtype.ext x.property⟩
  rw [hone]

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
