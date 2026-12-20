import AdditiveDichotomyRebuild.NativePauliTransitiveCoreActualSocle
import Mathlib.Algebra.Central.End
import Mathlib.Order.Atoms.Finite
import TauCeti.Algebra.CentralSimple.End
import TauCeti.Algebra.CentralSimple.TensorProduct
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-! The factor degrees of an absolutely irreducible finite-group action multiply
over the binary field. Work with the actual operator algebras of the factors. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module
open scoped TensorProduct BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
local notation "E" => Module.End k V

/-- Operators that preserve a specified subspace. -/
private def preserving (W : Submodule k V) : Subalgebra k E where
  carrier := {a | ∀ w ∈ W, a w ∈ W}
  zero_mem' := fun w _ => by simp
  one_mem' := fun _ hw => hw
  add_mem' ha hb := fun w hw => W.add_mem (ha w hw) (hb w hw)
  mul_mem' ha hb := fun w hw => ha _ (hb w hw)
  algebraMap_mem' c := fun w hw => W.smul_mem c hw

private theorem eq_top_of_all_operators {W : Submodule k V} (hW : W ≠ ⊥)
    (h : (⊤ : Subalgebra k E) ≤ preserving W) : W = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hx0
  rw [Submodule.eq_top_iff']
  intro y
  let f := φ.smulRight y
  have hf : f ∈ preserving W := h (Algebra.mem_top : f ∈ (⊤ : Subalgebra k E))
  have hyd := hf x hx
  change φ x • y ∈ W at hyd
  simpa only [hφ, one_smul] using hyd

/-- Commuting subalgebras that generate the endomorphism algebra are both
central. Their centers commute with the full endomorphism algebra. -/
theorem central_of_commuting_sup [FiniteDimensional k V]
    (A C : Subalgebra k E) (hAC : ∀ a : A, ∀ c : C, Commute a.val c.val)
    (hgen : A ⊔ C = ⊤) : Algebra.IsCentral k A := by
  constructor
  intro a ha
  have hA : a.val ∈ Subalgebra.centralizer k (A : Set E) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro b hb
    exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp ha) ⟨b,hb⟩)
  have hC : a.val ∈ Subalgebra.centralizer k (C : Set E) :=
    (Subalgebra.mem_centralizer_iff k).mpr fun c hc => (hAC a ⟨c,hc⟩).eq.symm
  have h : a.val ∈ Subalgebra.center k E := by
    rw [← Subalgebra.centralizer_univ, ← Algebra.coe_top (R := k) (A := E), ← hgen, Subalgebra.centralizer_coe_sup]
    exact ⟨hA,hC⟩
  obtain ⟨c,hc⟩ := (Algebra.IsCentral.mem_center_iff k).mp h
  exact Algebra.mem_bot.mpr ⟨c, Subtype.ext hc.symm⟩

/-- A commuting complement makes any simple constituent of the restricted
action faithful on its factor algebra. Double centralizer and Schur's
lemma then make the factor algebra simple. -/
theorem simple_of_commuting_sup [Finite V] [Nontrivial V]
    (A C : Subalgebra k E) (hAC : ∀ a : A, ∀ c : C, Commute a.val c.val)
    (hgen : A ⊔ C = ⊤) : IsSimpleRing A := by
  classical
  let : Module A V := Module.compHom V A.val.toRingHom
  let : Finite (Submodule A V) := Finite.of_injective (fun W : Submodule A V => (W : Set V))
    SetLike.coe_injective
  obtain ⟨W,hW⟩ := IsAtomic.exists_atom (α := Submodule A V)
  let : IsSimpleModule A W := isSimpleModule_iff_isAtom.mpr hW
  let : Module A W := inferInstance
  let T := Submodule.span k (Set.range fun x : C × W => x.1.val x.2.val)
  have hAT : A ≤ preserving T := by
    intro a ha w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨c,u⟩,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨(c, ((⟨a,ha⟩ : A) • u : W)), ?_⟩
      exact congrArg (fun f : E => f u.val) (hAC ⟨a,ha⟩ c).eq.symm
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [map_add] using T.add_mem ihx ihy
    | smul r x hx ih => simpa only [map_smul] using T.smul_mem r ih
  have hCT : C ≤ preserving T := by
    intro c hc w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b,u⟩,rfl⟩ := hx
      exact Submodule.subset_span ⟨((⟨c,hc⟩ : C) * b, u), rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [map_add] using T.add_mem ihx ihy
    | smul r x hx ih => simpa only [map_smul] using T.smul_mem r ih
  have hT : T ≠ ⊥ := by
    intro hb
    obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.ne_bot
    have hwT : w ∈ T := Submodule.subset_span ⟨(1,⟨w,hw⟩),rfl⟩
    rw [hb, Submodule.mem_bot] at hwT
    exact hw0 hwT
  have htop : T = ⊤ := eq_top_of_all_operators hT (hgen ▸ sup_le hAT hCT)
  let : FaithfulSMul A W := ⟨fun {a b} h => by
    apply Subtype.ext
    ext w
    have hw : w ∈ T := htop.symm ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨c,u⟩,rfl⟩ := hx
      have h₀ : a.val u.val = b.val u.val := congrArg Subtype.val (h u)
      change (a.val * c.val) u.val = (b.val * c.val) u.val
      rw [(hAC a c).eq, (hAC b c).eq]
      exact congrArg (fun y => c.val y) h₀
    | zero => simp
    | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy]
    | smul r x hx ih => rw [map_smul, map_smul, ih]⟩
  let : DecidableEq (Module.End A W) := Classical.decEq _
  letI : DivisionRing (Module.End A W) := by
    exact @Module.End.instDivisionRing A A.toRing W W.addCommGroup _ _ _
  letI : Module (Module.End A W) W := by
    exact @Module.End.applyModule A W A.toSemiring W.addCommMonoid _
  let : Module.Finite (Module.End A W) W := Module.Finite.of_finite
  let : Nontrivial W := IsSimpleModule.nontrivial A W
  exact IsSimpleRing.of_ringEquiv (TauCeti.ringEquivEndEnd A W).symm
    (TauCeti.IsSimpleRing.moduleEnd (R := Module.End A W) (M := W))

/-- The multiplication of commuting central simple subalgebras identifies
their tensor product with the algebra they generate. -/
private def tensorSupEquiv [Nontrivial V] (A C : Subalgebra k E)
    [Algebra.IsCentral k A] [IsSimpleRing A] [Algebra.IsCentral k C] [IsSimpleRing C]
    (hAC : ∀ a : A, ∀ c : C, Commute a.val c.val) :
    (A ⊗[k] C) ≃ₐ[k] ↥(A ⊔ C) := by
  let m : (A ⊗[k] C) →ₐ[k] E := Algebra.TensorProduct.lift A.val C.val hAC
  let : IsSimpleRing (A ⊗[k] C) := TauCeti.IsSimpleRing.tensorProduct k A C
  have hm : Function.Injective m := by
    change Function.Injective (m.toRingHom : (A ⊗[k] C) →+* E)
    exact @RingHom.injective (A ⊗[k] C) E _ _ _ _ m.toRingHom
  have hr : m.range = A ⊔ C := by
    apply le_antisymm
    · rintro x ⟨z,rfl⟩
      change m z ∈ A ⊔ C
      induction z using TensorProduct.inductionOn with
      | tmul a c =>
        change (Algebra.TensorProduct.lift A.val C.val hAC) (a ⊗ₜ[k] c) ∈ _
        rw [Algebra.TensorProduct.lift_tmul]
        exact (A ⊔ C).mul_mem ((show A ≤ A ⊔ C from le_sup_left) a.property)
          ((show C ≤ A ⊔ C from le_sup_right) c.property)
      | add x y hx hy =>
        rw [map_add]
        exact (A ⊔ C).add_mem hx hy
    · apply sup_le
      · intro a ha
        exact ⟨⟨a,ha⟩ ⊗ₜ[k] (1 : C), by simp [m, Algebra.TensorProduct.lift_tmul]⟩
      · intro c hc
        exact ⟨(1 : A) ⊗ₜ[k] ⟨c,hc⟩, by simp [m, Algebra.TensorProduct.lift_tmul]⟩
  exact (AlgEquiv.ofInjective m hm).trans (Subalgebra.equivOfEq _ _ hr)

private theorem central_equiv {A B : Type*} [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] [Algebra.IsCentral k A] (e : A ≃ₐ[k] B) :
    Algebra.IsCentral k B where
  out x hx :=
    have ⟨c,hc⟩ := (show Algebra.IsCentral k A from inferInstance).1
      ((MulEquivClass.apply_mem_center_iff e.symm).mpr hx)
    ⟨c, by simpa [Algebra.ofId] using congrArg e hc⟩

/-- Degree multiplicativity for an arbitrary finite family of pairwise
commuting central simple subalgebras of the actual operator algebra. -/
theorem degree_finset_sup [FiniteDimensional k V] [Nontrivial V] {ι : Type*}
    [DecidableEq ι] (A : ι → Subalgebra k E)
    (hA : ∀ i, Algebra.IsCentral k (A i) ∧ IsSimpleRing (A i))
    (hcomm : Pairwise fun i j => ∀ a : A i, ∀ b : A j, Commute a.val b.val)
    (s : Finset ι) :
    Algebra.IsCentral k ↥(s.sup A) ∧ IsSimpleRing ↥(s.sup A) ∧
      TauCeti.Algebra.deg k ↥(s.sup A) = ∏ i ∈ s, TauCeti.Algebra.deg k (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    change Algebra.IsCentral k ↥(⊥ : Subalgebra k E) ∧ IsSimpleRing ↥(⊥ : Subalgebra k E) ∧
      TauCeti.Algebra.deg k ↥(⊥ : Subalgebra k E) = 1
    let e := Algebra.botEquiv k E
    exact ⟨central_equiv e.symm,
      IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance,
      (TauCeti.Algebra.deg_eq_of_algEquiv e).trans (TauCeti.Algebra.deg_self k)⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.prod_insert hi]
    let C := s.sup A
    change Algebra.IsCentral k ↥(A i ⊔ C) ∧ IsSimpleRing ↥(A i ⊔ C) ∧
      TauCeti.Algebra.deg k ↥(A i ⊔ C) = TauCeti.Algebra.deg k (A i) *
        ∏ j ∈ s, TauCeti.Algebra.deg k (A j)
    let : Algebra.IsCentral k (A i) := (hA i).1
    let : IsSimpleRing (A i) := (hA i).2
    let : Algebra.IsCentral k C := ih.1
    let : IsSimpleRing C := ih.2.1
    have hle : C ≤ Subalgebra.centralizer k (A i : Set E) := by
      apply Finset.sup_le
      intro j hj c hc
      exact (Subalgebra.mem_centralizer_iff k).mpr fun a ha =>
        (hcomm (show i ≠ j from fun e => hi (e.symm ▸ hj)) ⟨a,ha⟩ ⟨c,hc⟩).eq
    let e := tensorSupEquiv (A i) C (fun a c =>
      ((Subalgebra.mem_centralizer_iff k).mp (hle c.property)) a.val a.property)
    let : IsSimpleRing (A i ⊗[k] C) := TauCeti.IsSimpleRing.tensorProduct k (A i) C
    let : Algebra.IsCentral k (A i ⊗[k] C) := TauCeti.Algebra.IsCentral.tensorProduct k (A i) C
    have hs : IsSimpleRing (A i ⊗[k] C) := inferInstance
    refine ⟨central_equiv e, IsSimpleRing.of_ringEquiv
      (e.toRingEquiv : (A i ⊗[k] C) ≃+* ↥(A i ⊔ C)) hs, ?_⟩
    have hd : TauCeti.Algebra.deg k ↥(A i ⊔ C) = TauCeti.Algebra.deg k (A i ⊗[k] C) :=
      congrArg Nat.sqrt e.toLinearEquiv.finrank_eq.symm
    rw [hd, TauCeti.Algebra.deg_tensorProduct, ih.2.2]

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
