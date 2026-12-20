import AdditiveDichotomyRebuild.NativePauliNormalizerTraceAction
import AdditiveDichotomyRebuild.NativeExtraspecialPauliFrameBilinear

/-! Recover unavailable unary parity rays from supported generators and
their even products in the characteristic Pauli group. -/
namespace AdditiveDichotomyRebuild.NativePauliEvenToUnary

open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativePauliNormalizerTrace
open scoped commutatorElement
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Group

variable {X : Type*} [Group X]

theorem normalizer_le_of_characteristic {A L : Subgroup X} (hA : A ≤ L)
    (hC : (A.subgroupOf L).Characteristic) :
    (Subgroup.normalizer (↑L : Set X)) ≤ (Subgroup.normalizer (↑A : Set X)) := by
  intro z hz
  let a := L.normalizerMonoidHom ⟨z,hz⟩
  have h := Subgroup.characteristic_iff_comap_eq.mp hC a
  have he (x : L) : ((a x : L) : X) ∈ A ↔ (x : X) ∈ A := by
    change x ∈ (A.subgroupOf L).comap a.toMonoidHom ↔ x ∈ A.subgroupOf L
    rw [h]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    exact (he ⟨x,hA hx⟩).mpr hx
  · intro hx
    have hxL : x ∈ L := (Subgroup.mem_normalizer_iff.mp hz x).mpr (hA hx)
    exact (he ⟨x,hxL⟩).mp hx

private theorem involution_normalizes_of_generators {L : Subgroup X} {S : Set X}
    (hL : Subgroup.closure S = L) {z : X} (hz : z ^ 2 = 1)
    (hS : ∀ u ∈ S, z*u*z⁻¹ ∈ L) : z ∈ (Subgroup.normalizer (↑L : Set X)) := by
  have hh : L ≤ L.comap (MulAut.conj z).toMonoidHom := by
    calc
      L = Subgroup.closure S := hL.symm
      _ ≤ L.comap (MulAut.conj z).toMonoidHom := (Subgroup.closure_le _).mpr hS
  refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => hh hx,fun hx => ?_⟩
  have hx' := hh hx
  change z*(z*x*z⁻¹)*z⁻¹ ∈ L at hx'
  have he : z*(z*x*z⁻¹)*z⁻¹ = x := by
    calc
      _ = (z*z)*x*(z*z)⁻¹ := by group
      _ = x := by rw [← pow_two,hz,one_mul,inv_one,mul_one]
  rwa [he] at hx'

private theorem commutator_even_product {L A : Subgroup X}
    (hN : L ≤ (Subgroup.normalizer (↑A : Set X))) {z w u : X}
    (hzw : z*w ∈ A) (hwu : Commute w u) (hu : u ∈ L) : ⁅z,u⁆ ∈ A := by
  have hz : ⁅z*w,u⁆ = ⁅z,u⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul,hwu.commutator_eq,mul_one,mul_inv_cancel,one_mul]
  rw [← hz,commutatorElement_def]
  simpa only [mul_assoc] using
    A.mul_mem hzw ((Subgroup.mem_normalizer_iff.mp (hN hu) (z*w)⁻¹).mp (A.inv_mem hzw))

end Group

variable {P ι : Type*} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fact (∀ p : P, p * p = 1)]

abbrev Ray := ProjectiveMatrixGroup ι
abbrev representedPauli (s : System P ι) := (labelProjective s).range

/-- The conjugation action of the original projective normalizer on the
represented Pauli labels. -/
def labelConjugation (s : System P ι) : (Subgroup.normalizer (↑(representedPauli s) : Set (Ray (ι := ι)))) →* MulAut P :=
  let e := MonoidHom.ofInjective (f := labelProjective s) (projective_representatives_injective s)
  (MulAut.congr e.symm).toMonoidHom.comp (representedPauli s).normalizerMonoidHom

omit [Fact (∀ p : P, p * p = 1)] in
private theorem labelConjugation_eq_one_iff (s : System P ι)
    (z : (Subgroup.normalizer (↑(representedPauli s) : Set (Ray (ι := ι))))) : labelConjugation s z = 1 ↔ z.val ∈ representedPauli s := by
  let e := MonoidHom.ofInjective (f := labelProjective s) (projective_representatives_injective s)
  change MulAut.congr e.symm ((representedPauli s).normalizerMonoidHom z) = 1 ↔ _
  rw [← map_one (MulAut.congr e.symm), (MulAut.congr e.symm).injective.eq_iff]
  change z ∈ (representedPauli s).normalizerMonoidHom.ker ↔ _
  have h : representedPauli s = projectivePauli s := by
    apply SetLike.coe_injective
    exact (projectivePauli_eq_range s).symm
  have hk : (representedPauli s).normalizerMonoidHom.ker =
      (representedPauli s).subgroupOf (Subgroup.normalizer (↑(representedPauli s) : Set (Ray (ι := ι)))) := by
    rw [h,normalizer_action_kernel]
  rw [hk]
  rfl

variable (s : System P ι) (L : Subgroup (Ray (ι := ι)))
    (hA : representedPauli s ≤ L) (hC : ((representedPauli s).subgroupOf L).Characteristic)

/-- The actual quotient label action, written on the original group. -/
def quotientLabelAction : L →* MulAut P :=
  (labelConjugation s).comp (L.subtype.codRestrict _ fun g =>
    normalizer_le_of_characteristic hA hC (L.le_normalizer g.property))

/-- Irreducibility is on the original binary space and actual action. -/
def LabelIrreducible : Prop :=
  ∀ W : Submodule (ZMod 2) (Additive P),
    (∀ (g : L) (x : Additive P), x ∈ W →
      binaryAction (quotientLabelAction s L hA hC g) x ∈ W) → W = ⊥ ∨ W = ⊤

private theorem commuting_involution_eq_one (hirr : LabelIrreducible s L hA hC)
    (t : MulAut P) (ht : t^2 = 1)
    (hcomm : ∀ g : L, Commute t (quotientLabelAction s L hA hC g)) : t = 1 := by
  let T := binaryAction t
  let D := T - LinearMap.id
  have ht₂ (x : Additive P) : T (T x) = x := by
    have he := congrArg (fun a : MulAut P => Additive.ofMul (a x.toMul)) ht
    rw [pow_two] at he
    exact he
  have hd₂ (x : Additive P) : D (D x) = 0 := by
    change T (T x-x) - (T x-x) = 0
    rw [map_sub,ht₂]
    rw [show x-T x-(T x-x) = (x-T x)+(x-T x) by abel,← two_smul (ZMod 2)]
    rw [show (2 : ZMod 2) = 0 by decide,zero_smul]
  have hinv (g : L) (x : Additive P) (hx : x ∈ D.ker) :
      binaryAction (quotientLabelAction s L hA hC g) x ∈ D.ker := by
    let F := binaryAction (quotientLabelAction s L hA hC g)
    have hTF : T (F x) = F (T x) :=
      congrArg (fun a : MulAut P => Additive.ofMul (a x.toMul)) (hcomm g).eq
    have he : T x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    apply LinearMap.mem_ker.mpr
    change T (F x)-F x = 0
    rw [hTF,he,sub_self]
  have hzero (x : Additive P) : D x = 0 := by
    rcases hirr D.ker hinv with h | h
    · exact (Submodule.mem_bot (R := ZMod 2)).mp
        (h ▸ (LinearMap.mem_ker.mpr (hd₂ x) : D x ∈ D.ker))
    · exact LinearMap.mem_ker.mp (h.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule _ _)))
  ext p
  exact congrArg Additive.toMul (sub_eq_zero.mp (hzero (Additive.ofMul p)))

/-- Bounded physical support supplies a spectator for every generator.
The original projective generator set, characteristic Pauli subgroup and
its irreducible quotient action then force each unary ray into Pauli. -/
theorem unary_mem_of_even_products {I : Type*} {S : Set (Ray (ι := ι))}
    (hL : Subgroup.closure S = L) (hirr : LabelIrreducible s L hA hC)
    (z : I → Ray (ι := ι)) (hz : ∀ i, z i ^ 2 = 1)
    (heven : ∀ i j, i ≠ j → z i*z j ∈ representedPauli s)
    (hspectator : ∀ i u, u ∈ S → ∃ j, i ≠ j ∧ Commute (z j) u)
    (i : I) : z i ∈ representedPauli s := by
  let A := representedPauli s
  have hLnorm : L ≤ (Subgroup.normalizer (↑A : Set (Ray (ι := ι)))) :=
    fun _ hg => normalizer_le_of_characteristic hA hC (L.le_normalizer hg)
  have hgen (u : Ray (ι := ι)) (hu : u ∈ S) : u ∈ L := hL ▸ Subgroup.subset_closure hu
  have hc (u : Ray (ι := ι)) (hu : u ∈ S) : ⁅z i,u⁆ ∈ A := by
    obtain ⟨j,hij,hj⟩ := hspectator i u hu
    exact commutator_even_product hLnorm (heven i j hij) hj (hgen u hu)
  have hzL : z i ∈ (Subgroup.normalizer (↑L : Set (Ray (ι := ι)))) := involution_normalizes_of_generators hL (hz i) fun u hu => by
    have he : z i*u*(z i)⁻¹ = ⁅z i,u⁆*u := by rw [commutatorElement_def]; group
    rw [he]
    exact L.mul_mem (hA (hc u hu)) (hgen u hu)
  let v : (Subgroup.normalizer (↑A : Set (Ray (ι := ι)))) := ⟨z i,normalizer_le_of_characteristic hA hC hzL⟩
  let t := labelConjugation s v
  have ht : t^2 = 1 := by
    change (labelConjugation s v)^2 = 1
    rw [← map_pow,show v^2 = 1 from Subtype.ext (hz i),map_one]
  let F := quotientLabelAction s L hA hC
  let C := (Subgroup.centralizer ({t} : Set (MulAut P))).comap F
  have hLC : L ≤ C.map L.subtype := by
    calc
      L = Subgroup.closure S := hL.symm
      _ ≤ C.map L.subtype := (Subgroup.closure_le _).mpr ?_
    intro u hu
    let w : (Subgroup.normalizer (↑A : Set (Ray (ι := ι)))) := ⟨u,hLnorm (hgen u hu)⟩
    refine ⟨⟨u,hgen u hu⟩,?_,rfl⟩
    change labelConjugation s w ∈ Subgroup.centralizer ({t} : Set (MulAut P))
    have h := (labelConjugation_eq_one_iff s ⁅v,w⁆).mpr (hc u hu)
    rw [map_commutatorElement] at h
    exact Subgroup.mem_centralizer_singleton_iff.mpr (commutatorElement_eq_one_iff_commute.mp h).symm.eq
  have htcomm (g : L) : Commute t (F g) := by
    obtain ⟨u,hu,he⟩ := hLC g.property
    have hgu : u = g := Subtype.ext he
    subst u
    exact (show Commute (F g) t from Subgroup.mem_centralizer_singleton_iff.mp hu).symm
  exact (labelConjugation_eq_one_iff s v).mp (commuting_involution_eq_one s L hA hC hirr t ht htcomm)

end
end AdditiveDichotomyRebuild.NativePauliEvenToUnary
