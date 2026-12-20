import AdditiveDichotomyRebuild.NativeCyclicWeilTorusSpectral
import AdditiveDichotomyRebuild.NativeCyclicWeilTorusWeights
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Faithful natural modules of the represented sum-zero torus have the
original wire characters in a common eigenbasis when physical permutations
intertwine the original exponent coordinates. -/
namespace AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer

open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

def permuteTorusExponent (π : Equiv.Perm (Fin n)) (t : sumZero n) : sumZero n :=
  ⟨t.val ∘ π,by
    change (∑ i : Fin n, t.val (π i)) = 0
    rw [Equiv.sum_comp]
    exact t.property⟩

theorem coefficientsWeight_permute (π : Equiv.Perm (Fin n)) (c : Exponents n)
    (t : sumZero n) :
    coefficientsWeight (c ∘ π) t = coefficientsWeight c (permuteTorusExponent π.symm t) := by
  rw [coefficientsWeight_apply,coefficientsWeight_apply]
  change (∑ i : Fin n, c (π i) * t.val i) = ∑ j : Fin n, c j * t.val (π.symm j)
  rw [← Equiv.sum_comp π (fun j => c j * t.val (π.symm j))]
  simp

def torusWeightCharacter (q : TorusUnitEncoding F) (w : TorusWeight n) :
    TorusElements n → F := fun t => torusUnitValue q (w (Multiplicative.toAdd t))

theorem torusWeightCharacter_injective (q : TorusUnitEncoding F) :
    Function.Injective (torusWeightCharacter (n := n) q) := by
  intro w z h
  ext t
  exact torusUnitValue_injective q (congrFun h (Multiplicative.ofAdd t))

def torusWeightSpace (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V)
    (w : TorusWeight n) : Submodule F V :=
  TorusJointSpace T (torusWeightCharacter q w)

private theorem torusWeightSpace_independent (q : TorusUnitEncoding F)
    (T : TorusElements n →* Module.End F V) : iSupIndep (torusWeightSpace q T) :=
  (torusJointSpace_independent T).comp (torusWeightCharacter_injective q)

private theorem torusWeightSpace_spans [FiniteDimensional F V] [CharP F 2]
    (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V) :
    (⨆ w, torusWeightSpace q T w) = ⊤ := by
  refine top_unique ?_
  rw [← torusJointSpace_spans q T]
  refine iSup_le fun χ x hx => ?_
  by_cases h0 : x = 0
  · rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨w,hw⟩ := torusJointSpace_nonzero_character q T χ h0 hx
  have he : χ = torusWeightCharacter q w := by
    funext t
    exact hw (Multiplicative.toAdd t)
  exact (le_iSup (torusWeightSpace q T) w) (by rw [he] at hx; exact hx)

private theorem exists_nonzero_actual_weight [FiniteDimensional F V] [CharP F 2]
    (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V)
    (hT : ∃ t, T t ≠ 1) :
    ∃ w : TorusWeight n, torusWeightSpace q T w ≠ ⊥ ∧ w ≠ 0 := by
  obtain ⟨t,ht⟩ := hT
  by_contra! h
  have hfix (w : TorusWeight n) : torusWeightSpace q T w ≤ (T t - 1).ker := by
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]
      exact Submodule.zero_mem _
    have hw : torusWeightSpace q T w ≠ ⊥ := by
      intro he
      rw [he,Submodule.mem_bot] at hv
      exact hv0 hv
    have hv' := (mem_torusJointSpace_iff T (torusWeightCharacter q w) v).mp hv t
    rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,hv',h w hw]
    simp [torusWeightCharacter]
  have htop : (T t - 1).ker = ⊤ := by
    apply top_unique
    rw [← torusWeightSpace_spans q T]
    exact iSup_le hfix
  exact ht (sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop))

private theorem permute_actual_weight
    (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V)
    (hperm : ∀ π : Equiv.Perm (Fin n), ∃ A : V ≃ₗ[F] V,
      ∀ (t : sumZero n) (x : V),
        T (Multiplicative.ofAdd t) (A x) =
          A (T (Multiplicative.ofAdd (permuteTorusExponent π t)) x))
    (c : Exponents n) (hc : torusWeightSpace q T (coefficientsWeight c) ≠ ⊥)
    (π : Equiv.Perm (Fin n)) :
    torusWeightSpace q T (coefficientsWeight (c ∘ π)) ≠ ⊥ := by
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hc
  obtain ⟨A,hA⟩ := hperm π.symm
  refine (Submodule.ne_bot_iff _).mpr ⟨A x,?_,fun hz => hx0 (A.injective (hz.trans (map_zero A).symm))⟩
  apply (mem_torusJointSpace_iff T _ _).mpr
  intro t
  let s := Multiplicative.toAdd t
  have he := (mem_torusJointSpace_iff T _ x).mp hx (Multiplicative.ofAdd (permuteTorusExponent π.symm s))
  change T (Multiplicative.ofAdd (permuteTorusExponent π.symm s)) x =
    torusUnitValue q (coefficientsWeight c (permuteTorusExponent π.symm s)) • x at he
  change T (Multiplicative.ofAdd s) (A x) = torusUnitValue q (coefficientsWeight (c ∘ π) s) • A x
  rw [hA,he,map_smul,coefficientsWeight_permute]

/-- The weight basis is indexed by the original wires. Its single cubic scalar
depends on the action; the coordinate labelling is forced by the actual
permutation intertwiners. -/
theorem exists_torusCoordinateEigenbasis [FiniteDimensional F V] [CharP F 2]
    (hn : 5 ≤ n) (hdim : Module.finrank F V = n)
    (q : TorusUnitEncoding F) (T : TorusElements n →* Module.End F V)
    (hT : ∃ t, T t ≠ 1)
    (hperm : ∀ π : Equiv.Perm (Fin n), ∃ A : V ≃ₗ[F] V,
      ∀ (t : sumZero n) (x : V),
        T (Multiplicative.ofAdd t) (A x) =
          A (T (Multiplicative.ofAdd (permuteTorusExponent π t)) x)) :
    ∃ (a : F) (b : Module.Basis (Fin n) F V), a ≠ 1 ∧
      ∃ (c : ZMod 3), c ≠ 0 ∧ a = torusUnitValue q c ∧
        ∀ (t : sumZero n) (i : Fin n),
          T (Multiplicative.ofAdd t) (b i) = a ^ (t.val i).val • b i := by
  classical
  let _ : Finite (TorusWeight n) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (TorusWeight n) := Fintype.ofFinite _
  let W := Finset.univ.filter (fun w : TorusWeight n => torusWeightSpace q T w ≠ ⊥)
  have hW (w : TorusWeight n) : w ∈ W ↔ torusWeightSpace q T w ≠ ⊥ := by
    simp [W]
  have hcard : W.card ≤ n := by
    have hex (w : W) := (Submodule.ne_bot_iff _).mp ((hW w.val).mp w.property)
    choose x hx hx0 using hex
    have hi := (torusWeightSpace_independent q T).comp (Subtype.val_injective (p := fun w => w ∈ W))
    have hli := hi.linearIndependent _ hx hx0
    simpa [hdim] using hli.fintype_card_le_finrank
  obtain ⟨w,hw,hw0⟩ := exists_nonzero_actual_weight q T hT
  obtain ⟨c,hc⟩ := coefficientsWeight_surjective (n := n) (by omega) w
  obtain ⟨a,ha,haWeights⟩ := torusWeights_eq_coordinates hn W hcard c (hc.symm ▸ hw0)
    (fun π => (hW _).mpr (permute_actual_weight q T hperm c (hc.symm ▸ hw) π))
  have hex (i : Fin n) := (Submodule.ne_bot_iff _).mp
    ((hW _).mp ((haWeights (a • coordinateWeight i)).mpr ⟨i,rfl⟩))
  choose x hx hx0 using hex
  have hi := (torusWeightSpace_independent q T).comp (scaledCoordinateWeight_injective hn ha)
  have hli := hi.linearIndependent _ hx hx0
  let b := basisOfLinearIndependentOfCardEqFinrank' x hli (by rw [Fintype.card_fin,hdim])
  let A := torusUnitValue q a
  have hA : A ≠ 1 := by
    intro he
    apply ha
    exact torusUnitValue_injective q (he.trans (torusUnitValue_zero q).symm)
  refine ⟨A,b,hA,a,ha,rfl,fun t i => ?_⟩
  have he := (mem_torusJointSpace_iff T _ (x i)).mp (hx i) (Multiplicative.ofAdd t)
  have hb : b i = x i := by simp [b]
  rw [hb]
  simpa only [A,torusWeightCharacter,toAdd_ofAdd,LinearMap.smul_apply,
    smul_eq_mul,coordinateWeight_apply,torusUnitValue_pow] using he

/-- A faithful represented torus acts nontrivially in the natural
dimension, as can be seen on any nonzero exponent difference. -/
theorem torus_action_nontrivial_of_injective (hn : 2 ≤ n)
    (T : TorusElements n →* Module.End F V) (hT : Function.Injective T) :
    ∃ t, T t ≠ 1 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let t := Multiplicative.ofAdd (coordinateDifference i j)
  refine ⟨t,fun he => ?_⟩
  have ht : t = 1 := hT (he.trans (map_one T).symm)
  have ht' := congrArg (fun u : TorusElements n => (Multiplicative.toAdd u).val i) ht
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  simp [t,coordinateDifference,Pi.single_eq_of_ne hij] at ht'

end
end AdditiveDichotomyRebuild.NativeCyclicChargeNormalizer
