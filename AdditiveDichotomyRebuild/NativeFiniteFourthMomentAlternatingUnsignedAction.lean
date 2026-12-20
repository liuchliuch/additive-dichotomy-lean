import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingTriplePairOrbits
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlternatingUnsignedSpectrum

/-! The unsigned Johnson walk commutes with literal permutations,
and the commuting algebra of the actual alternating action has dimension
at most four by the pair-orbit description. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module Equiv FiniteMomentCommutant
open scoped BigOperators Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

def relabelSubset {n k : ℕ} (p : Equiv.Perm (Fin n)) (s : SubsetsOfSize n k) :
    SubsetsOfSize n k :=
  ⟨s.val.map p.toEmbedding, by rw [Finset.card_map, s.property]⟩

private theorem relabelSubset_mul {n k : ℕ} (p q : Equiv.Perm (Fin n)) (s : SubsetsOfSize n k) :
    relabelSubset (p * q) s = relabelSubset p (relabelSubset q s) := by
  apply Subtype.ext
  change s.val.map (p * q).toEmbedding = (s.val.map q.toEmbedding).map p.toEmbedding
  rw [Finset.map_map]
  rfl

@[simp] private theorem relabelSubset_one {n k : ℕ} (s : SubsetsOfSize n k) :
    relabelSubset (1 : Equiv.Perm (Fin n)) s = s := by
  apply Subtype.ext
  exact Finset.map_refl

def subsetRelabelEquiv {n k : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (SubsetsOfSize n k) where
  toFun := relabelSubset p
  invFun := relabelSubset p⁻¹
  left_inv s := by rw [← relabelSubset_mul, inv_mul_cancel, relabelSubset_one]
  right_inv s := by rw [← relabelSubset_mul, mul_inv_cancel, relabelSubset_one]

def subsetRelabelLinear {n k : ℕ} (p : Equiv.Perm (Fin n)) :
    Module.End ℂ (SubsetVector n k) where
  toFun x i := x (relabelSubset p⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permutation action on functions on the actual k-element subsets. -/
def subsetRelabelRepresentation (n k : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (SubsetVector n k) where
  toFun := subsetRelabelLinear
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change x (relabelSubset ((1 : Equiv.Perm (Fin n))⁻¹) i) = x i
    simp
  map_mul' p q := by
    apply LinearMap.ext
    intro x
    funext i
    change x (relabelSubset (p * q)⁻¹ i) = x (relabelSubset q⁻¹ (relabelSubset p⁻¹ i))
    rw [mul_inv_rev, relabelSubset_mul]

private theorem relabelSubset_preserves_subset {n k l : ℕ} (p : Equiv.Perm (Fin n))
    (s : SubsetsOfSize n k) (t : SubsetsOfSize n l) :
    (relabelSubset p s).val ⊆ (relabelSubset p t).val ↔ s.val ⊆ t.val := by
  change s.val.map p.toEmbedding ⊆ t.val.map p.toEmbedding ↔ _
  exact Finset.map_subset_map

private theorem unsigned_up_intertwines (n k : ℕ) (p : Equiv.Perm (Fin n)) :
    (subsetRelabelLinear (k := k + 1) p).comp (unsignedSubsetUp n k) =
      (unsignedSubsetUp n k).comp (subsetRelabelLinear (k := k) p) := by
  apply LinearMap.ext
  intro x
  funext i
  change (unsignedSubsetUp n k x) (relabelSubset p⁻¹ i) =
    unsignedSubsetUp n k (subsetRelabelLinear p x) i
  simp only [unsignedSubsetUp, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, unsignedSubsetIncidence]
  apply Fintype.sum_equiv (subsetRelabelEquiv (n := n) (k := k) p)
  intro j
  change (if j.val ⊆ (relabelSubset p⁻¹ i).val then (1 : ℂ) else 0) * x j =
    (if (relabelSubset p j).val ⊆ i.val then (1 : ℂ) else 0) * x (relabelSubset p⁻¹ (relabelSubset p j))
  rw [← relabelSubset_mul, inv_mul_cancel, relabelSubset_one]
  have h := relabelSubset_preserves_subset p j (relabelSubset p⁻¹ i)
  rw [← relabelSubset_mul, mul_inv_cancel, relabelSubset_one] at h
  simp only [h]

private theorem unsigned_down_intertwines (n k : ℕ) (p : Equiv.Perm (Fin n)) :
    (subsetRelabelLinear (k := k) p).comp (unsignedSubsetDown n k) =
      (unsignedSubsetDown n k).comp (subsetRelabelLinear (k := k + 1) p) := by
  apply LinearMap.ext
  intro x
  funext i
  change (unsignedSubsetDown n k x) (relabelSubset p⁻¹ i) =
    unsignedSubsetDown n k (subsetRelabelLinear p x) i
  simp only [unsignedSubsetDown, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, unsignedSubsetIncidence]
  apply Fintype.sum_equiv (subsetRelabelEquiv (n := n) (k := k + 1) p)
  intro j
  change (if (relabelSubset p⁻¹ i).val ⊆ j.val then (1 : ℂ) else 0) * x j =
    (if i.val ⊆ (relabelSubset p j).val then (1 : ℂ) else 0) * x (relabelSubset p⁻¹ (relabelSubset p j))
  rw [← relabelSubset_mul, inv_mul_cancel, relabelSubset_one]
  have h := relabelSubset_preserves_subset p (relabelSubset p⁻¹ i) j
  rw [← relabelSubset_mul, mul_inv_cancel, relabelSubset_one] at h
  simp only [h]

/-- The unsigned triple walk is in the actual permutation commutant. -/
theorem unsignedTriple_walk_commutes (n : ℕ) (p : Equiv.Perm (Fin n)) :
    subsetRelabelRepresentation n 3 p * unsignedSubsetWalk n 3 =
      unsignedSubsetWalk n 3 * subsetRelabelRepresentation n 3 p := by
  change (subsetRelabelLinear p).comp ((unsignedSubsetUp n 2).comp (unsignedSubsetDown n 2)) =
    ((unsignedSubsetUp n 2).comp (unsignedSubsetDown n 2)).comp (subsetRelabelLinear p)
  rw [← LinearMap.comp_assoc, unsigned_up_intertwines, LinearMap.comp_assoc,
    unsigned_down_intertwines, ← LinearMap.comp_assoc]

private theorem subsetRelabel_single {n k : ℕ} (p : Equiv.Perm (Fin n)) (s : SubsetsOfSize n k) :
    subsetRelabelLinear p (Pi.single s (1 : ℂ)) = Pi.single (relabelSubset p s) 1 := by
  classical
  funext t
  change Pi.single (M := fun _ => ℂ) s 1 (relabelSubset p⁻¹ t) =
    Pi.single (M := fun _ => ℂ) (relabelSubset p s) 1 t
  have he : relabelSubset p⁻¹ t = s ↔ t = relabelSubset p s :=
    (subsetRelabelEquiv p).symm_apply_eq
  simp only [Pi.single_apply, he]

private theorem unsigned_entry_invariant {n : ℕ}
    (L : Module.End ℂ (SubsetVector n 3))
    (h : ∀ p : AltGroup n, (subsetRelabelLinear p.val).comp L = L.comp (subsetRelabelLinear p.val))
    (p : AltGroup n) (s t : SubsetsOfSize n 3) :
    LinearMap.toMatrix' L (relabelSubset p.val s) (relabelSubset p.val t) =
      LinearMap.toMatrix' L s t := by
  have he := LinearMap.congr_fun (h p) (Pi.single t (1 : ℂ))
  have h' := congrFun he (relabelSubset p.val s)
  change (L (Pi.single t 1)) (relabelSubset (p.val⁻¹) (relabelSubset p.val s)) =
    L (subsetRelabelLinear p.val (Pi.single t (1 : ℂ))) (relabelSubset p.val s) at h'
  rw [← relabelSubset_mul, inv_mul_cancel, relabelSubset_one, subsetRelabel_single] at h'
  simpa only [LinearMap.toMatrix'_apply] using h'.symm

/-- An endomorphism commuting with the actual alternating group on
unsigned triples is determined by four entries, indexed by overlap. -/
theorem finrank_unsignedTriple_alternating_commutant_le_four {n : ℕ} (hn : 8 ≤ n) :
    finrank ℂ (commutant ((subsetRelabelRepresentation n 3).comp (alternatingGroup (Fin n)).subtype)) ≤ 4 := by
  classical
  let C := commutant ((subsetRelabelRepresentation n 3).comp (alternatingGroup (Fin n)).subtype)
  let occurs (i : Fin 4) := ∃ s t : SubsetsOfSize n 3, (s.val ∩ t.val).card = i.val
  let entry (s t : SubsetsOfSize n 3) : Matrix (SubsetsOfSize n 3) (SubsetsOfSize n 3) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M s t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eval (i : Fin 4) : Module.End ℂ (SubsetVector n 3) →ₗ[ℂ] ℂ :=
    if he : occurs i then
      (entry he.choose he.choose_spec.choose).comp LinearMap.toMatrix'.toLinearMap
    else 0
  let T : C →ₗ[ℂ] (Fin 4 → ℂ) := (LinearMap.pi eval).comp C.subtype
  have hi : Function.Injective T := by
    intro L R h
    apply Subtype.ext
    apply LinearMap.toMatrix'.injective
    ext s t
    let i : Fin 4 := ⟨(s.val ∩ t.val).card, by
      have hc : (s.val ∩ t.val).card ≤ s.val.card := Finset.card_le_card Finset.inter_subset_left
      rw [s.property] at hc
      omega⟩
    have he : occurs i := ⟨s,t,rfl⟩
    obtain ⟨p,hp₁,hp₂⟩ := alternatingTriple_pair_orbit hn he.choose he.choose_spec.choose s t
      he.choose_spec.choose_spec
    have hs : relabelSubset p.val he.choose = s := Subtype.ext hp₁
    have ht : relabelSubset p.val he.choose_spec.choose = t := Subtype.ext hp₂
    have hL (q : AltGroup n) : (subsetRelabelLinear q.val).comp L.val =
        L.val.comp (subsetRelabelLinear q.val) :=
      ((mem_commutant_iff _ _).mp L.property q).symm
    have hR (q : AltGroup n) : (subsetRelabelLinear q.val).comp R.val =
        R.val.comp (subsetRelabelLinear q.val) :=
      ((mem_commutant_iff _ _).mp R.property q).symm
    have hl := unsigned_entry_invariant L.val hL p he.choose he.choose_spec.choose
    have hr := unsigned_entry_invariant R.val hR p he.choose he.choose_spec.choose
    rw [hs, ht] at hl hr
    have hLR := congrFun h i
    change (eval i) L.val = (eval i) R.val at hLR
    simp only [eval, dite_eq_left he, LinearMap.comp_apply, entry,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe] at hLR
    exact hl.trans (hLR.trans hr.symm)
  have hdim := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hdim

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
