import AdditiveDichotomyRebuild.NativeLocalFrameDescentTensor

/-! Descent from a product of unary factors, modulo exact symmetries, to a
common unary Clifford frame for the actual physical gate placements. -/
namespace AdditiveDichotomyRebuild.NativeLocalFrameDescent

open GateSemantics ProjectiveTower PauliSamplingCoordinates
open GlobalCommonDiagonal TensorFrameReflection
open NativeFiniteTowerCliffordAssemblyLibrary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The twist may depend on the gate. It commutes with the actual
permutation matrices, and its unitarity follows from the factorization. -/
def PermInvariantCliffordTwist {n : ℕ} (A : QubitMatrix n) : Prop :=
  ∃ T W : QubitMatrix n, A = T * W ∧ IsCliffordUnitary W ∧
    ∀ σ : Equiv.Perm (Fin n), Commute T (physicalPermutation σ)

/-- The twist can be removed as soon as there is a single untouched site.
Permutation invariance propagates the two generator tests to every site. -/
theorem clifford_of_twist_of_spectator {n : ℕ} {A : QubitMatrix n} (hA : IsUnitary A)
    (i : Fin n) (hi : ∀ z, Commute A (siteOperator i (axis z)))
    (h : PermInvariantCliffordTwist A) : IsCliffordUnitary A := by
  classical
  obtain ⟨T,W,he,hW,hperm⟩ := h
  obtain ⟨hWU,hWN⟩ := hW
  have hT : IsUnitary T := by
    have hEq : T = A * W.conjTranspose := by rw [he,mul_assoc,hWU.2,mul_one]
    rw [hEq]
    exact hA.mul (conjTranspose_isUnitary hWU)
  let t := toMatrixUnit T hT
  let w := toMatrixUnit W hWU
  let a := toMatrixUnit A hA
  have htw : a = t*w := Units.ext he
  have htest (z : Bool) : t⁻¹ * sitePauli z i * t ∈ pauliSubgroup n := by
    let P := sitePauli z i
    have hAP : Commute a P := by
      apply Units.ext
      change A * (sitePauli z i).val = (sitePauli z i).val * A
      simpa only [sitePauli_val] using (hi z).eq
    have heq : t⁻¹ * P * t = w * P * w⁻¹ := by
      calc
        _ = t⁻¹ * (P * (t*w)) * w⁻¹ := by group
        _ = t⁻¹ * ((t*w) * P) * w⁻¹ := by rw [← htw,hAP.eq]
        _ = _ := by group
    rw [heq]
    exact (Subgroup.mem_normalizer_iff.mp hWN _).mp (sitePauli_mem z i)
  have hInv : t⁻¹ ∈ Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n)) := by
    apply normalizer_of_sites
    intro j z
    rw [inv_inv]
    let σ := Equiv.swap i j
    let s := physicalPermutationHom n σ
    have hs : s * sitePauli z i * s⁻¹ = sitePauli z j := by
      change physicalPermutationHom n σ * sitePauli z i * (physicalPermutationHom n σ)⁻¹ = _
      rw [sitePauli_permutation]
      simp [σ]
    have hts : Commute t s := Units.ext (hperm σ).eq
    have hm := (Subgroup.mem_normalizer_iff.mp (physicalPermutation_clifford σ).choose_spec _).mp
      (htest z)
    convert hm using 1
    rw [← hs]
    calc
      t⁻¹ * (s * sitePauli z i * s⁻¹) * t =
        (t⁻¹*s) * sitePauli z i * (s⁻¹*t) := by group
      _ = (s*t⁻¹) * sitePauli z i * (t*s⁻¹) := by rw [hts.inv_left.eq, hts.symm.inv_left.eq]
      _ = s * (t⁻¹ * sitePauli z i * t) * s⁻¹ := by group
  have hTN : IsCliffordUnitary T :=
    ⟨hT, by simpa only [inv_inv] using
      (Subgroup.normalizer (pauliSubgroup n : Set (AmbientGroup n))).inv_mem hInv⟩
  rw [he]
  exact CliffordCircuitEstimator.clifford_mul hTN ⟨hWU,hWN⟩

private theorem remove_exact_symmetry {n : ℕ} {C D V A : QubitMatrix n}
    (hC : C = V*D) (hD : IsUnitary D) (hDA : Commute D A) :
    C * A * C.conjTranspose = V * A * V.conjTranspose := by
  rw [hC,Matrix.conjTranspose_mul]
  calc
    _ = V * (D*A) * D.conjTranspose * V.conjTranspose := by simp only [mul_assoc]
    _ = V * A * (D*D.conjTranspose) * V.conjTranspose := by
      rw [hDA.eq]
      simp only [mul_assoc]
    _ = _ := by rw [hD.2,mul_one]

/-- A connected collection of physical swaps aligns the unary product
factors up to Clifford differences. Native gates retain their spectators. -/
theorem localFrameDescent {ι : Type*} {n : ℕ} (hn : 2 < n)
    (edge : Fin n → Fin n → Prop) (anchor : Fin n)
    (connected : ∀ i, Relation.ReflTransGen edge anchor i)
    (v : Fin n → UnaryMatrix) (hv : ∀ i, IsUnitary (v i))
    (C D : QubitMatrix n) (hD : IsUnitary D) (hC : C = tensor v * D)
    (r : ι → ℕ) (p : ∀ i, Placement (r i) n) (g : ∀ i, QubitMatrix (r i))
    (hg : ∀ i, IsUnitary (g i)) (spectator : ∀ i, ∃ j, j ∉ Set.range (p i))
    (hDgate : ∀ i, Commute D (place (p i) (g i)))
    (hDswap : ∀ i j, edge i j → Commute D (physicalPermutation (Equiv.swap i j)))
    (hgate : ∀ i, PermInvariantCliffordTwist
      (C * place (p i) (g i) * C.conjTranspose))
    (hswap : ∀ i j, edge i j → PermInvariantCliffordTwist
      (C * physicalPermutation (Equiv.swap i j) * C.conjTranspose)) :
    let V : UnaryFrame := ⟨(v anchor).conjTranspose, conjTranspose_isUnitary (hv anchor)⟩
    (∀ i, IsCliffordUnitary (inFrame V (place (p i) (g i)))) ∧
      ((∀ i, UnaryClifford (v i)) → ∀ i, IsCliffordUnitary (place (p i) (g i))) := by
  classical
  let U := tensor v
  have hU := tensor_unitary v hv
  have hcliffGate (i : ι) : IsCliffordUnitary (U * place (p i) (g i) * U.conjTranspose) := by
    obtain ⟨j,hj⟩ := spectator i
    apply clifford_of_twist_of_spectator ((hU.mul (place_isUnitary _ (hg i))).mul
      (conjTranspose_isUnitary hU)) j
    · intro z
      exact tensor_placed_commutes_site v hv (p i) (g i) j hj (axis z)
    · rw [← remove_exact_symmetry hC hD (hDgate i)]
      exact hgate i
  have hcliffSwap (i j : Fin n) (hij : edge i j) :
      IsCliffordUnitary (U * physicalPermutation (Equiv.swap i j) * U.conjTranspose) := by
    obtain ⟨l,hli,hlj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    apply clifford_of_twist_of_spectator ((hU.mul (permutationMatrix_isUnitary _)).mul
      (conjTranspose_isUnitary hU)) l
    · exact tensor_swap_commutes_spectator v hv i j l hli hlj
    · exact (remove_exact_symmetry hC hD (hDswap i j hij)) ▸ hswap i j hij
  let c : Fin n → UnaryMatrix := fun i => v i * (v anchor).conjTranspose
  have hc (i : Fin n) : UnaryClifford (c i) := by
    induction connected i with
    | refl =>
      change UnaryClifford (v anchor * (v anchor).conjTranspose)
      rw [(hv anchor).2]
      exact unaryClifford_one
    | @tail i j _ hij ih =>
      have he : c j = (v j * (v i).conjTranspose) * c i := by
        unfold c
        calc
          _ = v j * ((v i).conjTranspose * v i) * (v anchor).conjTranspose := by
            rw [(hv i).1,mul_one]
          _ = _ := by simp only [mul_assoc]
      rw [he]
      exact unaryClifford_mul (swap_unary_difference_clifford v hv i j (hcliffSwap i j hij)) ih
  let L := tensor c
  let F := tensorPower (v anchor) n
  have hcU (i : Fin n) : IsUnitary (c i) := (hv i).mul (conjTranspose_isUnitary (hv anchor))
  have hL := tensor_unitary c hcU
  have hLC := (tensor_clifford_iff c hcU).mpr hc
  have he : U = L*F := by
    change tensor v = tensor c * tensor (fun _ => v anchor)
    rw [← tensor_mul]
    congr 1
    funext i
    simp [c,mul_assoc,(hv anchor).1]
  constructor
  · intro i
    have h := CliffordCircuitEstimator.clifford_mul
      (CliffordCircuitEstimator.clifford_mul (clifford_adjoint hLC) (hcliffGate i)) hLC
    have hEq : L.conjTranspose * (U * place (p i) (g i) * U.conjTranspose) * L =
        inFrame ⟨(v anchor).conjTranspose,conjTranspose_isUnitary (hv anchor)⟩ (place (p i) (g i)) := by
      rw [he,Matrix.conjTranspose_mul]
      calc
        _ = (L.conjTranspose*L) * F * place (p i) (g i) *
            F.conjTranspose * (L.conjTranspose*L) := by simp only [mul_assoc]
        _ = F * place (p i) (g i) * F.conjTranspose := by rw [hL.1,one_mul,mul_one]
        _ = _ := by
          change F * place (p i) (g i) * F.conjTranspose =
            (tensor (fun _ => (v anchor).conjTranspose)).conjTranspose * place (p i) (g i) *
              tensor (fun _ => (v anchor).conjTranspose)
          rw [← tensor_conjTranspose (fun _ => v anchor),Matrix.conjTranspose_conjTranspose]
          rfl
    exact hEq ▸ h
  · intro hCl i
    have hUC := (tensor_clifford_iff v hv).mpr hCl
    have h := CliffordCircuitEstimator.clifford_mul
      (CliffordCircuitEstimator.clifford_mul (clifford_adjoint hUC) (hcliffGate i)) hUC
    have hEq : U.conjTranspose * (U * place (p i) (g i) * U.conjTranspose) * U =
        place (p i) (g i) := by
      calc
        _ = (U.conjTranspose*U) * place (p i) (g i) * (U.conjTranspose*U) := by simp only [mul_assoc]
        _ = _ := by rw [hU.1,one_mul,mul_one]
    exact hEq ▸ h

/-- Apply the descent to all actual placements of one native library at a
width with spectators. The same unary frame then works at original arity. -/
theorem libraryClifford_of_localFrameDescent (G : GateLibrary) {n : ℕ} (hn : 2 < n)
    (hwidth : ∀ g, G.arity g < n)
    (edge : Fin n → Fin n → Prop) (anchor : Fin n)
    (connected : ∀ i, Relation.ReflTransGen edge anchor i)
    (v : Fin n → UnaryMatrix) (hv : ∀ i, IsUnitary (v i))
    (C D : QubitMatrix n) (hD : IsUnitary D) (hC : C = tensor v * D)
    (hDgate : ∀ a : GateApplication G n, Commute D (place a.placement (G.matrix a.gate)))
    (hDswap : ∀ i j, edge i j → Commute D (physicalPermutation (Equiv.swap i j)))
    (hgate : ∀ a : GateApplication G n, PermInvariantCliffordTwist
      (C * place a.placement (G.matrix a.gate) * C.conjTranspose))
    (hswap : ∀ i j, edge i j → PermInvariantCliffordTwist
      (C * physicalPermutation (Equiv.swap i j) * C.conjTranspose)) :
    SatisfiesCliffordCondition G := by
  have hs (a : GateApplication G n) : ∃ j, j ∉ Set.range a.placement := by
    by_contra h
    push Not at h
    have hsur : Function.Surjective a.placement := fun j => h j
    have hw := Fintype.card_le_of_surjective a.placement hsur
    simpa using (not_le_of_gt (hwidth a.gate)) (by simpa using hw)
  have hd := localFrameDescent hn edge anchor connected v hv C D hD hC
    (fun a : GateApplication G n => G.arity a.gate) (fun a => a.placement)
    (fun a => G.matrix a.gate) (fun a => G.unitary a.gate) hs hDgate hDswap hgate hswap
  exact satisfiesCliffordCondition_of_native_placements G (fun g => (hwidth g).le)
    ⟨_,hd.1⟩

end
end AdditiveDichotomyRebuild.NativeLocalFrameDescent
