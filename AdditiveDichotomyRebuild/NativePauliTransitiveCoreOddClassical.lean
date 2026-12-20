import AdditiveDichotomyRebuild.NativePauliTransitiveCoreCommonSocle
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddDefiningDegree
import AdditiveDichotomyRebuild.NativePauliTransitiveCoreOddValuation
import CFSG.ClassicalInvolution.Orders.Classical
import CFSG.GroupTheory.LinearPGroup.Rank
import CFSG.GH74.SectionalRank
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAssembly

/-! At large prime width the actual Pauli socle cannot be a classical
simple group in odd defining characteristic. -/
namespace AdditiveDichotomyRebuild.NativePauliTransitiveCore

open Module GateSemantics NativeParityTranspositionTrace NativeParitySectorWireAction
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameBilinear
open NativeExtraspecialPauliFrameProjective NativeParityPrimeCore
open CFSG.Blueprint CFSG.Open CFSG.GH74
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open scoped MatrixGroups BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Matrix dimensions of the concrete projective models in the catalogue. -/
private def classicalMatrixDegree (t : StatedLieTag) (n : ℕ) : ℕ :=
  match t with
  | .PSL | .PSU => n
  | .POmegaOdd => 2*n+1
  | _ => 2*n

private theorem oddClassical_sectionalRank
    {N : Type} [Group N] {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2)
    (h : StatedClassicalModel N t n p f) :
    SectionalTwoRankLE N (2 * classicalMatrixDegree t n - 1) := by
  classical
  have hp := h.1.1
  have transfer {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Finite K]
      (h2 : (2 : K) ≠ 0) (H : Subgroup (GL ι K)) (e : N ≃* StatedProj H) :
      SectionalTwoRankLE N (2*Fintype.card ι-1) :=
    SectionalTwoRankLE.of_mulEquiv e.symm
      (SectionalTwoRankLE.quotient ((StatedScalars ι K).subgroupOf H)
        (SectionalTwoRankLE.subgroup H (CFSG.LinearPGroup.sectionalTwoRankLE_GL ι K h2)))
  have transferModel {ι : Type} [Fintype ι] [DecidableEq ι] {m k : ℕ}
      (hm : Fintype.card ι = m) (hdata : ∃ (K : Type) (_ : Field K) (_ : Finite K),
        Nat.card K = p^k ∧ ∃ H : Subgroup (GL ι K), Nonempty (N ≃* StatedProj H)) :
      SectionalTwoRankLE N (2*m-1) := by
    obtain ⟨K,_,_,hK,H,⟨e⟩⟩ := hdata
    rw [← hm]
    exact transfer (CFSG.ClassicalInvolution.two_ne_zero_of_card_eq_prime_pow hp hp2 hK) H e
  cases t with
  | PSL =>
    obtain ⟨_,K,hField,hFinite,hK,e⟩ := h
    exact transferModel (ι := Fin n) (k := f) (Fintype.card_fin _) ⟨K,hField,hFinite,hK,_,e⟩
  | PSU =>
    obtain ⟨_,K,hField,hFinite,hK,e⟩ := h
    exact transferModel (ι := Fin n) (k := f*2) (Fintype.card_fin _)
      ⟨K,hField,hFinite,by rw [hK,pow_mul],_,e⟩
  | PSp =>
    obtain ⟨_,K,hField,hFinite,hK,e⟩ := h
    exact transferModel (ι := Fin n ⊕ Fin n) (k := f) (by simp [classicalMatrixDegree,two_mul]) ⟨K,hField,hFinite,hK,_,e⟩
  | POmegaOdd =>
    obtain ⟨_,K,hField,hFinite,hK,e⟩ := h
    exact transferModel (ι := Fin n ⊕ Fin n ⊕ Unit) (k := f) (by simp [classicalMatrixDegree,Fintype.card_sum]; omega)
      ⟨K,hField,hFinite,hK,_,e⟩
  | POmegaPlus =>
    obtain ⟨_,K,hField,hFinite,hK,e⟩ := h
    exact transferModel (ι := Fin n ⊕ Fin n) (k := f) (by simp [classicalMatrixDegree,two_mul]) ⟨K,hField,hFinite,hK,_,e⟩
  | POmegaMinus =>
    have hn : 4 ≤ n := h.1.2.2
    obtain ⟨_,K,hField,hFinite,hK,_,_,_,e⟩ := h
    exact transferModel (ι := Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) (k := f)
      (by simp only [classicalMatrixDegree,Fintype.card_sum,Fintype.card_fin]; omega) ⟨K,hField,hFinite,hK,_,e⟩
  | _ => exact h.2.elim

private theorem oddClassical_exponent
    {N : Type} [Group N] {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2)
    (h : StatedClassicalModel N t n p f) :
    p^(classicalMatrixDegree t n*(classicalMatrixDegree t n-2)/4) ∣ Nat.card N := by
  have hp := h.1.1
  have hf := h.1.2.1
  let q := p^f
  have hq : 1 ≤ q := Nat.one_le_pow _ _ hp.pos
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have minusCoprime {j : ℕ} (hj : j ≠ 0) : Nat.Coprime p (q^j-1) :=
    ((Nat.coprime_self_sub_right (Nat.one_le_pow _ _ hq)).mpr (Nat.coprime_one_right (q^j))).coprime_dvd_left
      (hpq.trans (dvd_pow_self q hj))
  have plusCoprime {j : ℕ} (hj : j ≠ 0) : Nat.Coprime p (q^j+1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q^j))).coprime_dvd_left
      (hpq.trans (dvd_pow_self q hj))
  have orderFactor {m a u c : ℕ} (ha : m*(m-2)/4 ≤ a)
      (hc : c ∣ u) (hpc : Nat.Coprime p c) : p^(m*(m-2)/4) ∣ q^a*u/c := by
    apply (Nat.pow_dvd_pow p (ha.trans (by nlinarith : a ≤ f*a))).trans
    refine (hpc.pow_left (f*a)).dvd_of_dvd_mul_right ?_
    rw [Nat.div_mul_cancel (dvd_mul_of_dvd_right hc _),pow_mul]
    exact dvd_mul_right _ _
  have hFormula := CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two hp2 h
  have linearBound {n : ℕ} : n*(n-2)/4 ≤ (n-1)*n/2 := by
    have h := Nat.mul_le_mul_left n (show n-2 ≤ n-1 by omega)
    rw [Nat.mul_comm n (n-1)] at h
    omega
  have sympBound {n : ℕ} : (2*n)*(2*n-2)/4 ≤ n*n := by
    have h := Nat.mul_le_mul_left (2*n) (Nat.sub_le (2*n) 2)
    rw [show (2*n)*(2*n) = 4*(n*n) by ring] at h
    omega
  have oddBound {n : ℕ} (hn : 1 ≤ n) : (2*n+1)*(2*n+1-2)/4 ≤ n*n := by
    rw [Nat.mul_sub_left_distrib,show (2*n+1)*(2*n+1) = 4*(n*n)+4*n+1 by ring,
      show (2*n+1)*2 = 4*n+2 by ring]
    omega
  have evenBound {n : ℕ} (hn : 1 ≤ n) : (2*n)*(2*n-2)/4 ≤ n*(n-1) := by
    rw [show 2*n-2 = 2*(n-1) by omega,show (2*n)*(2*(n-1)) = 4*(n*(n-1)) by ring]
    omega
  have hcminus : Nat.Coprime p (q-1) := by simpa using minusCoprime (j := 1) one_ne_zero
  have hcplus : Nat.Coprime p (q+1) := by simpa using plusCoprime (j := 1) one_ne_zero
  have hminus : q-1 ∣ q^2-1 := Nat.sub_one_dvd_pow_sub_one q _
  have hplus : q+1 ∣ q^2-1 := by
    have hmul : q^2-1 = (q-1)*(q+1) := by
      have hq2 : 1 ≤ q^2 := Nat.one_le_pow _ _ hq
      zify [hq,hq2]
      ring
    rw [hmul]
    exact dvd_mul_left _ _
  cases t with
  | PSL =>
    have hn := h.1.2.2.1
    rw [hFormula.1 rfl,ordA,show n-1+1 = n by omega]
    apply orderFactor linearBound
    · apply (Nat.gcd_dvd_right n (q-1)).trans
      exact hminus.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
    · exact hcminus.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  | PSU =>
    have hn := h.1.2.2.1
    rw [hFormula.2.1 rfl,ordTwistedA,show n-1+1 = n by omega]
    apply orderFactor linearBound
    · apply (Nat.gcd_dvd_right n (q+1)).trans
      have htwo : (((q : ℤ)^2 - (-1 : ℤ)^2).toNat) = q^2-1 := by
        rw [show (-1 : ℤ)^2 = 1 by decide,← Nat.cast_pow,← Nat.cast_one (R := ℤ),
          ← Nat.cast_sub (Nat.one_le_pow _ _ hq),Int.toNat_natCast]
      rw [← htwo] at hplus
      exact hplus.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
    · exact hcplus.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  | PSp | POmegaOdd =>
    have hn : 1 ≤ n := by have := h.1.2.2.1; omega
    first | rw [hFormula.2.2.1 rfl,ordBC] | rw [hFormula.2.2.2.1 rfl,ordBC]
    apply orderFactor (by first | exact sympBound | exact oddBound hn)
    · apply (Nat.gcd_dvd_right 2 (q-1)).trans
      exact hminus.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
    · exact hcminus.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  | POmegaPlus =>
    have hn := h.1.2.2
    rw [hFormula.2.2.2.2.1 rfl,ordD,mul_assoc]
    exact orderFactor (evenBound (by omega)) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      ((minusCoprime (by omega : n ≠ 0)).coprime_dvd_right (Nat.gcd_dvd_right _ _))
  | POmegaMinus =>
    have hn := h.1.2.2
    rw [hFormula.2.2.2.2.2 rfl,ordTwistedD,mul_assoc]
    exact orderFactor (evenBound (by omega)) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      ((plusCoprime (by omega : n ≠ 0)).coprime_dvd_right (Nat.gcd_dvd_right _ _))
  | _ => exact h.2.elim

/-- A defining-characteristic classical model with a faithful wire
alternating subgroup and a binary symplectic order divisor has bounded width. -/
theorem no_odd_classical_of_sufficient_alternating_degree {N : Type} [Group N]
    {d wires : ℕ} (hlarge : 518 < d) (hWireDegree : 4*((d+1)/4) ≤ wires)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (φ : alternatingGroup (Fin wires) →* N) (hφ : Function.Injective φ)
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2)
    (hM : StatedClassicalModel N t n p f) : False := by
  let k := (d+1)/4
  obtain ⟨ψ,hψ⟩ := exists_alternating_elementary_binary_embedding (k := k) (n := wires) hWireDegree
  let B := Fin k → Multiplicative (ZMod 2)
  let ρ : B →* N := φ.comp ψ
  have hb : SectionalTwoRankLE B (2*classicalMatrixDegree t n-1) :=
    SectionalTwoRankLE.of_injective ρ (hφ.comp hψ) (oddClassical_sectionalRank hp2 hM)
  have hE : IsElemAbelian 2 (⊤ : Subgroup B) := by
    refine ⟨inferInstance,fun x _ => ?_⟩
    funext i
    exact (show ∀ a : Multiplicative (ZMod 2), a^2=1 by decide +kernel) (x i)
  have hWire := hb.card_le_of_elementary ⊤ hE
  rw [Subgroup.card_top,Nat.card_fun,Nat.card_fin] at hWire
  change Nat.card (ZMod 2)^k ≤ _ at hWire
  rw [Nat.card_zmod] at hWire
  have hWire := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hWire
  have hVal := odd_prime_power_le_of_dvd_binary_symplectic_order hM.1.1 hp2
    ((oddClassical_exponent hp2 hM).trans hSp)
  exact (not_le_of_gt hlarge) (width_le_of_odd_classical_sections hWire le_rfl hVal)


/-- Specialization to the wire permutation group of a parity carrier. -/
theorem no_odd_classical_of_alternating_embedding {N : Type} [Group N]
    {d : ℕ} (hlarge : 518 < d)
    (hSp : Nat.card N ∣ Nat.card (StatedSp d (ZMod 2)))
    (φ : alternatingGroup (Fin (d+1)) →* N) (hφ : Function.Injective φ)
    {t : StatedLieTag} {n p f : ℕ} (hp2 : p ≠ 2)
    (hM : StatedClassicalModel N t n p f) : False :=
  no_odd_classical_of_sufficient_alternating_degree hlarge (by omega) hSp φ hφ hp2 hM

variable {P : Type} [CommGroup P] [Fintype P] [DecidableEq P]
  [Fact (∀ p : P, p*p=1)] [FiniteDimensional (ZMod 2) (Additive P)] {d : ℕ} {b : Bit}

/-- The wire permutation subgroup and the binary symplectic order rule
out odd-field classical socles beyond an explicit fixed prime width. -/
theorem actualPauli_normal_simple_not_odd_classical
    (s : System P (parityLabels (d+1) b)) (L : Subgroup (SectorUnitary d b)) [Fintype L]
    (hN : ∀ g : L, project (Unitary.toUnits g.val) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hperm : ∀ σ : Equiv.Perm (Fin (d+1)), parityWirePermutation b σ ∈ L)
    (hp : d.Prime) (hlarge : 518 < d)
    (hm : FiniteMoment.fourthMoment (fun g : L => g.val.val) = 2)
    (N : Subgroup (linearPauliAction s L hN).range) (hn : N.Normal) (hs : IsSimpleGroup N)
    {t : StatedLieTag} {n p f : ℕ} (ht : t ∈ classicalTags) (hp2 : p ≠ 2) :
    ¬ LieModel N t n p f := by
  intro h
  have hM := h.statedClassicalModel ht
  let : Group.IsSolvable (Outer N) :=
    CFSG.ComponentClassification.CatalogueSchreierAssembly.classical_model_outer_solvable hM
  let : N.Normal := hn
  obtain ⟨A,hA,hSA,_,hfaith,_⟩ := actualPauli_prime_simple_socle_aut_order s L hN hperm hp (by omega) hm
  have he := actualPauli_normal_simple_eq s L hN hperm hp (by omega) hm A N hA hn hSA hs
  subst A
  obtain ⟨φ,hφ⟩ := actualPauli_alternating_embeds_faithful_normal s L hN hperm (by omega) N hfaith
  exact no_odd_classical_of_alternating_embedding hlarge
    (card_actualPauli_subgroup_dvd_statedSp s L hN N) φ hφ hp2 hM

end
end AdditiveDichotomyRebuild.NativePauliTransitiveCore
