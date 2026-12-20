import AdditiveDichotomyRebuild.NativeCFSGAlternatingSpinGenerators
import AdditiveDichotomyRebuild.NativeBinarySignedWeightRank
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimpleOddAlternatingCover

/-! An actual faithful alternating double cover has exponentially large
degree, detected by the independent reversible signs of its spin lifts. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open Module NativeCFSGAlternatingLargeCover NativeBinarySignedWeightRank
open CFSG.GH74.Uniqueness.SU.SU13.TA
open NativeResidualAlmostSimple NativeResidualMultiTensorCoordinatesLiftProduct
open NativeMultiplicityMoments NativePauliMomentOrbits SmallMomentIrreducibility
open Representation

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem anti_generator_weight_bound {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [Nontrivial V] {k : ℕ} (Z : Fin (2*k) → Module.End ℂ V)
    (hZ : ∀ i, Z i * Z i = -1)
    (hAnti : ∀ i j, i ≠ j → Z j * Z i = -(Z i * Z j)) :
    2^k ≤ finrank ℂ V := by
  let a (i : Fin k) : Fin (2*k) := ⟨2*i.val, by have := i.isLt; omega⟩
  let b (i : Fin k) : Fin (2*k) := ⟨2*i.val+1, by have := i.isLt; omega⟩
  have hab (i j : Fin k) : a i ≠ b j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [a,b] at this
    omega
  have haa {i j : Fin k} (hij : i ≠ j) : a i ≠ a j := by
    intro h
    have := congrArg Fin.val h
    apply hij
    exact Fin.ext (by dsimp only [a] at this; omega)
  have hbb {i j : Fin k} (hij : i ≠ j) : b i ≠ b j := by
    intro h
    have := congrArg Fin.val h
    apply hij
    exact Fin.ext (by dsimp only [b] at this; omega)
  let M (i : Fin k) := Z (a i)*Z (b i)
  let X (i : Fin k) := Complex.I • M i
  let Y (i : Fin k) := Z (a i)
  have hM (i : Fin k) : M i * M i = -1 := by
    let A := Z (a i)
    let B := Z (b i)
    change (A*B)*(A*B) = -1
    calc
      _ = A*(B*A)*B := by noncomm_ring
      _ = -((A*A)*(B*B)) := by
        rw [show B*A = -(A*B) from hAnti _ _ (hab i i)]
        noncomm_ring
      _ = _ := by rw [show A*A = -1 from hZ _, show B*B = -1 from hZ _]; simp
  have hcomm (i : Fin k) (c : Fin (2*k)) (ha : a i ≠ c) (hb : b i ≠ c) :
      Commute (M i) (Z c) := by
    show (Z (a i)*Z (b i))*Z c = Z c*(Z (a i)*Z (b i))
    calc
      _ = Z (a i)*(Z (b i)*Z c) := by rw [mul_assoc]
      _ = -(Z (a i)*Z c)*Z (b i) := by rw [hAnti c _ hb.symm,mul_neg,← mul_assoc,neg_mul]
      _ = _ := by rw [hAnti c _ ha.symm,neg_neg,mul_assoc]
  apply two_pow_le_finrank_of_sign_switches X Y
  · intro i
    change (Complex.I • M i)*(Complex.I • M i)=1
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,hM,neg_one_smul,neg_neg]
  · intro i j
    by_cases hij : i=j
    · subst j
      exact Commute.refl _
    · have he := (hcomm i (a j) (haa hij) (hab j i).symm).mul_right
        (hcomm i (b j) (hab i j) (hbb hij))
      show (Complex.I • M i)*(Complex.I • M j)=(Complex.I • M j)*(Complex.I • M i)
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
      exact congrArg ((Complex.I * Complex.I) • ·) he.eq
  · intro i x y h
    have hv := congrArg (Y i) h
    have hInv (w : V) : Y i (Y i w) = -w := by
      rw [← Module.End.mul_apply,show Y i * Y i = -1 from hZ _,LinearMap.neg_apply,Module.End.one_apply]
    rw [hInv,hInv,neg_inj] at hv
    exact hv
  · intro i j
    by_cases hij : i=j
    · subst j
      simp only [ite_eq_left]
      have he : M i * Y i = -(Y i * M i) := by
        change (Z (a i)*Z (b i))*Z (a i) = -(Z (a i)*(Z (a i)*Z (b i)))
        rw [mul_assoc,hAnti _ _ (hab i i),mul_neg]
      simp only [X,smul_mul_assoc,mul_smul_comm,he,smul_neg,neg_one_smul]
    · simp only [ite_eq_right hij,one_smul,X,smul_mul_assoc,mul_smul_comm]
      exact congrArg (Complex.I • ·) (hcomm i (a j) (haa hij) (hab j i).symm).eq

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem alternating_spin_degree_lower
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hf : Function.Injective ρ)
    (hm : FiniteMoment.fourthMoment (fun g => (ρ g).val) < 4)
    (A : AlmostSimpleData (G ⧸ Subgroup.center G))
    {n k : ℕ} (hn : 8 ≤ n) (hk : 4*k+2 ≤ n) (e : A.simpleSubgroup ≃* AltGroup n)
    (hp : TwoCover (e.toMonoidHom.comp (socleLiftProjection A))) :
    2^k ≤ Fintype.card ι := by
  let E := socleLift A
  let q := e.toMonoidHom.comp (socleLiftProjection A)
  obtain ⟨z,hz1,hz,hz2,_,Y,hY,hYY⟩ := spin_generators hn (k := 2*k) (by omega) q hp
  let R := MultiplicityBellForms.representation ρ
  have hR : Function.Injective R := fun _ _ h => hf (Subtype.ext (Matrix.toLin'.injective h))
  let : IsIrreducible R := isIrreducible_of_fourthMoment_lt_four (matrixUnits ρ)
    (fun g => (ρ g).property.1) hm
  have hcen : (z : G) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff (z : G)).mp
    change ((socleLiftProjection A) z).val = 1
    exact congrArg Subtype.val (e.map_eq_one_iff.mp hz)
  obtain ⟨c,hc⟩ := irreducible_center_scalar R ⟨z,hcen⟩
  have hs : (R (z : G))*(R (z : G)) = 1 := by
    rw [← map_mul]
    have h2 : (z : G)*(z : G) = 1 := congrArg Subtype.val (by simpa only [pow_two] using hz2)
    rw [h2,map_one]
  have hcc : c*c = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Module.End ℂ (ι → ℂ)) ≠ 0)
    change (c*c) • (1 : Module.End ℂ (ι → ℂ)) = 1 • (1 : Module.End ℂ (ι → ℂ))
    rw [hc,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at hs
    simpa only [one_smul] using hs
  have hcne : c ≠ 1 := by
    intro h
    have hzR : R (z : G) = R 1 := by
      have : R (z : G) = 1 := by simpa [h] using hc
      exact this.trans R.map_one.symm
    exact hz1 (Subtype.ext (hR hzR))
  have hzR : R (z : G) = -1 := by
    change R (z : G) = c • 1 at hc
    rw [hc,(mul_self_eq_one_iff.mp hcc).resolve_left hcne]
    exact neg_one_smul ℂ (1 : Module.End ℂ (ι → ℂ))
  let Z (i : Fin (2*k)) := R ((Y i : E) : G)
  have hsq (i : Fin (2*k)) : Z i * Z i = -1 := by
    have h := congrArg (fun a : E => R a.val) (hY i)
    simpa only [pow_two,Subgroup.coe_mul,map_mul,Z,hzR] using h
  have hxy (i j : Fin (2*k)) (hij : i ≠ j) : Z j * Z i = -(Z i * Z j) := by
    have h := congrArg (fun a : E => R a.val) (hYY i j hij)
    have h' : Z j * Z i = -(1 : Module.End ℂ (ι → ℂ)) * (Z i * Z j) := by
      simpa only [Subgroup.coe_mul,map_mul,Z,hzR] using h
    exact h'.trans (neg_one_mul (Z i * Z j))
  simpa only [Module.finrank_fintype_fun_eq_card] using anti_generator_weight_bound Z hsq hxy

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
