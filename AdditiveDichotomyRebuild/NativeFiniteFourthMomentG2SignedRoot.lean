import AdditiveDichotomyRebuild.NativeFiniteFourthMomentG2RootWeights

/-! The sum of a highest-root unit and its inverse is nonscalar, while
its symmetry under changing sign halves the conjugation orbit. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

noncomputable section
set_option backward.isDefEq.respectTransparency false

def g2SignGroup (K : Type) [Field K] : Subgroup Kˣ where
  carrier := {s | s=1 ∨ s= -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro x (rfl | rfl) <;> simp

def g2SignGroup_equiv_bool {K : Type} [Field K] (h₂ : (2:K) ≠ 0) :
    Bool ≃ g2SignGroup K := by
  let f : Bool → g2SignGroup K := fun b => if b then ⟨1,Or.inl rfl⟩ else ⟨-1,Or.inr rfl⟩
  have hNeg : (-1 : Kˣ) ≠ 1 := by
    intro h
    have he := congrArg Units.val h
    change (-1:K)=1 at he
    exact h₂ (by linear_combination -he)
  have hi : Function.Injective f := by
    intro x y he
    have he' := congrArg Subtype.val he
    cases x <;> cases y <;> simp_all [f, hNeg, Ne.symm hNeg]
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases hx with rfl | rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  exact Equiv.ofBijective f ⟨hi,hs⟩

theorem g2SignGroup_card {K : Type} [Field K] (h₂ : (2:K) ≠ 0) :
    Nat.card (g2SignGroup K) = 2 := by
  rw [← Nat.card_congr (g2SignGroup_equiv_bool h₂),Nat.card_eq_fintype_card,Fintype.card_bool]

variable {K : Type} [Field K] [Finite K]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem g2SignedRoot_nonscalar {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp₅ : 5 ≤ p)
    (σ : adjointGroup .G2 K →* Module.End ℂ V)
    (hn : σ (g2Root 7 (1:K)) ≠ 1) (c : ℂ) :
    σ (g2Root 7 (1:K))+σ (g2Root 7 (-1:K)) ≠ c • (1:Module.End ℂ V) := by
  intro h
  let C := σ (g2Root 7 (1:K))
  let D := σ (g2Root 7 (-1:K))
  let root : Multiplicative K →* adjointGroup .G2 K :=
    { toFun := fun x => g2Root 7 x.toAdd
      map_one' := g2Root_zero 7
      map_mul' := fun x y => g2Root_add 7 x.toAdd y.toAdd }
  have hpC : C^p = 1 := by
    change ((σ.comp root) (Multiplicative.ofAdd (1:K)))^p=1
    have h1 : (Multiplicative.ofAdd (1:K))^p = 1 := by
      apply Multiplicative.toAdd.injective
      change p • (1:K)=0
      rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul]
    rw [← map_pow,h1,map_one]
  letI : NeZero p := ⟨hp.ne_zero⟩
  let ξ : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/p)
  have hξ : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨B,μ,hB⟩ := CFSG.RankThree.PartOne.exists_basis_common_eigenvectors_of_pow_eq_one
    hξ (fun _ : Unit => C) (fun _ _ => Commute.refl _) (fun _ => hpC)
  obtain ⟨i,hi⟩ : ∃ i, μ () i ≠ 1 := by
    by_contra! hAll
    apply hn
    change C=1
    apply B.ext
    intro i
    rw [show C (B i)=μ () i • B i from hB () i,hAll i,one_smul,Module.End.one_apply]
  let v := B i
  let «λ» := μ () i
  have hv : v ≠ 0 := B.ne_zero i
  have he : C v = «λ» • v := hB () i
  have hLambdaPow : «λ»^p=1 := by
    have hV : C.HasEigenvector «λ» v := ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
    have hx := hV.pow_apply p
    rw [hpC,Module.End.one_apply] at hx
    exact smul_left_injective ℂ hv (hx.symm.trans (one_smul _ _).symm)
  have h2 : (2:K) ≠ 0 := by
    intro hx
    have hpd := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast hx)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2:ℕ)) (by omega : 2<p)) hpd
  let H := g2LongTorus (Units.mk0 (2:K) h2)
  have hH : H*g2Root 7 (1:K)*H⁻¹ = g2Root 7 (2:K) := by
    have hh := g2LongTorus_conj_highest (Units.mk0 (2:K) h2) (1:K)
    simpa only [H,MulAut.conj_apply,Units.val_mk0,mul_one] using hh
  have hTwo : σ (g2Root 7 (2:K)) = C*C := by
    change σ (g2Root 7 (2:K)) = σ (g2Root 7 (1:K))*σ (g2Root 7 (1:K))
    rw [← map_mul,← g2Root_add,one_add_one_eq_two]
  let w := σ H⁻¹ v
  have hw : w ≠ 0 := by
    intro hz
    have hx := congrArg (σ H) hz
    change σ H (σ H⁻¹ v) = σ H 0 at hx
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,map_zero] at hx
    exact hv hx
  have hCW : C w = («λ»*«λ») • w := by
    have hMove : g2Root 7 (1:K)*H⁻¹ = H⁻¹*g2Root 7 (2:K) := by
      rw [← hH]
      group
    have hx := DFunLike.congr_fun (congrArg σ hMove) v
    simp only [map_mul] at hx
    change (C*σ H⁻¹) v = (σ H⁻¹*σ (g2Root 7 (2:K))) v at hx
    rw [hTwo,Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,he,map_smul,
      he,smul_smul,map_smul] at hx
    exact hx
  have hCD : C*D=1 := by
    change σ (g2Root 7 (1:K))*σ (g2Root 7 (-1:K))=1
    rw [← map_mul,← g2Root_add,add_neg_cancel,g2Root_zero,map_one]
  have hpoly : C*C+1=c • C := calc
    _ = C*C+C*D := by rw [hCD]
    _ = C*(C+D) := by rw [mul_add]
    _ = _ := by
      rw [show C+D=c • (1:Module.End ℂ V) from h,mul_smul_comm,mul_one]
  have hEig {x : V} {l : ℂ} (hx : x ≠ 0) (hc : C x=l • x) :
      l*l+1=c*l := by
    apply smul_left_injective ℂ hx
    change (l*l+1) • x = (c*l) • x
    have hp' := DFunLike.congr_fun hpoly x
    simpa only [LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.smul_apply,hc,map_smul,smul_smul,add_smul,one_smul] using hp'
  have hvp := hEig hv he
  have hwp := hEig hw hCW
  have hLambdaPoly : («λ»-1)*(«λ»^3-1)=0 := by linear_combination hwp - «λ»*hvp
  have hLambdaCubed : «λ»^3=1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hLambdaPoly).resolve_left (sub_ne_zero.mpr hi))
  have hcop : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 (by omega)
  have hh : «λ»^(p.gcd 3)=1 := pow_gcd_eq_one.mpr ⟨hLambdaPow,hLambdaCubed⟩
  rw [hcop.gcd_eq_one,pow_one] at hh
  exact hi hh

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
