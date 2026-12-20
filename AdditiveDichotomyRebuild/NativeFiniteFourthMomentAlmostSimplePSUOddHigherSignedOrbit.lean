import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUOddHigherSignedTrace
import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSpSignedOrbit

/-! Signed polar matrices from actual two-point orbits and one hyperbolic pair. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher

open Module Matrix Representation
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2700000

variable {S I : Type*} [Group S] [Fintype I] [DecidableEq I] [MulAction S I]
variable (c : S → I → ℂ) (A : Matrix I I ℂ)

def IsSignedInvariant (P : Matrix I I ℂ) : Prop :=
  ∀ g : S, ∀ x y : I, P (g • x) (g • y)=(c g x*c g y)*P x y

private theorem signedInvariant_mul_self
    (hc : ∀ g x, c g x*c g x=1)
    (hA : IsSignedInvariant c A) : IsSignedInvariant c (A*A) := by
  intro g x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [← ((MulAction.toPerm g : Equiv.Perm I).bijective.sum_comp
    (fun i : I => A (g • x) i*A i (g • y)))]
  simp only [MulAction.toPerm_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA g x i,hA g i y]
  calc
    c g x*c g i*A x i*(c g i*c g y*A i y) =
        (c g i*c g i)*(c g x*c g y*(A x i*A i y)) := by ring
    _ = _ := by rw [hc,one_mul]

private theorem signedInvariant_zero_of_flip {P : Matrix I I ℂ}
    (hP : IsSignedInvariant c P) {x y : I} {g : S}
    (hx : g • x=x) (hy : g • y=y) (hflip : c g x*c g y = -1) :
    P x y=0 := by
  have he := hP g x y
  rw [hx,hy,hflip] at he
  linear_combination he/2

/-- Pull the signed matrix square and the signed projection coefficients
from the rank-three geometry. The two local inputs are a sign reversal
on the orthogonal pair and the computed hyperbolic-pair square entry. -/
theorem field_three_signed_covariant_matrix_data
    (P : Matrix I I ℂ) (hPP : P*P=P) (htr₀ : P.trace≠0)
    (hc₂ : ∀ g x, c g x*c g x=1) (hP : IsSignedInvariant c P)
    (a b : I) {z : ℂ} (hA : IsSignedInvariant c A)
    (hdiag : ∀ x, A x x=0) (hdiag₂ : ∀ x, (A*A) x x=3*z^2)
    (hnon : A a b≠0) (hbase : (A*A) a b=2*z*A a b)
    (htrans : ∀ x, ∃ g : S, g • a=x)
    (hnonorb : ∀ x y, A x y≠0 → ∃ g : S, g • a=x ∧ g • b=y)
    (hflip : ∀ x y, x≠y → A x y=0 → ∃ g : S, g • x=x ∧ g • y=y ∧ c g x*c g y = -1) :
    let N := (Fintype.card I : ℂ)
    A*A=(3*z^2) • 1+(2*z) • A ∧
      (∃ u w : ℂ, P=u • 1+w • A) ∧
      (P.trace=N ∨ 4*P.trace=N ∨ 4*P.trace=3*N) := by
  have hs := signedInvariant_mul_self c A hc₂ hA
  have hAsq : A*A=(3*z^2) • 1+(2*z) • A := by
    ext x y
    by_cases hxy : x=y
    · subst y
      simp [hdiag₂,hdiag]
    · by_cases hxy₀ : A x y=0
      · obtain ⟨g,hgx,hgy,hg⟩ := hflip x y hxy hxy₀
        simp [signedInvariant_zero_of_flip c hs hgx hgy hg,hxy₀,Matrix.one_apply,hxy]
      · obtain ⟨g,hgx,hgy⟩ := hnonorb x y hxy₀
        have ha := hA g a b
        have hh := hs g a b
        rw [hgx,hgy] at ha hh
        rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_ne hxy,
          smul_zero,zero_add,smul_eq_mul,hh,ha,hbase]
        ring
  let u := P a a
  let w := P a b / A a b
  have hw : P a b=w*A a b := (div_mul_cancel₀ _ hnon).symm
  have hcoef : P=u • 1+w • A := by
    ext x y
    by_cases hxy : x=y
    · subst y
      obtain ⟨g,hgx⟩ := htrans x
      have he := hP g a a
      rw [hgx,hc₂,one_mul] at he
      simp [he,u,hdiag]
    · by_cases hxy₀ : A x y=0
      · obtain ⟨g,hgx,hgy,hg⟩ := hflip x y hxy hxy₀
        simp [signedInvariant_zero_of_flip c hP hgx hgy hg,Matrix.one_apply,hxy,hxy₀]
      · obtain ⟨g,hgx,hgy⟩ := hnonorb x y hxy₀
        have ha := hA g a b
        have hp := hP g a b
        rw [hgx,hgy] at ha hp
        rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hxy,smul_zero,zero_add,
          Matrix.smul_apply,smul_eq_mul,ha,hp,hw]
        ring
  have hcases := field_three_signed_projection_trace_cases A P hdiag ⟨a,b,hnon⟩ hAsq
    hcoef hPP htr₀
  exact ⟨hAsq,⟨u,w,hcoef⟩,hcases⟩


theorem field_three_signed_covariant_matrix_dimensions
    (P : Matrix I I ℂ) (hPP : P*P=P) (htr₀ : P.trace≠0)
    (hc₂ : ∀ g x, c g x*c g x=1) (hP : IsSignedInvariant c P)
    (a b : I) {z : ℂ} (hA : IsSignedInvariant c A)
    (hdiag : ∀ x, A x x=0) (hdiag₂ : ∀ x, (A*A) x x=3*z^2)
    (hnon : A a b≠0) (hbase : (A*A) a b=2*z*A a b)
    (htrans : ∀ x, ∃ g : S, g • a=x)
    (hnonorb : ∀ x y, A x y≠0 → ∃ g : S, g • a=x ∧ g • b=y)
    (hflip : ∀ x y, x≠y → A x y=0 → ∃ g : S, g • x=x ∧ g • y=y ∧ c g x*c g y = -1) :
    let N := (Fintype.card I : ℂ)
    P.trace=N ∨ 4*P.trace=N ∨ 4*P.trace=3*N := by
  exact (field_three_signed_covariant_matrix_data c A P hPP htr₀ hc₂ hP a b hA
    hdiag hdiag₂ hnon hbase htrans hnonorb hflip).2.2

theorem field_three_signed_orbit_dimensions [Finite S]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ S W) (L : I → W)
    (hc₁ : ∀ x, c 1 x=1) (hc : ∀ g k x, c (g*k) x=c g (k • x)*c k x)
    (hc₂ : ∀ g x, c g x*c g x=1)
    (hL : ∀ g x, σ g (L x)=c g x • L (g • x))
    (hspan : Submodule.span ℂ (Set.range L)=⊤) (hW : 0 < finrank ℂ W)
    (a b : I) {z : ℂ} (hA : IsSignedInvariant c A)
    (hdiag : ∀ x, A x x=0) (hdiag₂ : ∀ x, (A*A) x x=3*z^2)
    (hnon : A a b≠0) (hbase : (A*A) a b=2*z*A a b)
    (htrans : ∀ x, ∃ g : S, g • a=x)
    (hnonorb : ∀ x y, A x y≠0 → ∃ g : S, g • a=x ∧ g • b=y)
    (hflip : ∀ x y, x≠y → A x y=0 → ∃ g : S, g • x=x ∧ g • y=y ∧ c g x*c g y = -1) :
    let D := (finrank ℂ W : ℂ)
    let N := (Fintype.card I : ℂ)
    D=N ∨ 4*D=N ∨ 4*D=3*N := by
  obtain ⟨P,hPP,htr,hP⟩ := signed_point_orbit_projection σ L c hc₁ hc hc₂ hL hspan
  have htr₀ : P.trace≠0 := by rw [htr]; exact Nat.cast_ne_zero.mpr hW.ne'
  have he := field_three_signed_covariant_matrix_dimensions c A P hPP htr₀ hc₂ hP a b hA
    hdiag hdiag₂ hnon hbase htrans hnonorb hflip
  rwa [htr] at he

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple.PSUOddHigher
