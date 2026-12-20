import CFSG.LieType.Steinberg.RankTwo.G2Comm

/-! The two independent commutator pairs in the highest-root radical
of the actual (G_2) model, with its split torus. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.Chevalley.RootWalk
open CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.RankTwo
open scoped commutatorElement BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K]

local instance : NeZero (Tag.rank .G2) := ⟨by decide⟩

/-- Numbered root coordinates from the certified (G_2) table. -/
def g2Root (i : ℕ) (t : K) : adjointGroup .G2 K :=
  xPar (rootOperatorFamily .G2) (g2CommRoot i) t

@[simp] theorem g2Root_zero (i : ℕ) : g2Root i (0:K) = 1 := xPar_zero _

theorem g2Root_add (i : ℕ) (t u : K) : g2Root i (t+u) = g2Root i t*g2Root i u :=
  xPar_add _ _ _

theorem g2Root_inv (i : ℕ) (t : K) : (g2Root i t)⁻¹ = g2Root i (-t) :=
  xPar_neg _ _

theorem g2Root_injective {i : ℕ} (hi : i < 12) : Function.Injective (g2Root i : K → _) :=
  xPar_injective (isRoot_rootCertificate_root (τ := .G2) (k := i)
    (by rw [g2CommRoot_length]; exact hi))

theorem g2Root_commute {i j : ℕ} (hi : i < 12) (hj : j < 12)
    (h : g2CommCommutes i j = true) (s t : K) :
    Commute (g2Root i s) (g2Root j t) := commute_of_g2CommCommutes hi hj h s t

theorem g2Root_commutator_first (s t : K) :
    ⁅g2Root 0 s,g2Root 3 t⁆ = g2Root 7 (s*t) := by
  have h := g2CommHolds_factors (K := K) (a := 0) (b := 3)
    (by decide) (by decide) (by decide) (by decide) s t
  have hF : g2CommFactors 0 3 = [(1,1,7,1)] := by decide
  rw [hF] at h
  simpa [g2Root] using h

theorem g2Root_commutator_second (s t : K) :
    ⁅g2Root 4 s,g2Root 8 t⁆ = g2Root 7 (3*s*t) := by
  have h := g2CommHolds_factors (K := K) (a := 4) (b := 8)
    (by decide) (by decide) (by decide) (by decide) s t
  have hF : g2CommFactors 4 8 = [(1,1,7,3)] := by decide
  rw [hF] at h
  simpa [g2Root] using h

/-- The abelian root coordinates, including the long-root center. -/
def g2AbelianRoot : Multiplicative ((K × K) × K) →* adjointGroup .G2 K where
  toFun w := (g2Root 3 w.toAdd.1.1 * g2Root 8 w.toAdd.1.2) * g2Root 7 w.toAdd.2
  map_one' := by
    change g2Root 3 (0:K) * g2Root 8 0 * g2Root 7 0 = 1
    simp
  map_mul' w z := by
    change (g2Root 3 (w.toAdd.1.1+z.toAdd.1.1) *
      g2Root 8 (w.toAdd.1.2+z.toAdd.1.2))*g2Root 7 (w.toAdd.2+z.toAdd.2) = _
    let A := g2Root 3 w.toAdd.1.1
    let B := g2Root 8 w.toAdd.1.2
    let C := g2Root 7 w.toAdd.2
    let A' := g2Root 3 z.toAdd.1.1
    let B' := g2Root 8 z.toAdd.1.2
    let C' := g2Root 7 z.toAdd.2
    have hBA : Commute B A' := g2Root_commute (by decide) (by decide) (by decide) _ _
    have hCA : Commute C A' := g2Root_commute (by decide) (by decide) (by decide) _ _
    have hCB : Commute C B' := g2Root_commute (by decide) (by decide) (by decide) _ _
    rw [g2Root_add,g2Root_add,g2Root_add]
    change (A*A'*(B*B'))*(C*C') = (A*B*C)*(A'*B'*C')
    rw [← hBA.mul_mul_mul_comm A B',← (hCA.mul_right hCB).mul_mul_mul_comm (A*B) C'] <;> group

@[simp] theorem g2AbelianRoot_apply (b c d : K) :
    g2AbelianRoot (Multiplicative.ofAdd ((b,c),d)) =
      g2Root 3 b*g2Root 8 c*g2Root 7 d := rfl

private theorem g2Root_conj_of_commutator {x y z : adjointGroup .G2 K}
    (h : ⁅x,y⁆ = z) : x*y*x⁻¹ = z*y := by
  rw [← h,commutatorElement_def]
  group

private theorem g2Root_conj_first (s b c d : K) :
    MulAut.conj (g2Root 0 s) (g2AbelianRoot (Multiplicative.ofAdd ((b,c),d))) =
      g2AbelianRoot (Multiplicative.ofAdd ((b,c), d+s*b)) := by
  let x := g2Root 0 s
  have hb : MulAut.conj x (g2Root 3 b) = g2Root 7 (s*b)*g2Root 3 b :=
    g2Root_conj_of_commutator (g2Root_commutator_first s b)
  have hc : MulAut.conj x (g2Root 8 c) = g2Root 8 c := by
    change x*g2Root 8 c*x⁻¹ = _
    rw [show x*g2Root 8 c=g2Root 8 c*x from
      (g2Root_commute (by decide) (by decide) (by decide) s c).eq,mul_inv_cancel_right]
  have hd : MulAut.conj x (g2Root 7 d) = g2Root 7 d := by
    change x*g2Root 7 d*x⁻¹ = _
    rw [show x*g2Root 7 d=g2Root 7 d*x from
      (g2Root_commute (by decide) (by decide) (by decide) s d).eq,mul_inv_cancel_right]
  simp only [g2AbelianRoot_apply,show g2Root 0 s=x from rfl,map_mul,hb,hc,hd,g2Root_add]
  have h₁ : Commute (g2Root 7 (s*b)) (g2Root 3 b) :=
    g2Root_commute (by decide) (by decide) (by decide) _ _
  have h₂ : Commute (g2Root 7 (s*b)) (g2Root 8 c) :=
    g2Root_commute (by decide) (by decide) (by decide) _ _
  have h₃ : Commute (g2Root 7 (s*b)) (g2Root 7 d) :=
    g2Root_commute (by decide) (by decide) (by decide) _ _
  rw [h₁.eq,mul_assoc (g2Root 3 b),h₂.eq,← mul_assoc (g2Root 3 b),mul_assoc (g2Root 3 b*g2Root 8 c),h₃.eq]

private theorem g2Root_conj_second (s b c d : K) :
    MulAut.conj (g2Root 4 s) (g2AbelianRoot (Multiplicative.ofAdd ((b,c),d))) =
      g2AbelianRoot (Multiplicative.ofAdd ((b,c), d+3*s*c)) := by
  let x := g2Root 4 s
  have hb : MulAut.conj x (g2Root 3 b) = g2Root 3 b := by
    change x*g2Root 3 b*x⁻¹ = _
    rw [show x*g2Root 3 b=g2Root 3 b*x from
      (g2Root_commute (by decide) (by decide) (by decide) s b).eq,mul_inv_cancel_right]
  have hc : MulAut.conj x (g2Root 8 c) = g2Root 7 (3*s*c)*g2Root 8 c :=
    g2Root_conj_of_commutator (g2Root_commutator_second s c)
  have hd : MulAut.conj x (g2Root 7 d) = g2Root 7 d := by
    change x*g2Root 7 d*x⁻¹ = _
    rw [show x*g2Root 7 d=g2Root 7 d*x from
      (g2Root_commute (by decide) (by decide) (by decide) s d).eq,mul_inv_cancel_right]
  simp only [g2AbelianRoot_apply,show g2Root 4 s=x from rfl,map_mul,hb,hc,hd,g2Root_add]
  have h₁ : Commute (g2Root 7 (3*s*c)) (g2Root 8 c) :=
    g2Root_commute (by decide) (by decide) (by decide) _ _
  have h₂ : Commute (g2Root 7 (3*s*c)) (g2Root 7 d) :=
    g2Root_commute (by decide) (by decide) (by decide) _ _
  rw [h₁.eq,← mul_assoc (g2Root 3 b),mul_assoc (g2Root 3 b*g2Root 8 c),h₂.eq]

/-- Both translations of the middle weights, with literal root elements. -/
theorem g2AbelianRoot_conj_translations (h3 : (3:K) ≠ 0) (u v b c d : K) :
    MulAut.conj (g2Root 0 u * g2Root 4 (v/3))
        (g2AbelianRoot (Multiplicative.ofAdd ((b,c),d))) =
      g2AbelianRoot (Multiplicative.ofAdd ((b,c), d+u*b+v*c)) := by
  rw [map_mul,MulAut.mul_apply,g2Root_conj_second,g2Root_conj_first]
  have he : 3*(v/3) = v := by field_simp [h3]
  rw [he,show d+v*c+u*b = d+u*b+v*c by ring]

/-- The long simple coroot gives a surjective scalar parameter on the
highest long root. -/
def g2LongTorus (s : Kˣ) : adjointGroup .G2 K := torusElement .G2 K 0 s

private def g2TorusScalar (i : ℕ) (s : Kˣ) : K :=
  ↑(s^(∑ j, Tag.cartan .G2 (0 : Fin (Tag.rank .G2)) j * g2CommRoot i j))

theorem g2LongTorus_conj_root {i : ℕ} (hi : i < 12) (s : Kˣ) (t : K) :
    MulAut.conj (g2LongTorus s) (g2Root i t) = g2Root i (g2TorusScalar i s*t) := by
  have hα := isRoot_rootCertificate_root (τ := .G2) (k := i)
    (by rw [g2CommRoot_length]; exact hi)
  change torusElement .G2 K 0 s * xPar (rootOperatorFamily .G2) (g2CommRoot i) t *
    (torusElement .G2 K 0 s)⁻¹ = xPar (rootOperatorFamily .G2) (g2CommRoot i) _
  rw [xPar_of_isRoot hα,xPar_of_isRoot hα]
  exact (rootOperatorFamily .G2).torusElement_mul_eltElement_mul_inv 0 s ⟨_,hα⟩ t

theorem g2TorusScalar_highest (s : Kˣ) : g2TorusScalar 7 s = (s:K) := by
  unfold g2TorusScalar
  rw [show ∑ j, Tag.cartan .G2 (0 : Fin (Tag.rank .G2)) j * g2CommRoot 7 j = 1 by decide,zpow_one]

theorem g2LongTorus_conj_highest (s : Kˣ) (t : K) :
    MulAut.conj (g2LongTorus s) (g2Root 7 t) = g2Root 7 ((s:K)*t) := by
  rw [g2LongTorus_conj_root (by decide),g2TorusScalar_highest]

def g2TorusMiddleAction (s : Kˣ) (x : K×K) : K×K :=
  (g2TorusScalar 3 s*x.1,g2TorusScalar 8 s*x.2)

theorem g2AbelianRoot_conj_torus (s : Kˣ) (b c d : K) :
    MulAut.conj (g2LongTorus s) (g2AbelianRoot (Multiplicative.ofAdd ((b,c),d))) =
      g2AbelianRoot (Multiplicative.ofAdd (g2TorusMiddleAction s (b,c),(s:K)*d)) := by
  simp only [g2AbelianRoot_apply,g2TorusMiddleAction,map_mul,
    g2LongTorus_conj_root (i := 3) (by decide),g2LongTorus_conj_root (i := 8) (by decide),
    g2LongTorus_conj_highest]

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
