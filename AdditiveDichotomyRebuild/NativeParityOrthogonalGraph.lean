import AdditiveDichotomyRebuild.NativeBinaryGLCocycleOmega
import AdditiveDichotomyRebuild.NativePauliNormalizerTrace
import Mathlib.RepresentationTheory.Irreducible

/-! In aligned Pauli coordinates, the relative projective matrix of the two
sector lifts is the translation in the action on the off-diagonal Pauli lines. -/
namespace AdditiveDichotomyRebuild.NativeParityOrthogonalGraph

open NativeBinaryGLCocycle NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativePauliNormalizerTrace Representation Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

abbrev Label (d : ℕ) := Multiplicative (HyperbolicSpace d)

def labelAut (g : HyperbolicLinear d) : MulAut (Label d) where
  toFun p := Multiplicative.ofAdd (g p.toAdd)
  invFun p := Multiplicative.ofAdd (g.symm p.toAdd)
  left_inv p := g.symm_apply_apply p.toAdd
  right_inv p := g.apply_symm_apply p.toAdd
  map_mul' p r := map_add g p.toAdd r.toAdd

@[simp] theorem labelAut_ofAdd (g : HyperbolicLinear d) (p : HyperbolicSpace d) :
    labelAut g (Multiplicative.ofAdd p) = Multiplicative.ofAdd (g p) := rfl

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Group Γ]

/-- The actual action on matrices from the second sector to the first. -/
def offDiagonal (u v : Γ →* MatUnit ι) : Representation ℂ Γ (Mat ι) where
  toFun g :=
    { toFun := fun A => (u g : Mat ι) * A * (↑(v g)⁻¹ : Mat ι)
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp }
  map_one' := by
    apply LinearMap.ext
    intro A
    change (↑(u 1) : Mat ι) * A * (↑(v 1)⁻¹ : Mat ι) = A
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    change (↑(u (g*h)) : Mat ι) * A * (↑(v (g*h))⁻¹ : Mat ι) =
      (↑(u g) : Mat ι) * ((↑(u h) : Mat ι) * A * (↑(v h)⁻¹ : Mat ι)) * (↑(v g)⁻¹ : Mat ι)
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

@[simp] theorem offDiagonal_apply (u v : Γ →* MatUnit ι) (g : Γ) (A : Mat ι) :
    offDiagonal u v g A = (u g : Mat ι) * A * (↑(v g)⁻¹ : Mat ι) := rfl

private theorem conjugation_relative_commutes (s : System (Label d) ι) (U V : MatUnit ι)
    (a : MulAut (Label d)) (hU : RealizesAction s U a) (hV : RealizesAction s V a)
    (p : Label d) :
    project (s.representative p) * project (U * V⁻¹) =
      project (U * V⁻¹) * project (s.representative p) := by
  let r := a.symm p
  have hu : project U * project (s.representative r) * (project U)⁻¹ =
      project (s.representative p) := by
    simpa only [map_mul, map_inv, r, MulEquiv.apply_symm_apply] using hU r
  have hv : project V * project (s.representative r) * (project V)⁻¹ =
      project (s.representative p) := by
    simpa only [map_mul, map_inv, r, MulEquiv.apply_symm_apply] using hV r
  simp only [map_mul, map_inv]
  calc
    _ = (project U * project (s.representative r) * (project U)⁻¹) * (project U * (project V)⁻¹) := by
      rw [hu]
    _ = (project U * (project V)⁻¹) * (project V * project (s.representative r) * (project V)⁻¹) := by
      group
    _ = _ := by rw [hv]

variable [Nonempty ι]

private theorem relative_label (s : System (Label d) ι) (U V : MatUnit ι)
    (a : MulAut (Label d)) (hU : RealizesAction s U a) (hV : RealizesAction s V a) :
    ∃ x : HyperbolicSpace d, project (U * V⁻¹) = labelProjective s (Multiplicative.ofAdd x) := by
  obtain ⟨p,hp⟩ := projective_centralizer_representative s (U * V⁻¹)
    (conjugation_relative_commutes s U V a hU hV)
  exact ⟨p.toAdd, hp⟩

private theorem labelProjective_ofAdd_injective (s : System (Label d) ι) :
    Function.Injective (fun x : HyperbolicSpace d => labelProjective s (Multiplicative.ofAdd x)) :=
  fun _ _ h => congrArg Multiplicative.toAdd (projective_representatives_injective s h)

variable {Q : Subgroup (HyperbolicLinear d)}
variable (s : System (Label d) ι) (u v : Γ →* MatUnit ι) (q : Γ →* Q)
variable (hu : ∀ g, RealizesAction s (u g) (labelAut (q g : HyperbolicLinear d)))
variable (hv : ∀ g, RealizesAction s (v g) (labelAut (q g : HyperbolicLinear d)))

include hu in
private theorem translation_cocycle (c : Γ → HyperbolicSpace d)
    (hc : ∀ g, project (u g * (v g)⁻¹) = labelProjective s (Multiplicative.ofAdd (c g)))
    (g h : Γ) : c (g*h) = c g + (q g : HyperbolicLinear d) (c h) := by
  apply labelProjective_ofAdd_injective s
  let B := labelProjective s
  let a := (q g : HyperbolicLinear d)
  have hconj : project (u g) * B (Multiplicative.ofAdd (c h)) * (project (u g))⁻¹ =
      B (Multiplicative.ofAdd (a (c h))) := by
    simpa only [B, a, labelProjective_apply, labelAut_ofAdd, map_mul, map_inv] using
      hu g (Multiplicative.ofAdd (c h))
  change B (Multiplicative.ofAdd (c (g*h))) = B (Multiplicative.ofAdd (c g + a (c h)))
  calc
    _ = project (u (g*h) * (v (g*h))⁻¹) := (hc (g*h)).symm
    _ = (project (u g) * B (Multiplicative.ofAdd (c h)) * (project (u g))⁻¹) *
      B (Multiplicative.ofAdd (c g)) := by
      change _ = (project (u g) * labelProjective s (Multiplicative.ofAdd (c h)) *
        (project (u g))⁻¹) * labelProjective s (Multiplicative.ofAdd (c g))
      rw [← hc h, ← hc g]
      simp only [map_mul, map_inv, _root_.mul_inv_rev]
      group
    _ = _ := by
      rw [hconj, ← map_mul]
      exact congrArg (fun x : HyperbolicSpace d => B (Multiplicative.ofAdd x)) (add_comm _ _)

private theorem translation_factors
    (c : Γ → HyperbolicSpace d)
    (hc : ∀ g h, c (g*h) = c g + (q g : HyperbolicLinear d) (c h))
    (h0 : ∀ g, q g = 1 → c g = 0) (hq : Function.Surjective q) :
    ∃ b : Q → HyperbolicSpace d,
      (∀ x y, b (x*y) = b x + (x : HyperbolicLinear d) (b y)) ∧
      (∀ g, b (q g) = c g) := by
  have hcongr (g h : Γ) (he : q g = q h) : c g = c h := by
    have hker : q (g⁻¹*h) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have he' := hc g (g⁻¹*h)
    rw [mul_inv_cancel_left, h0 _ hker, map_zero, add_zero] at he'
    exact he'.symm
  choose r hr using hq
  let b : Q → HyperbolicSpace d := fun x => c (r x)
  refine ⟨b, ?_, fun g => hcongr _ _ (hr (q g))⟩
  intro x y
  have he : q (r (x*y)) = q (r x * r y) := by rw [map_mul, hr, hr, hr]
  change c (r (x*y)) = c (r x) + (x : HyperbolicLinear d) (c (r y))
  rw [hcongr _ _ he, hc, hr]

include hu hv in
/-- The original off-diagonal operators induce a factored affine action
on the actual projective Pauli lines. -/
theorem exists_affine_action_on_lines
    (hq : Function.Surjective q)
    (hker : ∀ g, q g = 1 → project (u g) = project (v g)) :
    ∃ b : Q → HyperbolicSpace d,
      (∀ x y, b (x*y) = b x + (x : HyperbolicLinear d) (b y)) ∧
      (∀ g x, project (u g * s.representative (Multiplicative.ofAdd x) * (v g)⁻¹) =
        labelProjective s (Multiplicative.ofAdd ((q g : HyperbolicLinear d) x + b (q g)))) := by
  choose c hc using fun g => relative_label s (u g) (v g) _ (hu g) (hv g)
  have h0 (g : Γ) (hg : q g = 1) : c g = 0 := by
    apply labelProjective_ofAdd_injective s
    change labelProjective s (Multiplicative.ofAdd (c g)) = labelProjective s 1
    rw [← hc, map_mul, map_inv, hker g hg, mul_inv_cancel]
    exact (map_one _).symm
  obtain ⟨b,hb,hbc⟩ := translation_factors q c (translation_cocycle s u v q hu c hc) h0 hq
  refine ⟨b,hb,fun g x => ?_⟩
  rw [hbc]
  have hg := hu g (Multiplicative.ofAdd x)
  change project (u g * s.representative (Multiplicative.ofAdd x) * (u g)⁻¹) =
    labelProjective s (Multiplicative.ofAdd ((q g : HyperbolicLinear d) x)) at hg
  calc
    _ = project (u g * s.representative (Multiplicative.ofAdd x) * (u g)⁻¹) *
        project (u g * (v g)⁻¹) := by
      rw [← map_mul]
      congr 1
      group
    _ = labelProjective s (Multiplicative.ofAdd
        ((q g : HyperbolicLinear d) x + c g)) := by
      rw [hg, hc]
      exact (map_mul _ _ _).symm

include hu hv in
theorem exists_fixed_projective_line (hd : 4 ≤ d) (hle : hyperbolicOmega d ≤ Q)
    [(Subgroup.subgroupOf (hyperbolicOmega d) Q).Normal]
    (hq : Function.Surjective q)
    (hker : ∀ g, q g = 1 → project (u g) = project (v g)) :
    ∃ p : Label d, ∀ g,
      project (u g * s.representative p * (v g)⁻¹) = labelProjective s p := by
  obtain ⟨b,hb,hact⟩ := exists_affine_action_on_lines s u v q hu hv hq hker
  obtain ⟨x,hx,_⟩ := normal_omega_existsUnique_affine_fixed hd hle b hb
  exact ⟨Multiplicative.ofAdd x, fun g => (hact g x).trans (by rw [hx (q g)])⟩

/-- The fixed projective Pauli line is an actual proper invariant line on
the off-diagonal matrices. -/
theorem not_irreducible_of_fixed_line (s : System (Label d) ι)
    (u v : Γ →* MatUnit ι) [Nontrivial (Label d)]
    (p : Label d)
    (hp : ∀ g, project (u g * s.representative p * (v g)⁻¹) = labelProjective s p) :
    ¬ IsIrreducible (offDiagonal u v) := by
  let A : Mat ι := s.representative p
  let L : Subrepresentation (offDiagonal u v) :=
    { toSubmodule := ℂ ∙ A
      apply_mem_toSubmodule := by
        intro g B hB
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hB
        have he := hp g
        change project (u g * s.representative p * (v g)⁻¹) = project (s.representative p) at he
        obtain ⟨z,hz⟩ := (project_eq_iff _ _).mp he
        have e := congrArg (fun X : MatUnit ι => (X : Mat ι)) hz
        have e' : offDiagonal u v g A = (z : ℂ) • A := by
          simpa only [A,offDiagonal_apply,Units.val_mul,scalarHom_val,smul_mul_assoc,one_mul] using e
        rw [map_smul,e']
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self A)) }
  intro h
  let : IsIrreducible (offDiagonal u v) := h
  have hL := eq_bot_or_eq_top L
  rcases hL with hL | hL
  · have hA : A ∈ L := Submodule.mem_span_singleton_self A
    rw [hL] at hA
    exact Units.ne_zero (s.representative p) hA
  · obtain ⟨r,hr⟩ := exists_ne p
    have hR : (s.representative r : Mat ι) ∈ L := by rw [hL]; trivial
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hR
    have he := congrArg ((operatorBasis s).coord r) hz
    simp only [map_smul, A, smul_eq_mul, ← operatorBasis_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hr, mul_zero] at he
    exact one_ne_zero he.symm

include hu hv in
theorem orthogonal_graph_not_irreducible (hd : 4 ≤ d) (hle : hyperbolicOmega d ≤ Q)
    [(Subgroup.subgroupOf (hyperbolicOmega d) Q).Normal]
    (hq : Function.Surjective q)
    (hker : ∀ g, q g = 1 → project (u g) = project (v g)) :
    ¬ IsIrreducible (offDiagonal u v) := by
  obtain ⟨p,hp⟩ := exists_fixed_projective_line s u v q hu hv hd hle hq hker
  let i : Fin d := ⟨0,by omega⟩
  have : Nontrivial (Label d) := by
    refine ⟨1,Multiplicative.ofAdd (Pi.single i 1,0),?_⟩
    intro h
    have he := congrArg (fun p : Label d => p.toAdd.1 i) h
    simp at he
  exact not_irreducible_of_fixed_line s u v p hp

end
end AdditiveDichotomyRebuild.NativeParityOrthogonalGraph
