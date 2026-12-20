import AdditiveDichotomyRebuild.NativeDihedralWidthSectorKernel
import CFSG.Quasithin.Background.A3ComponentsBasic

/-! The terminal derived group maps onto each actual perfect sector core. -/
namespace AdditiveDichotomyRebuild.NativeDihedralSocleExtraction

open CFSG.Quasithin NativeWeilFusionCapacity

noncomputable section

variable {P T : Type} [Group P] [Group T]

/-- The terminal derived subgroup of the finite physical width group. -/
abbrev WidthResidual (P : Type) [Group P] := perfectCore (⊤ : Subgroup P)

instance widthResidualPerfect [Finite P] : Group.IsPerfect (WidthResidual P) :=
  Subgroup.isPerfect_iff.mpr (perfectCore_perfect ⊤)

theorem widthResidual_eq_of_solvable_quotient [Finite T] (N : Subgroup T)
    [N.Normal] [Group.IsPerfect N] [Group.IsSolvable (T ⧸ N)] :
    WidthResidual T = N := by
  apply le_antisymm
  · exact fun j hj => mem_normal_of_isPerfect N (WidthResidual T).subtype ⟨j, hj⟩
  · have hN : perfectCore N = N :=
      perfectCore_eq_self_of_perfect (Subgroup.isPerfect_iff.mp inferInstance)
    rw [← hN]
    exact perfectCore_mono le_top

/-- Terminal derived elements land in the classified normal core, and
every element of that core has an actual width residual preimage. -/
def residualProjection [Finite P] (f : P →* T) (N : Subgroup T)
    [N.Normal] [Group.IsSolvable (T ⧸ N)] : WidthResidual P →* N :=
  (f.comp (WidthResidual P).subtype).codRestrict N
    (mem_normal_of_isPerfect N (f.comp (WidthResidual P).subtype))

theorem residualProjection_surjective [Finite P] [Finite T]
    (f : P →* T) (hf : Function.Surjective f) (N : Subgroup T)
    [N.Normal] [Group.IsPerfect N] [Group.IsSolvable (T ⧸ N)] :
    Function.Surjective (residualProjection f N) := by
  have he : (WidthResidual P).map f = N := by
    rw [WidthResidual, map_perfectCore, Subgroup.map_top_of_surjective f hf,
      ← WidthResidual, widthResidual_eq_of_solvable_quotient N]
  intro x
  have hx : x.val ∈ (WidthResidual P).map f := he.symm ▸ x.property
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩

end

end AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
