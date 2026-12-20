import AdditiveDichotomyRebuild.NativeWeilSectorSubdirectGraph
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityBinary
import AdditiveDichotomyRebuild.NativeDihedralWidthAssembly
import AdditiveDichotomyRebuild.NativeBinaryUnitaryLift
import Mathlib.GroupTheory.NoncommCoprod

/-! Use the binary even-rank universal cover on each individual factor.
Perfect lift uniqueness makes the lifts commute in the actual matrix group. -/
namespace AdditiveDichotomyRebuild.NativeCyclicWeilFusion

open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LieType.Universal.Unitary
open CFSG.LieType.Steinberg
open NativeCFSGUnitaryModularDegrees NativeWeilFusionCapacity NativeWeilSectorSubdirectGraph
open NativeDihedralSocleExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] [Finite K] [CharP K 2] {r : ℕ}

abbrev BinaryProjectiveSU (K : Type) [Field K] (r : ℕ) := StatedProj (StatedSU r 2 K)

/-- Quotient the original antidiagonal special unitary group by its
scalar matrices using the pinned ordinary special unitary model. -/
def binaryUnitaryCover (hK : Nat.card K = 4) (r : ℕ) : StandardSU K r →* BinaryProjectiveSU K r :=
  (QuotientGroup.mk' _).comp (equivStatedSU (p:=2) (f:=1) (by simpa using hK) r).toMonoidHom

theorem binaryUnitaryCover_surjective (hK : Nat.card K = 4) (r : ℕ) :
    Function.Surjective (binaryUnitaryCover hK r) :=
  (QuotientGroup.mk'_surjective _).comp (equivStatedSU (p:=2) (f:=1) (by simpa using hK) r).surjective

/-- The ordinary even-rank cover lifts through a finite central extension. -/
theorem standardSU_lift_even (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    {E Q : Type} [Group E] [Finite E] [Group Q] (π : E →* Q)
    (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E) (f : StandardSU K r →* Q) :
    ∃ u : StandardSU K r →* E, π.comp u = f := by
  let e := equivStatedSU (p:=2) (f:=1) (by simpa using hK) r
  obtain ⟨u,hu,_⟩ := NativeBinaryUnitaryLift.statedSU_existsUnique_lift_of_central_two
    (by simpa using hK) he hr hπ hc
    (f.comp e.symm.toMonoidHom)
  refine ⟨u.comp e.toMonoidHom,MonoidHom.ext (fun x => ?_)⟩
  have h := DFunLike.congr_fun hu (e x)
  change π (u (e x)) = f (e.symm (e x)) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Commuting images in a central quotient have commuting perfect lifts. -/
theorem perfect_lifts_commute {D E Q B : Type} [Group D] [Group E] [Group Q] [Group B]
    [Group.IsPerfect D] (π : E →* Q) (hc : π.ker ≤ Subgroup.center E)
    (u : D →* E) (v : B →* E) (h : ∀ a b, Commute (π (u a)) (π (v b))) :
    ∀ a b, Commute (u a) (v b) := by
  intro a b
  let u' := (MulAut.conj (v b)).toMonoidHom.comp u
  have hu : π.comp u' = π.comp u := by
    ext x
    change π (v b * u x * (v b)⁻¹) = π (u x)
    rw [map_mul,map_mul,map_inv,(h x b).symm.eq,mul_assoc,mul_inv_cancel,mul_one]
  have hu' := eq_of_comp_eq_of_isPerfect hc hu
  have hxb : v b * u a * (v b)⁻¹ = u a := DFunLike.congr_fun hu' a
  exact ((mul_inv_eq_iff_eq_mul).mp hxb).symm

/-- A product of three even binary special unitary groups lifts through
any finite central extension, one commuting factor at a time. -/
theorem standardSU_triple_lift_even (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    {E Q : Type} [Group E] [Finite E] [Group Q] (π : E →* Q)
    (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E)
    (f : (StandardSU K r × StandardSU K r) × StandardSU K r →* Q) :
    ∃ u : (StandardSU K r × StandardSU K r) × StandardSU K r →* E, π.comp u = f := by
  let A := StandardSU K r
  letI : Group.IsPerfect A := standardSU_perfect hK (by omega)
  let b₁ : A →* (A × A) × A := (MonoidHom.inl (A×A) A).comp (MonoidHom.inl A A)
  let b₂ : A →* (A × A) × A := (MonoidHom.inl (A×A) A).comp (MonoidHom.inr A A)
  let b₃ : A →* (A × A) × A := MonoidHom.inr (A×A) A
  obtain ⟨u,hu⟩ := standardSU_lift_even hK he hr π hπ hc (f.comp b₁)
  obtain ⟨v,hv⟩ := standardSU_lift_even hK he hr π hπ hc (f.comp b₂)
  obtain ⟨w,hw⟩ := standardSU_lift_even hK he hr π hπ hc (f.comp b₃)
  have hu' (x : A) : π (u x) = f ((x,1),1) := DFunLike.congr_fun hu x
  have hv' (x : A) : π (v x) = f ((1,x),1) := DFunLike.congr_fun hv x
  have hw' (x : A) : π (w x) = f ((1,1),x) := DFunLike.congr_fun hw x
  have huv := perfect_lifts_commute π hc u v (fun a b => by
    rw [hu',hv']
    exact (show Commute (((a,1),1) : (A×A)×A) ((1,b),1) by simp [Commute,SemiconjBy]).map f)
  have huw := perfect_lifts_commute π hc u w (fun a b => by
    rw [hu',hw']
    exact (show Commute (((a,1),1) : (A×A)×A) ((1,1),b) by simp [Commute,SemiconjBy]).map f)
  have hvw := perfect_lifts_commute π hc v w (fun a b => by
    rw [hv',hw']
    exact (show Commute (((1,a),1) : (A×A)×A) ((1,1),b) by simp [Commute,SemiconjBy]).map f)
  let F := (u.noncommCoprod v huv).noncommCoprod w (fun x y => (huw x.1 y).mul_left (hvw x.2 y))
  refine ⟨F,MonoidHom.ext (fun x => ?_)⟩
  rcases x with ⟨⟨a,b⟩,c⟩
  change π ((u a * v b) * w c) = f ((a,b),c)
  rw [map_mul,map_mul,hu',hv',hw',←map_mul,←map_mul]
  simp

/-- An independent pair of actual projective sector quotients produces
two commuting ordinary special unitary actions in the original group. -/
theorem exists_commuting_SU_lifts_of_independent_sectors
    (hK : Nat.card K = 4) (he : Even r) (hr : 8 ≤ r)
    {D : Type} [Group D] [Finite D]
    (f g h : D →* BinaryProjectiveSU K r)
    (hfg : Function.Surjective (f.prod g)) (hh : Function.Surjective h)
    (hcen : ((f.prod g).prod h).ker ≤ Subgroup.center D) :
    ∃ u v : StandardSU K r →* D,
      f.comp u = binaryUnitaryCover hK r ∧ g.comp v = binaryUnitaryCover hK r ∧
      ∀ a b, Commute (u a) (v b) := by
  let A := StandardSU K r
  let Q := BinaryProjectiveSU K r
  letI : Group.IsPerfect A := standardSU_perfect hK (by omega)
  letI : IsSimpleGroup Q := projectiveSU_simple hK (by omega)
  let q := binaryUnitaryCover hK r
  rcases triple_surjective_or_pair_kernel_le f g h hfg hh with hAll | hDep
  · let π := (f.prod g).prod h
    let l : A →* (Q × Q) × Q := (q.prod 1).prod 1
    let m : A →* (Q × Q) × Q := ((1 : A →* Q).prod q).prod 1
    obtain ⟨u,hu⟩ := standardSU_lift_even hK he hr π hAll hcen l
    obtain ⟨v,hv⟩ := standardSU_lift_even hK he hr π hAll hcen m
    have hu' (a : A) : π (u a) = ((q a,1),1) := DFunLike.congr_fun hu a
    have hv' (b : A) : π (v b) = ((1,q b),1) := DFunLike.congr_fun hv b
    refine ⟨u,v,MonoidHom.ext (fun a => congrArg (fun x => x.1.1) (hu' a)),
      MonoidHom.ext (fun b => congrArg (fun x => x.1.2) (hv' b)),perfect_lifts_commute π hcen u v ?_⟩
    intro a b
    rw [hu',hv']
    simp [Commute,SemiconjBy]
  · let π := f.prod g
    have hCentral : π.ker ≤ Subgroup.center D := by
      intro x hx
      exact hcen (MonoidHom.mem_ker.mpr (Prod.ext (MonoidHom.mem_ker.mp hx)
        (MonoidHom.mem_ker.mp (hDep hx))))
    obtain ⟨u,hu⟩ := standardSU_lift_even hK he hr π hfg hCentral (q.prod 1)
    obtain ⟨v,hv⟩ := standardSU_lift_even hK he hr π hfg hCentral ((1 : A →* Q).prod q)
    have hu' (a : A) : π (u a) = (q a,1) := DFunLike.congr_fun hu a
    have hv' (b : A) : π (v b) = (1,q b) := DFunLike.congr_fun hv b
    refine ⟨u,v,MonoidHom.ext (fun a => congrArg Prod.fst (hu' a)),
      MonoidHom.ext (fun b => congrArg Prod.snd (hv' b)),perfect_lifts_commute π hCentral u v ?_⟩
    intro a b
    rw [hu',hv']
    simp [Commute,SemiconjBy]

end
end AdditiveDichotomyRebuild.NativeCyclicWeilFusion
