import AdditiveDichotomyRebuild.NativeDihedralSocleExtraction
import AdditiveDichotomyRebuild.NativeParityPrimeRankThreeSchreier
import AdditiveDichotomyRebuild.NativeResidualTensorFactorsCentral
import AdditiveDichotomyRebuild.NativeResidualAlmostSimple
import AdditiveDichotomyRebuild.NativeWeilFusionCapacityCenterless
import CFSG.GroupTheory.PerfectResidualNodes
import Mathlib.GroupTheory.Goursat

/-! The graph of the actual projective Weil sectors is forced once
fusion rules out two independent simple factors. -/
namespace AdditiveDichotomyRebuild.NativeWeilSectorSubdirectGraph

open NativeResidualAlmostSimple NativePauliRankThreeCore
open NativeResidualTensorFactorsCentral
open NativeWeilFusionCapacity Representation
open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial (SchreierFor)
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Γ Q : Type} [Group Γ] [Finite Γ] [Group Q] [Finite Q]

/-- A faithful almost-simple projective image with solvable outer group
has its actual socle as the image of the source terminal derived subgroup. -/
theorem terminal_derived_maps_to_actual_socle
    (A : AlmostSimpleData Q) [Group.IsSolvable (Outer A.simpleSubgroup)]
    (f : Γ →* Q) (hf : Function.Surjective f) :
    (perfectResidual Γ).map f = A.simpleSubgroup := by
  let N := A.simpleSubgroup
  letI : N.Normal := A.minimalNormal.1
  letI : IsSimpleGroup N := A.simple
  have hK : (MulAut.conjNormal (H := N)).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).mpr A.conjugation_injective
  have hK3 : Nat.card (MulAut.conjNormal (H := N)).ker ∣ 3 := by rw [hK]; simp
  have hSolv := quotient_solvable_of_conjugation_kernel_card_dvd_three N hK3
  obtain ⟨r,hr⟩ := (CFSG.isSolvable_quotient_iff_exists_derivedSeries_le N).mp hSolv
  rw [finite_perfectResidual_map_eq f hf]
  refine le_antisymm ((iInf_le _ r).trans hr) ?_
  exact perfect_subgroup_le_perfectResidual N (simple_perfect N A.nonabelian)

/-- The three sector maps in the Weil argument restrict onto the actual
simple socles, using only the catalogue and Schreier theorem on those
socles. The equality is on the original source elements. -/
theorem exists_terminal_derived_projection
    (classify : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Catalog S)
    (schreier : SchreierFor Catalog) (A : AlmostSimpleData Q)
    (f : Γ →* Q) (hf : Function.Surjective f) :
    ∃ p : perfectResidual Γ →* A.simpleSubgroup,
      Function.Surjective p ∧ ∀ x, (p x).val = f x.val := by
  letI : IsSimpleGroup A.simpleSubgroup := A.simple
  have hNonAb : ∃ a b : A.simpleSubgroup, a*b ≠ b*a := by
    by_contra h
    push Not at h
    exact A.nonabelian (IsMulCommutative.of_comm h)
  letI : Group.IsSolvable (Outer A.simpleSubgroup) :=
    schreier A.simpleSubgroup hNonAb (classify A.simpleSubgroup)
  have hImage := terminal_derived_maps_to_actual_socle A f hf
  let p := (f.comp (perfectResidual Γ).subtype).codRestrict A.simpleSubgroup
    (fun x => hImage ▸ Subgroup.mem_map_of_mem f x.property)
  refine ⟨p,?_ ,fun _ => rfl⟩
  intro y
  have hy : y.val ∈ (perfectResidual Γ).map f := hImage.symm ▸ y.property
  obtain ⟨x,hx,hxy⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

variable {D S T : Type} [Group D] [Group S] [Group T]
  [IsSimpleGroup S] [IsSimpleGroup T]

/-- Two simple images of the same actual subgroup either have the same
kernel or jointly fill the product. -/
theorem ker_eq_or_surjective_product (f : D →* S) (g : D →* T)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    f.ker = g.ker ∨ Function.Surjective (f.prod g) := by
  let N := f.ker.map g
  letI : N.Normal := Subgroup.Normal.map inferInstance g hg
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · left
    have hk : f.ker ≤ g.ker := (Subgroup.map_eq_bot_iff _).mp hbot
    let q := QuotientGroup.lift f.ker g hk
    let ef := QuotientGroup.quotientKerEquivOfSurjective f hf
    let w := q.comp ef.symm.toMonoidHom
    have hw (x : D) : w (f x) = g x := by
      change q (ef.symm (f x)) = g x
      rw [← show ef (QuotientGroup.mk' f.ker x) = f x from rfl,ef.symm_apply_apply]
      rfl
    have hwS : Function.Surjective w := by
      intro y
      obtain ⟨x,rfl⟩ := hg y
      exact ⟨f x,hw x⟩
    have hwI : Function.Injective w := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal w.ker with he | he
      · exact (MonoidHom.ker_eq_bot_iff w).mp he
      · obtain ⟨t,ht⟩ := exists_ne (1 : T)
        obtain ⟨s,rfl⟩ := hwS t
        exact (ht (show s ∈ w.ker from he.symm ▸ Subgroup.mem_top s)).elim
    exact le_antisymm hk (fun x hx => MonoidHom.mem_ker.mpr
      (hwI ((hw x).trans ((MonoidHom.mem_ker.mp hx).trans w.map_one.symm))))
  · right
    rintro ⟨s,t⟩
    obtain ⟨x,hx⟩ := hf s
    have ht : (g x)⁻¹*t ∈ N := by rw [htop]; trivial
    obtain ⟨y,hy,hy'⟩ := ht
    refine ⟨x*y,Prod.ext ?_ ?_⟩
    · change f (x*y) = s
      rw [map_mul,hx,MonoidHom.mem_ker.mp hy,mul_one]
    · change g (x*y) = t
      rw [map_mul,hy',mul_inv_cancel_left]

variable {ι : Type} {A : ι → Type} [∀ i, Group (A i)] [∀ i, IsSimpleGroup (A i)]

/-- Equal kernels give a unique actual graph identification between
every two selected Weil sectors of the original group. -/
theorem exists_common_graph_equivalences (f : ∀ i, D →* A i)
    (hf : ∀ i, Function.Surjective (f i)) (i₀ : ι)
    (hindependent : ∀ i j, i ≠ j → ¬ Function.Surjective ((f i).prod (f j))) :
    ∃ e : ∀ i, A i₀ ≃* A i, ∀ i (x : D), e i (f i₀ x) = f i x := by
  have hk (i : ι) : (f i₀).ker = (f i).ker := by
    by_cases h : i₀ = i
    · subst i
      rfl
    · exact (ker_eq_or_surjective_product (f i₀) (f i) (hf i₀) (hf i)).resolve_right
        (hindependent i₀ i h)
  let p (i : ι) := QuotientGroup.quotientKerEquivOfSurjective (f i) (hf i)
  let E (i : ι) := (p i₀).symm.trans ((QuotientGroup.quotientMulEquivOfEq (hk i)).trans (p i))
  refine ⟨E,fun i x => ?_⟩
  change p i (QuotientGroup.quotientMulEquivOfEq (hk i) ((p i₀).symm (f i₀ x))) = f i x
  rw [← show p i₀ (QuotientGroup.mk x) = f i₀ x from rfl,(p i₀).symm_apply_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

omit [IsSimpleGroup S] [IsSimpleGroup T] in
/-- After finding an independent pair of projections, the third either
adds an independent factor or is already determined by that pair. -/
theorem triple_surjective_or_pair_kernel_le {C : Type} [Group C] [IsSimpleGroup C]
    (f : D →* S) (g : D →* T) (h : D →* C)
    (hfg : Function.Surjective (f.prod g)) (hh : Function.Surjective h) :
    Function.Surjective ((f.prod g).prod h) ∨ (f.prod g).ker ≤ h.ker := by
  let N := (f.prod g).ker.map h
  letI : N.Normal := Subgroup.Normal.map inferInstance h hh
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · exact Or.inr ((Subgroup.map_eq_bot_iff _).mp hbot)
  · left
    intro y
    obtain ⟨x,hx⟩ := hfg y.1
    have hy : (h x)⁻¹*y.2 ∈ N := by rw [htop]; trivial
    obtain ⟨z,hz,hq⟩ := hy
    refine ⟨x*z,Prod.ext ?_ ?_⟩
    · change (f.prod g) (x*z) = y.1
      rw [map_mul,hx,MonoidHom.mem_ker.mp hz,mul_one]
    · change h (x*z) = y.2
      rw [map_mul,hq,mul_inv_cancel_left]

section Independent

variable {G U V : Type} [Group G] [Group U] [Group V] [Group.IsPerfect U] [Group.IsPerfect V]

/-- If two projective simple factors are independent, their actual
derived lifts are perfect, commute, and each projects onto the intended
factor. This applies before choosing any unitary cover models. -/
theorem exists_commuting_derived_lifts_of_independent_pair
    (f : G →* U × V) (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center G) :
    ∃ (L M : Subgroup G) (u : L →* U) (v : M →* V),
      Group.IsPerfect L ∧ Group.IsPerfect M ∧
      Function.Surjective u ∧ Function.Surjective v ∧
      (∀ x : L, f x.val = (u x,1)) ∧ (∀ y : M, f y.val = (1,v y)) ∧
      (∀ x : L, ∀ y : M, Commute x.val y.val) := by
  let P := (MonoidHom.inl U V).range
  let Q := (MonoidHom.inr U V).range
  have hP : P = (MonoidHom.snd U V).ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact rfl
    · intro hx
      exact ⟨x.1,Prod.ext rfl (MonoidHom.mem_ker.mp hx).symm⟩
  have hQ : Q = (MonoidHom.fst U V).ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact rfl
    · intro hx
      exact ⟨x.2,Prod.ext (MonoidHom.mem_ker.mp hx).symm rfl⟩
  letI : P.Normal := hP.symm ▸ (MonoidHom.snd U V).normal_ker
  letI : Q.Normal := hQ.symm ▸ (MonoidHom.fst U V).normal_ker
  letI : Group.IsPerfect P := Group.IsPerfect.ofSurjective (f := (MonoidHom.inl U V).rangeRestrict)
    (MonoidHom.inl U V).rangeRestrict_surjective
  letI : Group.IsPerfect Q := Group.IsPerfect.ofSurjective (f := (MonoidHom.inr U V).rangeRestrict)
    (MonoidHom.inr U V).rangeRestrict_surjective
  have hComm : ⁅P,Q⁆ = ⊥ := by
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change (1,y) * (x,1) = (x,1) * (1,y)
    simp
  let L := derivedLift f P
  let M := derivedLift f Q
  let u := (MonoidHom.fst U V).comp (f.comp L.subtype)
  let v := (MonoidHom.snd U V).comp (f.comp M.subtype)
  have hu := map_derivedLift f hf P
  have hv := map_derivedLift f hf Q
  refine ⟨L,M,u,v,derivedLift_perfect f hf hker P,derivedLift_perfect f hf hker Q,?_,?_,?_,?_,?_⟩
  · intro s
    have hs : (s,1) ∈ L.map f := hu.symm ▸ ⟨s,rfl⟩
    obtain ⟨x,hx,hxval⟩ := hs
    exact ⟨⟨x,hx⟩,congrArg Prod.fst hxval⟩
  · intro t
    have ht : (1,t) ∈ M.map f := hv.symm ▸ ⟨t,rfl⟩
    obtain ⟨y,hy,hyval⟩ := ht
    exact ⟨⟨y,hy⟩,congrArg Prod.snd hyval⟩
  · intro x
    have hx : f x.val ∈ P := hu ▸ Subgroup.mem_map_of_mem f x.property
    rw [hP,MonoidHom.mem_ker] at hx
    exact Prod.ext rfl hx
  · intro y
    have hy : f y.val ∈ Q := hv ▸ Subgroup.mem_map_of_mem f y.property
    rw [hQ,MonoidHom.mem_ker] at hy
    exact Prod.ext hy rfl
  · intro x y
    exact ((derivedLifts_centralize f hf hker P Q hComm) x.property y.val y.property).symm

end Independent

section ThreeSectors

variable {G U V W : Type} [Group G] [Group U] [Group V] [Group W]
  [Group.IsPerfect U] [Group.IsPerfect V] [Group.IsPerfect W] [IsSimpleGroup W]

/-- Actual commuting perfect lifts from any independent pair of the
three projective sectors. Their simultaneous scalar kernel is the only
centrality hypothesis. -/
theorem three_sector_independent_lifts
    (f : G →* U) (g : G →* V) (h : G →* W)
    (hfg : Function.Surjective (f.prod g)) (hh : Function.Surjective h)
    (hCentral : ((f.prod g).prod h).ker ≤ Subgroup.center G) :
    ∃ (L M : Type) (_ : Group L) (_ : Group M) (_ : Group.IsPerfect L) (_ : Group.IsPerfect M)
      (a : L →* G) (b : M →* G), Function.Injective a ∧ Function.Injective b ∧
      Function.Surjective (f.comp a) ∧ Function.Surjective (g.comp b) ∧
      g.comp a = 1 ∧ f.comp b = 1 ∧ ∀ x : L, ∀ y : M, Commute (a x) (b y) := by
  classical
  rcases triple_surjective_or_pair_kernel_le f g h hfg hh with hAll | hDepend
  · have hPerf : Group.IsPerfect (U × V) := NativeWeilFusionCapacity.perfect_prod
    letI := hPerf
    obtain ⟨P,Q,p,q,hP,hQ,hp,hq,hpG,hqG,hpq⟩ :=
      exists_commuting_derived_lifts_of_independent_pair ((f.prod g).prod h) hAll hCentral
    have hpCentral : p.ker ≤ Subgroup.center P := by
      intro x hx
      have hxC : x.val ∈ ((f.prod g).prod h).ker := by
        rw [MonoidHom.mem_ker,hpG x,MonoidHom.mem_ker.mp hx]
        rfl
      exact Subgroup.mem_center_iff.mpr fun y =>
        Subtype.ext (Subgroup.mem_center_iff.mp (hCentral hxC) y.val)
    obtain ⟨L,M,u,v,hL,hM,hu,hv,huP,hvP,hLM⟩ :=
      exists_commuting_derived_lifts_of_independent_pair p hp hpCentral
    let a := P.subtype.comp L.subtype
    let b := P.subtype.comp M.subtype
    have ha (x : L) : (f.prod g) (a x) = (u x,1) :=
      (congrArg Prod.fst (hpG x.val)).trans (huP x)
    have hb (y : M) : (f.prod g) (b y) = (1,v y) :=
      (congrArg Prod.fst (hpG y.val)).trans (hvP y)
    refine ⟨L,M,inferInstance,inferInstance,hL,hM,a,b,
      Subtype.val_injective.comp Subtype.val_injective,Subtype.val_injective.comp Subtype.val_injective,
      ?_,?_,?_,?_,fun x y => (hLM x y).map P.subtype⟩
    · exact fun z => let ⟨x,hx⟩ := hu z; ⟨x,(congrArg Prod.fst (ha x)).trans hx⟩
    · exact fun z => let ⟨y,hy⟩ := hv z; ⟨y,(congrArg Prod.snd (hb y)).trans hy⟩
    · exact MonoidHom.ext fun x => congrArg Prod.snd (ha x)
    · exact MonoidHom.ext fun y => congrArg Prod.fst (hb y)
  · have hK : (f.prod g).ker ≤ Subgroup.center G := by
      intro x hx
      apply hCentral
      exact MonoidHom.mem_ker.mpr (Prod.ext (MonoidHom.mem_ker.mp hx) (MonoidHom.mem_ker.mp (hDepend hx)))
    obtain ⟨L,M,u,v,hL,hM,hu,hv,ha,hb,hLM⟩ :=
      exists_commuting_derived_lifts_of_independent_pair (f.prod g) hfg hK
    refine ⟨L,M,inferInstance,inferInstance,hL,hM,L.subtype,M.subtype,
      Subtype.val_injective,Subtype.val_injective,?_,?_,?_,?_,hLM⟩
    · exact fun z => let ⟨x,hx⟩ := hu z; ⟨x,(congrArg Prod.fst (ha x)).trans hx⟩
    · exact fun z => let ⟨y,hy⟩ := hv z; ⟨y,(congrArg Prod.snd (hb y)).trans hy⟩
    · exact MonoidHom.ext fun x => congrArg Prod.snd (ha x)
    · exact MonoidHom.ext fun y => congrArg Prod.fst (hb y)

end ThreeSectors

section SpanningSectors

variable {G I H : Type} [Group G] [AddCommGroup H] [Module ℂ H]
variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Projective scalar action on the genuine spanning physical slices
lies in the center of the source group. Equivariance is taken on the
original linear evaluations into the physical width. -/
theorem central_of_projectively_scalar_on_spanning_slices
    (ρ : Representation ℂ G H) (hρ : Function.Injective ρ)
    (σ : ∀ i, Representation ℂ G (V i)) (eval : ∀ i, IntertwiningMap (σ i) ρ)
    (hSpan : Submodule.span ℂ (⋃ i, Set.range (eval i)) = ⊤)
    (a : G) (hA : ∀ i, projectivize (σ i) a = 1) : a ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hρ
  let Δ := ρ (g*a)-ρ (a*g)
  have hK : Submodule.span ℂ (⋃ i, Set.range (eval i)) ≤ Δ.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,⟨v,rfl⟩⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,hc⟩ : ∃ c : ℂ, σ i a = c • 1 := by
      by_contra! h
      exact (projectivize_ne_one (σ i) a h) (hA i)
    apply LinearMap.mem_ker.mpr
    change ρ (g*a) (eval i v) - ρ (a*g) (eval i v) = 0
    rw [← Representation.IntertwiningMap.isIntertwining (σ i) ρ (eval i) (g*a) v,
      ← Representation.IntertwiningMap.isIntertwining (σ i) ρ (eval i) (a*g) v,sub_eq_zero]
    have he : σ i (g*a) v = σ i (a*g) v := by
      rw [map_mul,map_mul,hc]
      simp only [Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,map_smul]
    exact congrArg (eval i) he
  have hTop : (⊤ : Submodule ℂ H) ≤ Δ.ker := hSpan ▸ hK
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hTop (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))))

end SpanningSectors

end
end AdditiveDichotomyRebuild.NativeWeilSectorSubdirectGraph
