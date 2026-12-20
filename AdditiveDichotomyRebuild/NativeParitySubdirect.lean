import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Simple

/-! The subdirect product reduction for the two literal sector images. -/
namespace AdditiveDichotomyRebuild.NativeParitySubdirect

open Function
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G H A Γ : Type*} [Group G] [Group H] [Group A] [Group Γ]

/-- The stated Pauli subgroup is contained in every nontrivial normal
subgroup of the sector image. -/
def NormalContains (P : Subgroup G) : Prop :=
  ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → P ≤ N

theorem normalContains_of_selfCentralizing (P : Subgroup G) [P.Normal]
    (hcentral : Subgroup.centralizer (P : Set G) = P)
    (hintersection : ∀ N : Subgroup G, N.Normal → N ⊓ P = ⊥ ∨ P ≤ N) :
    NormalContains P := by
  intro N hN hn
  let : N.Normal := hN
  rcases hintersection N hN with hinter | h
  · have hcomm : ⁅N,P⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_le_inf N P).trans hinter.le)
    have hNP : N ≤ P := hcentral ▸ (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm)
    exact (hn (inf_eq_left.mpr hNP ▸ hinter)).elim
  · exact h

theorem normalContains_map_eq (P : Subgroup G) (R : Subgroup H)
    [P.Normal] [R.Normal] (hP : P ≠ ⊥) (hR : R ≠ ⊥)
    (hp : NormalContains P) (hr : NormalContains R) (e : G ≃* H) :
    P.map e.toMonoidHom = R := by
  have h₁ : R ≤ P.map e.toMonoidHom := hr _ (Subgroup.Normal.map inferInstance _ e.surjective)
    (fun h => hP ((Subgroup.map_eq_bot_iff_of_injective P e.injective).mp h))
  have h₂ : P ≤ R.comap e.toMonoidHom := hp _
    (Subgroup.Normal.comap inferInstance _)
    (fun h => hR (by
      have he := congrArg (fun S : Subgroup G => S.map e.toMonoidHom) h
      rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective, Subgroup.map_bot] at he))
  exact le_antisymm (Subgroup.map_le_iff_le_comap.mpr h₂) h₁

theorem not_solvable_of_noncommutative_simple_quotient_subgroup
    (P : Subgroup G) [P.Normal] (S : Subgroup (G ⧸ P)) [IsSimpleGroup S]
    (hSc : ¬ IsMulCommutative S) : ¬ Group.IsSolvable G := by
  intro h
  let : Group.IsSolvable G := h
  exact hSc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance))

/-- A sector with its nontrivial abelian Pauli core cannot be a quotient
of a group with one nonabelian simple normal core and solvable outer quotient. -/
theorem no_surjection_of_simple_core
    (P : Subgroup G) [P.Normal] [IsMulCommutative P] (hP : P ≠ ⊥)
    (hp : NormalContains P) (hG : ¬ Group.IsSolvable G)
    (S : Subgroup A) [S.Normal] [IsSimpleGroup S] [Group.IsSolvable (A ⧸ S)]
    (hSc : ¬ IsMulCommutative S) (f : A →* G) : ¬ Surjective f := by
  intro hf
  let M := S.map f
  have hMnorm : M.Normal := Subgroup.Normal.map inferInstance _ hf
  by_cases hm : M = ⊥
  · have hker : S ≤ f.ker := (Subgroup.map_eq_bot_iff S).mp hm
    let f' := QuotientGroup.lift S f hker
    have hsurj : Surjective f' := by
      intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨QuotientGroup.mk' S x,rfl⟩
    exact hG (Group.isSolvable_of_surjective hsurj)
  · let p := f.comp S.subtype
    have hR : p.range = M := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hpinj : Injective p := by
      rcases Subgroup.Normal.eq_bot_or_eq_top p.ker with h | h
      · exact (MonoidHom.ker_eq_bot_iff p).mp h
      · exact (hm (hR ▸ (MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ker_eq_top_iff.mp h)))).elim
    have hM : IsSimpleGroup M := hR ▸
      (MonoidHom.ofInjective hpinj).symm.isSimpleGroup
    have hPM : P ≤ M := hp M hMnorm hm
    have hEq : P = M := ((Subgroup.isSimpleGroup_iff.mp hM).2 P hPM
      (Subgroup.Normal.subgroupOf inferInstance M)).resolve_left hP
    have hcom : IsMulCommutative M := hEq ▸ (inferInstance : IsMulCommutative P)
    refine hSc (isMulCommutative_iff.mpr fun x y => hpinj ?_)
    have hx : p x ∈ M := hR ▸ (show p x ∈ p.range from ⟨x,rfl⟩)
    have hy : p y ∈ M := hR ▸ (show p y ∈ p.range from ⟨y,rfl⟩)
    rw [map_mul,map_mul]
    exact congrArg Subtype.val ((isMulCommutative_iff.mp hcom) ⟨p x,hx⟩ ⟨p y,hy⟩)

section Subdirect

variable (I : Subgroup (G × H))
variable (hf : Surjective (Prod.fst ∘ I.subtype)) (hs : Surjective (Prod.snd ∘ I.subtype))

private def quotientOfLE {K L : Subgroup G} [K.Normal] [L.Normal] (h : K ≤ L) :
    G ⧸ K →* G ⧸ L :=
  QuotientGroup.map K L (MonoidHom.id G) h

private theorem quotientOfLE_surjective {K L : Subgroup G} [K.Normal] [L.Normal] (h : K ≤ L) :
    Surjective (quotientOfLE h) := by
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective L q
  exact ⟨QuotientGroup.mk' K g,rfl⟩

/-- The sector projection kernels are the same after passing to the two
literal Goursat quotient groups. -/
theorem quotient_projection_ker_eq :
    letI := Subgroup.normal_goursatFst hf
    letI := Subgroup.normal_goursatSnd hs
    ((QuotientGroup.mk' I.goursatFst).comp ((MonoidHom.fst G H).comp I.subtype)).ker =
      ((QuotientGroup.mk' I.goursatSnd).comp ((MonoidHom.snd G H).comp I.subtype)).ker := by
  let : I.goursatFst.Normal := Subgroup.normal_goursatFst hf
  let : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hs
  ext x
  exact Subgroup.mk_goursatFst_eq_iff_mk_goursatSnd_eq hf hs x.property I.one_mem

/-- The exact quotient equivalence matches the projections on every
element of the original joint image. -/
theorem exists_quotient_graph_equiv :
    letI := Subgroup.normal_goursatFst hf
    letI := Subgroup.normal_goursatSnd hs
    ∃ e : G ⧸ I.goursatFst ≃* H ⧸ I.goursatSnd, ∀ x : I,
      e (QuotientGroup.mk' I.goursatFst x.val.1) = QuotientGroup.mk' I.goursatSnd x.val.2 := by
  let : I.goursatFst.Normal := Subgroup.normal_goursatFst hf
  let : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hs
  obtain ⟨e,he⟩ := Subgroup.goursat_surjective hf hs
  refine ⟨e,fun x => ?_⟩
  have hmem : (QuotientGroup.mk' I.goursatFst x.val.1, QuotientGroup.mk' I.goursatSnd x.val.2) ∈
      (((QuotientGroup.mk' I.goursatFst).prodMap
        (QuotientGroup.mk' I.goursatSnd)).comp I.subtype).range := ⟨x,rfl⟩
  rw [he] at hmem
  exact hmem

include hf hs in
theorem exists_graph_equiv_of_kernels_eq_bot
    (hF : I.goursatFst = ⊥) (hS : I.goursatSnd = ⊥) :
    ∃ e : G ≃* H, I = e.toMonoidHom.graph := by
  let : I.goursatFst.Normal := Subgroup.normal_goursatFst hf
  let : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hs
  have h (x y : I) : x.val.1 = y.val.1 ↔ x.val.2 = y.val.2 := by
    have h' := Subgroup.mk_goursatFst_eq_iff_mk_goursatSnd_eq hf hs x.property y.property
    simpa only [QuotientGroup.eq_iff_div_mem, hF, hS, Subgroup.mem_bot, div_eq_one] using h'
  obtain ⟨e,he⟩ := MonoidHom.exists_mulEquiv_range_eq_graph hf hs h
  exact ⟨e, I.range_subtype.symm.trans he⟩

include hf hs in
/-- A single zero Goursat kernel would present one whole sector as a
quotient of the opposite Pauli quotient. -/
theorem independent_or_graph (P : Subgroup G) (R : Subgroup H) [P.Normal] [R.Normal]
    (hp : NormalContains P) (hr : NormalContains R)
    (hG : ∀ f : H ⧸ R →* G, ¬Surjective f)
    (hH : ∀ f : G ⧸ P →* H, ¬Surjective f) :
    P.prod R ≤ I ∨ ∃ e : G ≃* H, I = e.toMonoidHom.graph := by
  let : I.goursatFst.Normal := Subgroup.normal_goursatFst hf
  let : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hs
  by_cases hF : I.goursatFst = ⊥ <;> by_cases hS : I.goursatSnd = ⊥
  · exact Or.inr (exists_graph_equiv_of_kernels_eq_bot I hf hs hF hS)
  · obtain ⟨e,_⟩ := exists_quotient_graph_equiv I hf hs
    let a : G ⧸ I.goursatFst ≃* G := (QuotientGroup.congr I.goursatFst ⊥ (MulEquiv.refl G) (by simpa using hF)).trans
      QuotientGroup.quotientBot
    let b := quotientOfLE (hr _ (Subgroup.normal_goursatSnd hs) hS)
    exact (hG (a.toMonoidHom.comp (e.symm.toMonoidHom.comp b))
      (a.surjective.comp (e.symm.surjective.comp (quotientOfLE_surjective _)))).elim
  · obtain ⟨e,_⟩ := exists_quotient_graph_equiv I hf hs
    let a : H ⧸ I.goursatSnd ≃* H := (QuotientGroup.congr I.goursatSnd ⊥ (MulEquiv.refl H) (by simpa using hS)).trans
      QuotientGroup.quotientBot
    let b := quotientOfLE (hp _ (Subgroup.normal_goursatFst hf) hF)
    exact (hH (a.toMonoidHom.comp (e.toMonoidHom.comp b))
      (a.surjective.comp (e.surjective.comp (quotientOfLE_surjective _)))).elim
  · exact Or.inl ((Subgroup.prod_mono
      (hp _ (Subgroup.normal_goursatFst hf) hF) (hr _ (Subgroup.normal_goursatSnd hs) hS)).trans
      I.goursatFst_prod_goursatSnd_le)

include hf hs in
theorem independent_or_graph_of_simple_cores
    (P : Subgroup G) (R : Subgroup H) [P.Normal] [R.Normal]
    [IsMulCommutative P] [IsMulCommutative R]
    (hP : P ≠ ⊥) (hR : R ≠ ⊥) (hp : NormalContains P) (hr : NormalContains R)
    (S : Subgroup (G ⧸ P)) (T : Subgroup (H ⧸ R)) [S.Normal] [T.Normal]
    [IsSimpleGroup S] [IsSimpleGroup T]
    [Group.IsSolvable ((G ⧸ P) ⧸ S)] [Group.IsSolvable ((H ⧸ R) ⧸ T)]
    (hSc : ¬ IsMulCommutative S) (hTc : ¬ IsMulCommutative T) :
    P.prod R ≤ I ∨ ∃ e : G ≃* H, I = e.toMonoidHom.graph :=
  independent_or_graph I hf hs P R hp hr
    (no_surjection_of_simple_core P hP hp
      (not_solvable_of_noncommutative_simple_quotient_subgroup P S hSc) T hTc)
    (no_surjection_of_simple_core R hR hr
      (not_solvable_of_noncommutative_simple_quotient_subgroup R T hTc) S hSc)

end Subdirect

/-- The actual joint image, in the product of the two actual sector images. -/
abbrev jointImage (u : Γ →* G) (v : Γ →* H) : Subgroup (u.range × v.range) :=
  (u.rangeRestrict.prod v.rangeRestrict).range

theorem jointImage_fst_surjective (u : Γ →* G) (v : Γ →* H) :
    Surjective (Prod.fst ∘ (jointImage u v).subtype) := by
  intro g
  obtain ⟨x,rfl⟩ := u.rangeRestrict_surjective g
  exact ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩

theorem jointImage_snd_surjective (u : Γ →* G) (v : Γ →* H) :
    Surjective (Prod.snd ∘ (jointImage u v).subtype) := by
  intro g
  obtain ⟨x,rfl⟩ := v.rangeRestrict_surjective g
  exact ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩

theorem jointImage_graph_equiv_apply {u : Γ →* G} {v : Γ →* H}
    {e : u.range ≃* v.range} (he : jointImage u v = e.toMonoidHom.graph) (g : Γ) :
    e (u.rangeRestrict g) = v.rangeRestrict g := by
  have h : (u.rangeRestrict g,v.rangeRestrict g) ∈ jointImage u v := ⟨g,rfl⟩
  rw [he] at h
  exact h

end
end AdditiveDichotomyRebuild.NativeParitySubdirect
