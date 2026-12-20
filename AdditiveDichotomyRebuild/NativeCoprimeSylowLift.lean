import AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimplePSUExclusion

/-! Lift an actual finite p-subgroup through a central extension
with kernel coprime to p using the Sylow subgroup of its full preimage. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem injective_comp_of_pGroup_coprime_kernel {P E K : Type*}
    [Group P] [Finite P] [Group E] [Finite E] [Group K] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) (a : P →* E) (ha : Function.Injective a)
    (f : E →* K) (hc : Nat.Coprime p (Nat.card f.ker)) : Function.Injective (f.comp a) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : a x ∈ f.ker := hx
  have hcard : orderOf (a x) ∣ Nat.card f.ker := by
    rw [← Subgroup.orderOf_mk (a x) hmem]
    exact orderOf_dvd_natCard _
  by_contra hne
  have he : orderOf (a x) = orderOf x := orderOf_injective a ha x
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc)
    ((hP.dvd_orderOf hne).trans (he ▸ hcard))

/-- A finite p-subgroup can be lifted injectively when the kernel
of the original quotient is prime to p. -/
theorem exists_injective_lift_of_coprime_kernel {P E K : Type*}
    [Group P] [Finite P] [Group E] [Finite E] [Group K] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) (f : E →* K) (hf : Function.Surjective f)
    (hc : Nat.Coprime p (Nat.card f.ker)) (a : P →* K) (ha : Function.Injective a) :
    ∃ b : P →* E, Function.Injective b ∧ f.comp b = a := by
  classical
  let L := a.range
  let u := f.subgroupComap L
  have hu : Function.Surjective u := f.subgroupComap_surjective L hf
  let S : Sylow p (L.comap f) := Classical.choice Sylow.nonempty
  let PP : Subgroup (L.comap f) := S
  let b₀ := (L.comap f).subtype.comp PP.subtype
  have hb₀ : Function.Injective b₀ := Subtype.val_injective.comp Subtype.val_injective
  have hfin := injective_comp_of_pGroup_coprime_kernel S.isPGroup' b₀ hb₀ f hc
  let v := u.comp PP.subtype
  have hv : Function.Injective v := fun x y h => hfin (congrArg Subtype.val h)
  let T := S.mapSurjective hu
  have htop : IsPGroup p (⊤ : Subgroup L) :=
    ((hP.of_equiv (MonoidHom.ofInjective ha)).to_subgroup ⊤)
  have hmap : PP.map u = ⊤ := top_unique (htop.le_sylow_of_normal T)
  have hv' : Function.Surjective v := by
    intro y
    have hy : y ∈ PP.map u := hmap ▸ Subgroup.mem_top y
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := MulEquiv.ofBijective v ⟨hv,hv'⟩
  let c := MonoidHom.ofInjective ha
  let b := b₀.comp (e.symm.toMonoidHom.comp c.toMonoidHom)
  refine ⟨b,hb₀.comp (e.symm.injective.comp c.injective),MonoidHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (c x))

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
