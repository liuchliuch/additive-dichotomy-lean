import AdditiveDichotomyRebuild.NativeFiniteFourthMomentPSUThreeRootConjugacy

/-! Fixed-field coordinates on the actual unitary rank-one root
groups. The stabilizer acts by scalar multiplication and the pair
stabilizer realizes opposite scalar multiplications. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag NativeResidualAlmostSimple NativeCoprimeCentralRootLift
open Matrix

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

variable {p f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

private def rootScale (s : Kˣ) : h.fixedFieldˣ := Units.map h.normHom s

private theorem coe_rootScale (s : Kˣ) :
    ((rootScale h s : h.fixedField) : K) = (s : K)*h.bar (s : K) := rfl

private theorem fixed_mul_traceZero {v : K} (hv : v ∈ h.traceZero) (a : h.fixedField) :
    v*(a:K) ∈ h.traceZero := by
  have ht := (h.mem_traceZero).mp hv
  apply (h.mem_traceZero).mpr
  change v*(a:K)+h.bar (v*(a:K))=0
  rw [map_mul,a.property]
  change v*(a:K)+h.bar v*(a:K)=0
  rw [←add_mul,show v+h.bar v=0 from ht,zero_mul]

/-- The defining root homomorphism, written using a fixed nonzero
trace-zero vector to express its additive parameter. -/
def psuThreeBaseFixedRoot (v : h.traceZero) :
    Multiplicative h.fixedField →* rkOneG h where
  toFun a := ⟨rkOneU h 0 (v.val*(a.toAdd:K))
    (norm_zero_add_trace (fixed_mul_traceZero h v.property a.toAdd)),
    rkOneUStar_le_rkOneG h (rkOneU_mem h _)⟩
  map_one' := Subtype.ext (by
    change rkOneU h 0 (v.val*0) _=1
    simpa only [mul_zero] using rkOneU_zero_zero h)
  map_mul' a b := Subtype.ext (by
    change rkOneU h 0 (v.val*((a.toAdd+b.toAdd:h.fixedField):K)) _ =
      rkOneU h 0 (v.val*(a.toAdd:K)) _ * rkOneU h 0 (v.val*(b.toAdd:K)) _
    rw [rkOneU_mul]
    apply rkOneU_congr
    · exact (zero_add (0:K)).symm
    · simp [mul_add])

private theorem psuThreeBaseFixedRoot_mem_C (v : h.traceZero) (a : Multiplicative h.fixedField) :
    (psuThreeBaseFixedRoot h v a).val ∈ rkOneC h :=
  (mem_rkOneC h).mpr ⟨_,fixed_mul_traceZero h v.property a.toAdd,rfl⟩

theorem psuThreeBaseFixedRoot_injective (v : h.traceZero) (hv : v ≠ 0) :
    Function.Injective (psuThreeBaseFixedRoot h v) := by
  intro a b hab
  have hz : v.val ≠ 0 := fun he => hv (Subtype.ext he)
  have he := congrArg Subtype.val hab
  exact Multiplicative.toAdd.injective (Subtype.ext
    (mul_left_cancel₀ hz (rkOneU_injective he).2))

private def torus (s : Kˣ) : rkOneG h :=
  ⟨rkOneTElt h s,rkOneT_le_rkOneG h ⟨s,rfl⟩⟩

private def weyl : rkOneG h :=
  ⟨hypProjLineAction h 1 1 (hypProj h 1 1 (rkOneW h)),⟨_,rfl⟩⟩

private theorem torus_conj_base (v : h.traceZero) (s : Kˣ) (a : h.fixedField) :
    torus h s*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*(torus h s)⁻¹ =
      psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((rootScale h s:h.fixedField)*a)) := by
  apply Subtype.ext
  change rkOneTElt h s*rkOneU h 0 (v.val*(a:K)) _*(rkOneTElt h s)⁻¹ =
    rkOneU h 0 (v.val*(((rootScale h s:h.fixedField)*a:h.fixedField):K)) _
  rw [rkOneTElt_conj]
  apply rkOneU_congr
  · exact mul_zero _
  · rw [Subfield.coe_mul,coe_rootScale]
    ring

private theorem weyl_conj_torus (s : Kˣ) :
    (weyl h)⁻¹*torus h s*weyl h =
      torus h (Units.map h.bar.toMonoidHom s⁻¹) := by
  let t := Units.map h.bar.toMonoidHom s⁻¹
  have hMat : rkOneD h (s:K)*rkOneWMat = rkOneWMat*rkOneD h (t:K) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [rkVec_eta x,←mulVec_mulVec,←mulVec_mulVec,rkOneWMat_mulVec,
      rkOneD_mulVec,rkOneD_mulVec,rkOneWMat_mulVec]
    have ht : (t:K)=(h.bar (s:K))⁻¹ := by simp [t,map_inv₀]
    have ht₂ : (h.bar (t:K))⁻¹=(s:K) := by rw [ht,map_inv₀,h.bar_bar,inv_inv]
    have ht₃ : h.bar (t:K)/(t:K)=h.bar (s:K)/(s:K) := by
      rw [ht,map_inv₀,h.bar_bar,div_inv_eq_mul,mul_comm,div_eq_mul_inv]
    rw [ht₂,ht₃,ht]
    simp only [neg_mul,mul_neg]
  have hSU : rkOneDHomSU h s*rkOneW h = rkOneW h*rkOneDHomSU h t :=
    Subtype.ext (Units.ext hMat)
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  have he := congrArg (fun z : hypSU h 1 1 => hypProjLineAction h 1 1 (hypProj h 1 1 z)) hSU
  simpa only [map_mul,Subgroup.coe_mul,torus,weyl,rkOneTElt,t] using he

private theorem rootScale_weyl (s : Kˣ) :
    rootScale h (Units.map h.bar.toMonoidHom s⁻¹) = (rootScale h s)⁻¹ := by
  apply Units.ext
  apply Subtype.ext
  simp only [coe_rootScale,Units.val_inv_eq_inv_val,Subfield.coe_inv,Units.coe_map]
  change h.bar ((s:K)⁻¹)*h.bar (h.bar ((s:K)⁻¹))=((s:K)*h.bar (s:K))⁻¹
  rw [h.bar_bar,map_inv₀,mul_inv,mul_comm]

private theorem point_stabilizer_scalar (v : h.traceZero) (g : rkOneG h)
    (hg : g.val (infL h)=infL h) :
    ∃ s : h.fixedFieldˣ, ∀ a : h.fixedField,
      g*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*g⁻¹ =
        psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((s:h.fixedField)*a)) := by
  obtain ⟨u,hu,t,ht,hgE⟩ := (mem_rkOneGInf_iff h).mp ⟨g.property,hg⟩
  obtain ⟨s,hs⟩ := (mem_rkOneT h).mp ht
  let U : rkOneG h := ⟨u,rkOneUStar_le_rkOneG h hu⟩
  have hg' : g=U*torus h s := Subtype.ext (hgE.trans (congrArg (u*·) hs.symm))
  refine ⟨rootScale h s,fun a => ?_⟩
  let b := psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((rootScale h s:h.fixedField)*a))
  have hb := psuThreeBaseFixedRoot_mem_C h v (Multiplicative.ofAdd ((rootScale h s:h.fixedField)*a))
  change b.val ∈ rkOneC h at hb
  rw [rkOneC_eq_center] at hb
  obtain ⟨c,hc,hcb⟩ := hb
  change c.val=b.val at hcb
  have hcomm : U*b=b*U := by
    apply Subtype.ext
    have he := Subgroup.mem_center_iff.mp hc ⟨u,hu⟩
    change u*b.val=b.val*u
    simpa only [Subgroup.coe_mul,hcb] using congrArg Subtype.val he
  rw [hg',show (U*torus h s)*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*
    (U*torus h s)⁻¹ = U*(torus h s*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*
      (torus h s)⁻¹)*U⁻¹ by group,torus_conj_base]
  change U*b*U⁻¹=b
  rw [hcomm,mul_assoc,mul_inv_cancel,mul_one]

private theorem exists_point_chart (x : UnitaryThreePoint h) :
    ∃ g : rkOneG h, g.val (infL h)=x := by
  by_cases hx : x=infL h
  · exact ⟨1,hx.symm⟩
  · obtain ⟨g,hg,ha,_⟩ := rkOneG_two_transitive h (infL h) (zeroL h) x (infL h)
      (zeroL_ne_infL (h:=h)).symm hx
    exact ⟨⟨g,hg⟩,ha⟩

private def pointChart (x : UnitaryThreePoint h) : rkOneG h := (exists_point_chart h x).choose

private theorem pointChart_spec (x : UnitaryThreePoint h) :
    (pointChart h x).val (infL h)=x := (exists_point_chart h x).choose_spec

/-- Fixed-field parameter on the conjugate of the base central root at
the literal isotropic point. -/
def psuThreeFixedRoot (v : h.traceZero) (x : UnitaryThreePoint h) :
    Multiplicative h.fixedField →* rkOneG h :=
  (MulAut.conj (pointChart h x)).toMonoidHom.comp (psuThreeBaseFixedRoot h v)

private theorem scalar_change_chart (v : h.traceZero) (T R : rkOneG h)
    (hTR : T.val (infL h)=R.val (infL h)) :
    ∃ s : h.fixedFieldˣ, ∀ a : h.fixedField,
      T*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*T⁻¹ =
        R*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((s:h.fixedField)*a))*R⁻¹ := by
  have hfix : (R⁻¹*T : rkOneG h).val (infL h)=infL h := by
    change R.val.symm (T.val (infL h))=infL h
    rw [hTR,Equiv.symm_apply_apply]
  obtain ⟨s,hs⟩ := point_stabilizer_scalar h v (R⁻¹*T) hfix
  refine ⟨s,fun a => ?_⟩
  rw [←hs]
  group

theorem psuThreeFixedRoot_covariant (v : h.traceZero) (g : rkOneG h) (x : UnitaryThreePoint h) :
    ∃ s : h.fixedFieldˣ, ∀ a : h.fixedField,
      g*psuThreeFixedRoot h v x (Multiplicative.ofAdd a)*g⁻¹ =
        psuThreeFixedRoot h v (g.val x) (Multiplicative.ofAdd ((s:h.fixedField)*a)) := by
  have hg : (g*pointChart h x : rkOneG h).val (infL h)=
      (pointChart h (g.val x)).val (infL h) := by
    change g.val ((pointChart h x).val (infL h))=_
    rw [pointChart_spec,pointChart_spec]
  obtain ⟨s,hs⟩ := scalar_change_chart h v (g*pointChart h x) (pointChart h (g.val x)) hg
  refine ⟨s,fun a => ?_⟩
  change g*(pointChart h x*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*
    (pointChart h x)⁻¹)*g⁻¹ =
    pointChart h (g.val x)*psuThreeBaseFixedRoot h v
      (Multiplicative.ofAdd ((s:h.fixedField)*a))*(pointChart h (g.val x))⁻¹
  rw [←hs]
  group

private theorem psuThreeFixedRoot_scalar_of_chart (v : h.traceZero) (x : UnitaryThreePoint h)
    (T b : rkOneG h) (hTx : T.val (infL h)=x) (c : h.fixedFieldˣ)
    (hb : ∀ a : h.fixedField, b*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*b⁻¹ =
      psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((c:h.fixedField)*a))) :
    ∀ a : h.fixedField, (T*b*T⁻¹)*psuThreeFixedRoot h v x (Multiplicative.ofAdd a)*
      (T*b*T⁻¹)⁻¹ = psuThreeFixedRoot h v x (Multiplicative.ofAdd ((c:h.fixedField)*a)) := by
  obtain ⟨s,hs⟩ := scalar_change_chart h v (pointChart h x) T
    ((pointChart_spec h x).trans hTx.symm)
  intro a
  change (T*b*T⁻¹)*(pointChart h x*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*
    (pointChart h x)⁻¹)*(T*b*T⁻¹)⁻¹ =
    pointChart h x*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((c:h.fixedField)*a))*
      (pointChart h x)⁻¹
  rw [hs a,hs ((c:h.fixedField)*a)]
  calc
    _ = T*(b*psuThreeBaseFixedRoot h v (Multiplicative.ofAdd ((s:h.fixedField)*a))*b⁻¹)*T⁻¹ := by group
    _ = _ := by
      rw [hb,show (c:h.fixedField)*((s:h.fixedField)*a)=(s:h.fixedField)*((c:h.fixedField)*a) by ring]

/-- For every scalar and every ordered pair of distinct actual points
there is a single genuine socle element inducing opposite scales. -/
theorem psuThreeFixedRoot_opposite_scalars (v : h.traceZero) (x y : UnitaryThreePoint h)
    (hxy : x ≠ y) (c : h.fixedFieldˣ) :
    ∃ g : rkOneG h,
      (∀ a : h.fixedField, g*psuThreeFixedRoot h v x (Multiplicative.ofAdd a)*g⁻¹ =
        psuThreeFixedRoot h v x (Multiplicative.ofAdd ((c:h.fixedField)*a))) ∧
      (∀ a : h.fixedField, g*psuThreeFixedRoot h v y (Multiplicative.ofAdd a)*g⁻¹ =
        psuThreeFixedRoot h v y (Multiplicative.ofAdd ((↑c⁻¹:h.fixedField)*a))) := by
  obtain ⟨T,hT,hx,hy⟩ := rkOneG_two_transitive h (infL h) (zeroL h) x y
    (zeroL_ne_infL (h:=h)).symm hxy
  let g : rkOneG h := ⟨T,hT⟩
  obtain ⟨s,hs⟩ := h.card_ker_normUnits_and_surjective.2 c
  let t := torus h s
  let w := weyl h
  refine ⟨g*t*g⁻¹,?_,?_⟩
  · apply psuThreeFixedRoot_scalar_of_chart h v x g t hx c
    simpa only [rootScale,hs] using torus_conj_base h v s
  · have hy' : (g*w).val (infL h)=y := by
      change T (w.val (infL h))=y
      rw [show w.val (infL h)=zeroL h from rkOneW_infL h]
      exact hy
    let b := w⁻¹*t*w
    have hEq : g*t*g⁻¹=(g*w)*b*(g*w)⁻¹ := by dsimp [b]; group
    rw [hEq]
    apply psuThreeFixedRoot_scalar_of_chart h v y (g*w) b hy' c⁻¹
    change ∀ a : h.fixedField, ((weyl h)⁻¹*torus h s*weyl h)*
      psuThreeBaseFixedRoot h v (Multiplicative.ofAdd a)*
        ((weyl h)⁻¹*torus h s*weyl h)⁻¹=_
    rw [weyl_conj_torus]
    simpa only [rootScale_weyl,show rootScale h s=c from hs] using
      torus_conj_base h v (Units.map h.bar.toMonoidHom s⁻¹)

theorem psuThreeFixedRoot_same_point_scalar (v : h.traceZero) (x : UnitaryThreePoint h)
    (c : h.fixedFieldˣ) :
    ∃ g : rkOneG h, ∀ a : h.fixedField,
      g*psuThreeFixedRoot h v x (Multiplicative.ofAdd a)*g⁻¹ =
        psuThreeFixedRoot h v x (Multiplicative.ofAdd ((c:h.fixedField)*a)) := by
  obtain ⟨s,hs⟩ := h.card_ker_normUnits_and_surjective.2 c
  let T := pointChart h x
  let t := torus h s
  exact ⟨T*t*T⁻¹,psuThreeFixedRoot_scalar_of_chart h v x T t (pointChart_spec h x) c
    (by simpa only [rootScale,hs] using torus_conj_base h v s)⟩

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
