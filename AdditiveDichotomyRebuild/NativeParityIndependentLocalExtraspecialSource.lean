import AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecialSquare
import AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecialPhysical
import AdditiveDichotomyRebuild.NativeParityIndependentBlockProductGroup

/-! The subgroup extracted from the two independent physical sectors is
a subgroup of the original projective width group, with the original
tensor parity as its distinguished central ray. -/
namespace AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial

open GateSemantics ProjectiveTower NumberConservingTower
open NativeParityTranspositionTrace NativePauliEvenToUnary OneSitePauliAlgebra
open NativeParitySectorWireAction NativeParityIndependentBlockProduct
open NativeExtraspecialOperatorBasis NativeExtraspecialPauliFrameProjective
open NativeExtraspecialPauliFrameBilinear NativeParitySubdirect NativeParityOrthogonalGraph
open NativeBinaryGLCocycle NativePauliNormalizerTrace CFSG.FeitThompson
open Representation
open scoped commutatorElement

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance (d : ℕ) : Fact (∀ p : Label d, p*p=1) :=
  ⟨fun p => congrArg Multiplicative.ofAdd (CFSG.GroupTheory.GLnTwoSplitting.two_add_self p.toAdd)⟩

variable {n : ℕ} (G : GateLibrary)
  (hParity : ∀ g : widthGroup G n, PreservesPhysicalParity (g.val : QubitMatrix n))

private theorem physical_sector_restriction_smul (e : Bit) (c : ℂ) (U : QubitMatrix n) :
    tensorZParityRestriction e (c • U) = c • tensorZParityRestriction e U := rfl

private theorem physical_sector_restriction_one (e : Bit) :
    tensorZParityRestriction e (1 : QubitMatrix n) = 1 := by
  ext y x
  simp [tensorZParityRestriction,Matrix.one_apply,Subtype.val_inj]

private theorem sectorProjection_of_scalar (e : Bit) (x : widthGroup G n)
    (a : ℂˣ) (ha : (x.val : QubitMatrix n) = (a : ℂ) • 1) :
    sectorProjection (parityWidthRepresentation G n e hParity) x = 1 := by
  apply Subtype.ext
  change project (parityWidthRepresentation G n e hParity x) = 1
  have he : parityWidthRepresentation G n e hParity x = scalarHom a := by
    apply Units.ext
    change tensorZParityRestriction e (x.val : QubitMatrix n) = (a:ℂ) • 1
    rw [ha,physical_sector_restriction_smul,physical_sector_restriction_one]
  rw [he]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

private theorem widthRayKernel_le_sectorProjection (e : Bit) :
    (widthRay G n).ker ≤ (sectorProjection (parityWidthRepresentation G n e hParity)).ker := by
  intro x hx
  have he := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  obtain ⟨a,ha⟩ := (projectivize_eq_one_iff x.val).mp he
  exact MonoidHom.mem_ker.mpr (sectorProjection_of_scalar G hParity e x a ha)

/-- Projecting an original full projective block ray to either sector is
well-defined through the global scalar quotient. -/
def sectorOfPhysicalRay (e : Bit) :
    projectiveWidthGroup G n →* sectorImage (parityWidthRepresentation G n e hParity) :=
  let p := widthRay G n
  let f := sectorProjection (parityWidthRepresentation G n e hParity)
  let q := QuotientGroup.quotientKerEquivOfSurjective p (widthRay_surjective G n)
  (QuotientGroup.lift p.ker f (widthRayKernel_le_sectorProjection G hParity e)).comp
    q.symm.toMonoidHom

@[simp] theorem sectorOfPhysicalRay_widthRay (e : Bit) (x : widthGroup G n) :
    sectorOfPhysicalRay G hParity e (widthRay G n x) =
      sectorProjection (parityWidthRepresentation G n e hParity) x := by
  let p := widthRay G n
  let f := sectorProjection (parityWidthRepresentation G n e hParity)
  let q := QuotientGroup.quotientKerEquivOfSurjective p (widthRay_surjective G n)
  have hx : q.symm (widthRay G n x) = QuotientGroup.mk' p.ker x := by
    rw [← show q (QuotientGroup.mk' p.ker x) = widthRay G n x from rfl,q.symm_apply_apply]
  change QuotientGroup.lift p.ker f (widthRayKernel_le_sectorProjection G hParity e)
    (q.symm (widthRay G n x)) = f x
  rw [hx]
  rfl

private theorem widthRay_eq_physicalParityRay_rep (x : widthGroup G n)
    (hx : (widthRay G n x).val = projectivize n (physicalParityUnit n)) :
    ∃ a : ℂˣ, (x.val : QubitMatrix n) = (a:ℂ) • tensorPower pauliZ n := by
  have he : projectivize n (x.val * (physicalParityUnit n)⁻¹) = 1 := by
    have hx' : projectivize n x.val = projectivize n (physicalParityUnit n) := hx
    rw [map_mul,map_inv,← hx',mul_inv_cancel]
  obtain ⟨a,ha⟩ := (projectivize_eq_one_iff _).mp he
  have hva : x.val * (physicalParityUnit n)⁻¹ = scalarUnit n a := Units.ext ha
  have hxa : x.val = scalarUnit n a * physicalParityUnit n := by
    rw [← hva,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨a,?_⟩
  rw [hxa]
  change ((a:ℂ) • 1) * (physicalParityUnit n : QubitMatrix n) = _
  rw [smul_mul_assoc,one_mul,physicalParityUnit_val]

private theorem sector_restriction_tensorParity (e : Bit) :
    tensorZParityRestriction e (tensorPower pauliZ n) = ((-1 : ℂ)^e.val) • 1 := by
  ext y x
  by_cases h : y = x
  · subst y
    have he := (tensorZ_diag_eq_iff_parity x.val e).mpr x.property
    simpa [tensorZParityRestriction,Matrix.one_apply] using he
  · have hv : y.val ≠ x.val := fun he => h (Subtype.ext he)
    simp [tensorZParityRestriction,tensorZ_apply,hv,h]

private theorem sectorOfPhysicalRay_parity (e : Bit)
    (z : projectiveWidthGroup G n) (hz : z.val = projectivize n (physicalParityUnit n)) :
    sectorOfPhysicalRay G hParity e z = 1 := by
  obtain ⟨x,hx⟩ := widthRay_surjective G n z
  obtain ⟨a,ha⟩ := widthRay_eq_physicalParityRay_rep G x ((congrArg Subtype.val hx).trans hz)
  rw [← hx,sectorOfPhysicalRay_widthRay]
  let b := a * (-1:ℂˣ)^e.val
  have hb : parityWidthRepresentation G n e hParity x = scalarHom b := by
    apply Units.ext
    change tensorZParityRestriction e (x.val : QubitMatrix n) = (b:ℂ) • 1
    rw [ha,physical_sector_restriction_smul,sector_restriction_tensorParity,smul_smul]
    rfl
  apply Subtype.ext
  change project (parityWidthRepresentation G n e hParity x) = 1
  rw [hb]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩

private theorem extraspecial_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (h : IsExtraspecial 2 A) :
    IsExtraspecial 2 B := by
  let _ := h.finite
  let _ : Finite B := Finite.of_equiv A e.toEquiv
  have hp := h.isPGroup.of_equiv e
  have hc : Subgroup.center B = commutator B := by
    rw [← Subgroup.map_center_eq e,← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective,h.center_eq_commutator]
    rfl
  have hs (a : B) : a^2 ∈ Subgroup.center B := by
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [← map_pow,← Subgroup.map_center_eq e]
    exact Subgroup.mem_map_of_mem _ (h.pow_mem_center b)
  have hf : commutator B = frattini B := le_antisymm
    (CFSG.OrderReductions.FrattiniElementary.commutator_le_frattini 2 hp)
    (hc ▸ CFSG.SectionRank.Ccomm.frattini_le_of_commutator_pow_mem (Subgroup.center B)
      (fun a b => hc.symm ▸ Subgroup.commutator_mem_commutator
        (Subgroup.mem_top a) (Subgroup.mem_top b)) hs)
  refine ⟨Nat.prime_two,inferInstance,hp,hc,hf,?_⟩
  rw [← Subgroup.map_center_eq e,Subgroup.card_map_of_injective e.injective]
  exact h.card_center

private theorem irreducible_pullback {H K W : Type*} [Group H] [Group K] [AddCommGroup W]
    [Module (ZMod 2) W] (ρ : Representation (ZMod 2) K W) (f : H →* K)
    (hf : Function.Surjective f) (hI : IsIrreducible ρ) : IsIrreducible (ρ.comp f) := by
  let _ := hI
  let _ : Nontrivial W := NativeCharacteristicPCore.representation_nontrivial ρ
  let _ : Nontrivial (Subrepresentation (ρ.comp f)) :=
    ⟨⟨⊥,⊤,fun h => bot_ne_top (congrArg (fun S : Subrepresentation (ρ.comp f) => S.toSubmodule) h :
      (⊥ : Submodule (ZMod 2) W) = ⊤)⟩⟩
  refine ⟨fun S => ?_⟩
  let T : Subrepresentation ρ := {
    toSubmodule := S.toSubmodule
    apply_mem_toSubmodule := fun g _ hx => by
      obtain ⟨x,rfl⟩ := hf g
      exact S.apply_mem_toSubmodule x hx }
  rcases eq_bot_or_eq_top T with he | he
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun U : Subrepresentation ρ => U.toSubmodule) he))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun U : Subrepresentation ρ => U.toSubmodule) he))

private theorem irreducible_action_moves {H W : Type*} [Group H] [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (ρ : Representation (ZMod 2) H W) [IsIrreducible ρ]
    (hd : 1 < Module.finrank (ZMod 2) W) : ∃ g x, ρ g x ≠ x := by
  by_contra! h
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) W)
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  let T : Subrepresentation ρ := {
    toSubmodule := Submodule.span (ZMod 2) {x}
    apply_mem_toSubmodule := fun g y hy => by rw [h g y]; exact hy }
  have ht : Module.finrank (ZMod 2) T.toSubmodule = 1 := finrank_span_singleton hx
  rcases eq_bot_or_eq_top T with he | he
  · have he' : T.toSubmodule = ⊥ :=
      congrArg (fun S : Subrepresentation ρ => S.toSubmodule) he
    rw [he',finrank_bot] at ht
    omega
  · have he' : T.toSubmodule = ⊤ :=
      congrArg (fun S : Subrepresentation ρ => S.toSubmodule) he
    rw [he',finrank_top] at ht
    omega

/-- Independent Pauli images on the two original sectors give a local
extraspecial subgroup of the original projective block group. Its
central involution is represented by the original tensor parity. -/
theorem exists_local_extraspecial_of_independentPaulis {d : ℕ}
    (hn : 0 < n) (hd : 0 < d) [Finite (projectiveWidthGroup G n)]
    [Nonempty (parityLabels n 0)] [Nonempty (parityLabels n 1)]
    (s : System (Label d) (parityLabels n 0)) (t : System (Label d) (parityLabels n 1))
    (hs : ∀ p, labelProjective s p ∈ sectorImage (parityWidthRepresentation G n 0 hParity))
    (ht : ∀ p, labelProjective t p ∈ sectorImage (parityWidthRepresentation G n 1 hParity))
    (hns : ∀ g, project (parityWidthRepresentation G n 0 hParity g) ∈
      Subgroup.normalizer ((labelProjective s).range : Set _))
    (hnt : ∀ g, project (parityWidthRepresentation G n 1 hParity g) ∈
      Subgroup.normalizer ((labelProjective t).range : Set _))
    (hIs : IsIrreducible (labelRepresentation (canonicalLabelQuotient s
      (parityWidthRepresentation G n 0 hParity) hns)))
    (hIt : IsIrreducible (labelRepresentation (canonicalLabelQuotient t
      (parityWidthRepresentation G n 1 hParity) hnt)))
    (hind : Subgroup.prod (pauliImage s (parityWidthRepresentation G n 0 hParity) hs)
        (pauliImage t (parityWidthRepresentation G n 1 hParity) ht) ≤
      jointProjectiveImage (parityWidthRepresentation G n 0 hParity)
        (parityWidthRepresentation G n 1 hParity)) :
    ∃ (E : Subgroup (projectiveWidthGroup G n)) (z : E),
      IsExtraspecial 2 E ∧ Nat.card E = 2^(4*d+1) ∧
      Subgroup.zpowers z = Subgroup.center E ∧ orderOf z = 2 ∧
      ∃ (U : widthGroup G n) (a : ℂˣ), widthRay G n U = z.val ∧
        (U.val : QubitMatrix n) = (a:ℂ) • tensorPower pauliZ n := by
  classical
  let u := parityWidthRepresentation G n 0 hParity
  let v := parityWidthRepresentation G n 1 hParity
  let ψ₀ := sectorOfPhysicalRay G hParity 0
  let ψ₁ := sectorOfPhysicalRay G hParity 1
  let P₀ := pauliImage s u hs
  let P₁ := pauliImage t v ht
  let _ : P₀.Normal := canonicalPauliNormal s u hns hs
  let _ : P₁.Normal := canonicalPauliNormal t v hnt ht
  let F := (P₀.prod P₁).comap (ψ₀.prod ψ₁)
  let _ : F.Normal := Subgroup.Normal.comap (inferInstance : (P₀.prod P₁).Normal) (ψ₀.prod ψ₁)
  let p₀ : F →* P₀ := (ψ₀.comp F.subtype).codRestrict _ (fun x => x.property.1)
  let p₁ : F →* P₁ := (ψ₁.comp F.subtype).codRestrict _ (fun x => x.property.2)
  let e₀ := MonoidHom.ofInjective (sectorPauli_injective s u hs)
  let e₁ := MonoidHom.ofInjective (sectorPauli_injective t v ht)
  let π₀ : F →* Label d := e₀.symm.toMonoidHom.comp p₀
  let π₁ : F →* Label d := e₁.symm.toMonoidHom.comp p₁
  let W := HyperbolicSpace d
  let π : F →* Multiplicative (W × W) :=
    { toFun := fun x => Multiplicative.ofAdd ((π₀ x).toAdd,(π₁ x).toAdd)
      map_one' := by rw [map_one π₀,map_one π₁]; rfl
      map_mul' := by intro x y; rw [map_mul π₀,map_mul π₁]; rfl }
  have h₀ (x : F) : sectorPauli s u hs (π₀ x) = ψ₀ x.val :=
    congrArg Subtype.val (e₀.apply_symm_apply (p₀ x))
  have h₁ (x : F) : sectorPauli t v ht (π₁ x) = ψ₁ x.val :=
    congrArg Subtype.val (e₁.apply_symm_apply (p₁ x))
  have hπ : Function.Surjective π := by
    intro x
    let a : Label d := Multiplicative.ofAdd x.toAdd.1
    let b : Label d := Multiplicative.ofAdd x.toAdd.2
    obtain ⟨g,hg⟩ := hind (show (sectorPauli s u hs a,sectorPauli t v ht b) ∈ P₀.prod P₁ from
      ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩)
    have hga : ψ₀ (widthRay G n g) = sectorPauli s u hs a := by
      rw [sectorOfPhysicalRay_widthRay]
      exact congrArg Prod.fst hg
    have hgb : ψ₁ (widthRay G n g) = sectorPauli t v ht b := by
      rw [sectorOfPhysicalRay_widthRay]
      exact congrArg Prod.snd hg
    let y : F := ⟨widthRay G n g,
      show ψ₀ (widthRay G n g) ∈ P₀ ∧ ψ₁ (widthRay G n g) ∈ P₁ by
        rw [hga,hgb]
        exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩⟩
    have hya := sectorPauli_injective s u hs ((h₀ y).trans hga)
    have hyb := sectorPauli_injective t v ht ((h₁ y).trans hgb)
    refine ⟨y,?_⟩
    change Multiplicative.ofAdd ((π₀ y).toAdd,(π₁ y).toAdd) = x
    rw [hya,hyb]
    rfl
  let Z : projectiveWidthGroup G n := ⟨projectivize n (physicalParityUnit n),
    physicalParityRay_mem_of_independentPaulis G hParity s t hs ht hd hind⟩
  have hz₀ : ψ₀ Z = 1 := sectorOfPhysicalRay_parity G hParity 0 Z rfl
  have hz₁ : ψ₁ Z = 1 := sectorOfPhysicalRay_parity G hParity 1 Z rfl
  let z : F := ⟨Z,show ψ₀ Z ∈ P₀ ∧ ψ₁ Z ∈ P₁ by rw [hz₀,hz₁]; exact ⟨P₀.one_mem,P₁.one_mem⟩⟩
  have hz : orderOf z = 2 := by
    change orderOf (⟨Z,z.property⟩ : F) = 2
    rw [Subgroup.orderOf_mk]
    change orderOf (⟨projectivize n (physicalParityUnit n),Z.property⟩ : projectiveWidthGroup G n) = 2
    rw [Subgroup.orderOf_mk]
    exact physicalParityRay_order_two n hn
  have hzπ : π z = 1 := by
    have he₀ := sectorPauli_injective s u hs ((h₀ z).trans (hz₀.trans (map_one _).symm))
    have he₁ := sectorPauli_injective t v ht ((h₁ z).trans (hz₁.trans (map_one _).symm))
    change Multiplicative.ofAdd ((π₀ z).toAdd,(π₁ z).toAdd) = 1
    rw [he₀,he₁]
    rfl
  let ω := widthRay G n
  let α : widthGroup G n →* MulAut F := F.normalizerMonoidHom.comp
    (ω.codRestrict (Subgroup.normalizer (F : Set (projectiveWidthGroup G n))) (fun g => by
      rw [F.normalizer_eq_top]
      trivial))
  have hα_val (g : widthGroup G n) (x : F) :
      (α g x).val = ω g * x.val * (ω g)⁻¹ := rfl
  have hαK (g : widthGroup G n) (x : F) (hx : x ∈ π.ker) : α g x = x := by
    have hx0 : π₀ x = 1 := congrArg (fun a : Multiplicative (W × W) =>
      Multiplicative.ofAdd a.toAdd.1) (MonoidHom.mem_ker.mp hx)
    have hx1 : π₁ x = 1 := congrArg (fun a : Multiplicative (W × W) =>
      Multiplicative.ofAdd a.toAdd.2) (MonoidHom.mem_ker.mp hx)
    have hx₀ : ψ₀ x.val = 1 := (h₀ x).symm.trans (by rw [hx0,map_one])
    have hx₁ : ψ₁ x.val = 1 := (h₁ x).symm.trans (by rw [hx1,map_one])
    obtain ⟨y,hy⟩ := widthRay_surjective G n x.val
    have hy₀ : project (u y) = 1 := by
      rw [← hy,sectorOfPhysicalRay_widthRay] at hx₀
      exact congrArg Subtype.val hx₀
    have hy₁ : project (v y) = 1 := by
      rw [← hy,sectorOfPhysicalRay_widthRay] at hx₁
      exact congrArg Subtype.val hx₁
    have hc := (width_relative_scalar_commute G hParity y g hy₀ hy₁).map ω
    apply Subtype.ext
    rw [hα_val,← hy,← hc.eq,mul_assoc,mul_inv_cancel,mul_one]
  have hzC : z ∈ Subgroup.center F := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨g,hg⟩ := widthRay_surjective G n x.val
    have he := congrArg Subtype.val (hαK g z (MonoidHom.mem_ker.mpr hzπ))
    rw [hα_val,hg] at he
    exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp he)
  let qs := canonicalLabelProjection s u hns
  let qt := canonicalLabelProjection t v hnt
  let ρ₀ := (labelRepresentation (canonicalLabelQuotient s u hns)).comp qs
  let ρ₁ := (labelRepresentation (canonicalLabelQuotient t v hnt)).comp qt
  let _ : IsIrreducible ρ₀ := irreducible_pullback _ _ (canonicalLabelProjection_surjective _ _ _) hIs
  let _ : IsIrreducible ρ₁ := irreducible_pullback _ _ (canonicalLabelProjection_surjective _ _ _) hIt
  have hdW : Module.finrank (ZMod 2) W = 2*d := by
    rw [Module.finrank_prod]
    simp [BinarySpace,two_mul]
  have hαπ₀ (g : widthGroup G n) (x : F) :
      π₀ (α g x) = Multiplicative.ofAdd (ρ₀ g (π₀ x).toAdd) := by
    apply sectorPauli_injective s u hs
    change sectorPauli s u hs (π₀ (α g x)) = sectorPauli s u hs (labelAut (qs g).val (π₀ x))
    rw [h₀,hα_val,map_mul,map_mul,map_inv,sectorOfPhysicalRay_widthRay,← h₀]
    exact sectorPauli_conjugation s u hs qs (canonicalLabelProjection_realizes s u hns) g (π₀ x)
  have hαπ₁ (g : widthGroup G n) (x : F) :
      π₁ (α g x) = Multiplicative.ofAdd (ρ₁ g (π₁ x).toAdd) := by
    apply sectorPauli_injective t v ht
    change sectorPauli t v ht (π₁ (α g x)) = sectorPauli t v ht (labelAut (qt g).val (π₁ x))
    rw [h₁,hα_val,map_mul,map_mul,map_inv,sectorOfPhysicalRay_widthRay,← h₁]
    exact sectorPauli_conjugation t v ht qt (canonicalLabelProjection_realizes t v hnt) g (π₁ x)
  have hαπ (g : widthGroup G n) (x : F) :
      π (α g x) = Multiplicative.ofAdd (ρ₀ g (π x).toAdd.1,ρ₁ g (π x).toAdd.2) := by
    change Multiplicative.ofAdd ((π₀ (α g x)).toAdd,(π₁ (α g x)).toAdd) = _
    rw [hαπ₀,hαπ₁]
    rfl
  let B : LinearMap.BilinForm (ZMod 2) (W × W) := pairedBinaryForm s t
  have hB : B.SeparatingLeft := pairedBinaryForm_separatingLeft s t
  have hcomm (x y : F) : ⁅x,y⁆ = z^(B (π x).toAdd (π y).toAdd).val := by
    obtain ⟨gx,hgx⟩ := widthRay_surjective G n x.val
    obtain ⟨gy,hgy⟩ := widthRay_surjective G n y.val
    have hx₀ : project (u gx) = labelProjective s (π₀ x) := by
      have he := h₀ x
      rw [← hgx,sectorOfPhysicalRay_widthRay] at he
      exact congrArg Subtype.val he.symm
    have hx₁ : project (v gx) = labelProjective t (π₁ x) := by
      have he := h₁ x
      rw [← hgx,sectorOfPhysicalRay_widthRay] at he
      exact congrArg Subtype.val he.symm
    have hy₀ : project (u gy) = labelProjective s (π₀ y) := by
      have he := h₀ y
      rw [← hgy,sectorOfPhysicalRay_widthRay] at he
      exact congrArg Subtype.val he.symm
    have hy₁ : project (v gy) = labelProjective t (π₁ y) := by
      have he := h₁ y
      rw [← hgy,sectorOfPhysicalRay_widthRay] at he
      exact congrArg Subtype.val he.symm
    have he := width_commutator_of_sectorPaulis G hParity s t gx gy
      (π₀ x) (π₀ y) (π₁ x) (π₁ y) hx₀ hy₀ hx₁ hy₁
    have hEq (a b : F) : B (π a).toAdd (π b).toAdd =
        binaryValue s (π₀ b) (π₀ a) + binaryValue t (π₁ b) (π₁ a) := rfl
    apply Subtype.ext
    apply Subtype.ext
    change ⁅x.val.val,y.val.val⁆ =
      (projectivize n (physicalParityUnit n)) ^ (B (π x).toAdd (π y).toAdd).val
    rw [hEq,← hgx,← hgy]
    let f := (projectivize n).comp (widthGroup G n).subtype
    exact (map_commutatorElement f gx gy).symm.trans he
  have hcom : commutator F ≤ Subgroup.zpowers z := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    rw [hcomm]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hMove₀ := irreducible_action_moves ρ₀ (by omega : 1 < Module.finrank (ZMod 2) W)
  have hMove₁ := irreducible_action_moves ρ₁ (by omega : 1 < Module.finrank (ZMod 2) W)
  have hSq := square_adjustment_of_irreducible_sector_actions π hπ z hzC hzπ hcom α ρ₀ ρ₁
    hMove₀ hMove₁ hαK hαπ
  let _ : Nontrivial (W × W) := Module.nontrivial_of_finrank_pos (by rw [Module.finrank_prod]; omega :
    0 < Module.finrank (ZMod 2) (W × W))
  obtain ⟨U,hzU,hCard,hU,hzCenter,_⟩ :=
    exists_extraspecial_of_square_adjustment π hπ z hz hzC hzπ B hB hcomm hSq
  let E := U.map F.subtype
  let e : U ≃* E := Subgroup.equivMapOfInjective U F.subtype F.subtype_injective
  let Z' := e ⟨z,hzU⟩
  have hEq : Z'.val = Z := rfl
  have hZE : Subgroup.zpowers Z' = Subgroup.center E := by
    rw [← Subgroup.map_center_eq e,← hzCenter,MonoidHom.map_zpowers]
    rfl
  have hSize : Nat.card E = 2^(4*d+1) := by
    rw [← Nat.card_congr e.toEquiv,hCard,Module.finrank_prod,hdW]
    congr 1
    omega
  have hOrder : orderOf Z' = 2 := by
    rw [e.orderOf_eq,Subgroup.orderOf_mk]
    exact hz
  obtain ⟨g,hg⟩ := widthRay_surjective G n Z
  obtain ⟨a,ha⟩ := widthRay_eq_physicalParityRay_rep G g (congrArg Subtype.val hg)
  exact ⟨E,Z',extraspecial_mulEquiv e hU,hSize,hZE,hOrder,g,a,hg.trans hEq.symm,ha⟩

end
end AdditiveDichotomyRebuild.NativeParityIndependentLocalExtraspecial
