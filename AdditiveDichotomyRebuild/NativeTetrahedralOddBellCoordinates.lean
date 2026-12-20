import AdditiveDichotomyRebuild.NativeTetrahedralOddChargeResidualCover
import AdditiveDichotomyRebuild.NativeCyclicWeilBellExchange

/-! The Bell antiunitary is tested in the two original parity gauge
coordinates and in the three actual cubic projections. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics ProjectiveTower Representation Module Matrix
open NativePhysicalV4Sector NativeParityTranspositionTrace
open NativeCanonicalWeilCenter TensorFrameReflection
open NativeBellCharacterBridge NativeCyclicWeilBellExchange NativeWeilFusionCapacity
open NativeMultiplicityMoments
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- One of the two literal state rows after reindexing the global
Pauli axes to the single gauge factor. -/
def oddGaugeRead {n : ℕ} (hn : Odd n) (a : Bit) :
    State n →ₗ[ℂ] (parityLabels n 0 → ℂ) where
  toFun x := fun j => x ((oddGaugeEquiv hn).symm (a,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oddGaugeWrite {n : ℕ} (hn : Odd n) (a : Bit) :
    (parityLabels n 0 → ℂ) →ₗ[ℂ] State n where
  toFun x := fun j => if (oddGaugeEquiv hn j).1=a then x (oddGaugeEquiv hn j).2 else 0
  map_add' x y := by funext j; by_cases h : (oddGaugeEquiv hn j).1=a <;> simp [h]
  map_smul' c x := by funext j; by_cases h : (oddGaugeEquiv hn j).1=a <;> simp [h]

theorem oddGaugeRead_write {n : ℕ} (hn : Odd n) (a b : Bit)
    (x : parityLabels n 0 → ℂ) : oddGaugeRead hn a (oddGaugeWrite hn b x) = if a=b then x else 0 := by
  funext j
  change (if ((oddGaugeEquiv hn) ((oddGaugeEquiv hn).symm (a,j))).1=b then
      x ((oddGaugeEquiv hn) ((oddGaugeEquiv hn).symm (a,j))).2 else 0) = _
  rw [Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem oddGaugeRead_all_zero {n : ℕ} (hn : Odd n) (x : State n)
    (hx : ∀ a, oddGaugeRead hn a x=0) : x=0 := by
  funext j
  let p := oddGaugeEquiv hn j
  have h := congrFun (hx p.1) p.2
  change x ((oddGaugeEquiv hn).symm (oddGaugeEquiv hn j)) = 0 at h
  rwa [Equiv.symm_apply_apply] at h

/-- Reading either gauge row exactly intertwines the original width
action and its one logical action. -/
theorem oddGaugeRead_width_action (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (g : widthGroup G n) (a : Bit) (x : State n) :
    oddGaugeRead hn a ((g.val : QubitMatrix n).mulVec x) =
      (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val.mulVec (oddGaugeRead hn a x) := by
  let E := oddGaugeEquiv hn
  let A := (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val
  have h := congrArg (oddGaugeMatrix hn) (widthMatrix_eq_oddLogicalLift G hn hG g)
  rw [oddGauge_logicalLift] at h
  have he (i j : Bit × parityLabels n 0) :
      (g.val : QubitMatrix n) (E.symm i) (E.symm j)=
        (1 : UnaryMatrix) i.1 j.1 * A i.2 j.2 := by
    exact congrArg (fun M : OddGaugeMatrix n => M i j) h
  funext t
  change (∑ y : Bits n, (g.val : QubitMatrix n) (E.symm (a,t)) y*x y) =
    ∑ y : parityLabels n 0, A t y*x (E.symm (a,y))
  let f := fun y : Bit × parityLabels n 0 =>
    (g.val : QubitMatrix n) (E.symm (a,t)) (E.symm y) * x (E.symm y)
  calc
    _ = ∑ y : Bits n, f (E y) := by simp [f]
    _ = ∑ p : Bit × parityLabels n 0, f p := sum_equiv E f
    _ = _ := by
      simp only [f,he,Fintype.sum_prod_type,Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

theorem oddGaugeWrite_width_action (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (g : widthGroup G n) (a : Bit)
    (x : parityLabels n 0→ℂ) :
    (g.val : QubitMatrix n).mulVec (oddGaugeWrite hn a x) =
      oddGaugeWrite hn a
        ((oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val.mulVec x) := by
  apply sub_eq_zero.mp
  apply oddGaugeRead_all_zero hn
  intro b
  rw [map_sub,oddGaugeRead_width_action G hn hG,oddGaugeRead_write,oddGaugeRead_write]
  split_ifs <;> simp

/-- A nonzero semilinear projective intertwiner of simple complex
representations is bijective. -/
theorem bijective_of_nonzero_semilinear_covariant
    {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (ξ : Γ →* ℂˣ)
    (J : V →ₛₗ[starRingEnd ℂ] W) (hJ : J ≠ 0)
    (h : ∀ g x, σ g (J x) = (ξ g:ℂ) • J (ρ g x)) :
    Function.Bijective J := by
  let K : Subrepresentation ρ :=
    { toSubmodule := J.ker
      apply_mem_toSubmodule := by
        intro g x hx
        apply LinearMap.mem_ker.mpr
        have hz := h g x
        rw [LinearMap.mem_ker.mp hx,map_zero] at hz
        exact (smul_eq_zero.mp hz.symm).resolve_left (ξ g).ne_zero }
  let R : Subrepresentation σ :=
    { toSubmodule := J.range
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
        rw [h g y]
        exact J.range.smul_mem _ (LinearMap.mem_range_self _ _) }
  have hK : K ≠ ⊤ := by
    intro he
    apply hJ
    ext x
    apply LinearMap.mem_ker.mp
    change x ∈ K.toSubmodule
    rw [he]
    trivial
  have hR : R ≠ ⊥ := by
    intro he
    apply hJ
    ext x
    have hh : J x ∈ R.toSubmodule := LinearMap.mem_range_self _ _
    rw [he] at hh
    change J x ∈ (⊥ : Submodule ℂ W) at hh
    exact (Submodule.mem_bot ℂ).mp hh
  exact ⟨LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule
       ((eq_bot_or_eq_top K).resolve_right hK)),
     LinearMap.range_eq_top.mp (congrArg Subrepresentation.toSubmodule
       ((eq_bot_or_eq_top R).resolve_left hR))⟩

private abbrev logicalFunctions (n : ℕ) :
    EuclideanSpace ℂ (parityLabels n 0) ≃ₗ[ℂ] (parityLabels n 0 → ℂ) :=
  WithLp.linearEquiv 2 ℂ _

/-- Evaluate the actual charge coordinates in either physical gauge row. -/
def oddPhysicalChargeWrite (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) (a : Bit) :
    (Fin (oddLogicalChargeDegree hn ζ) → ℂ) →ₗ[ℂ] State n :=
  (oddGaugeWrite hn a).comp ((logicalFunctions n).toLinearMap.comp
    (oddLogicalChargeEvaluation G hn hG ζ).toLinearMap)

theorem oddPhysicalChargeWrite_injective (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) (a : Bit) :
    Function.Injective (oddPhysicalChargeWrite G hn hG ζ a) := by
  intro x y h
  apply oddLogicalChargeEvaluation_injective G hn hG ζ
  apply (logicalFunctions n).injective
  let E := logicalFunctions n
  let S := oddLogicalChargeEvaluation G hn hG ζ
  have he := congrArg (oddGaugeRead hn a) h
  change oddGaugeRead hn a (oddGaugeWrite hn a (E (S x))) =
    oddGaugeRead hn a (oddGaugeWrite hn a (E (S y))) at he
  have readWrite (z : parityLabels n 0 → ℂ) :
      oddGaugeRead hn a (oddGaugeWrite hn a z) = z :=
    (oddGaugeRead_write hn a a z).trans (if_pos rfl)
  exact (readWrite (E (S x))).symm.trans (he.trans (readWrite (E (S y))))

theorem oddPhysicalChargeWrite_covariant (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (ζ : ℂ) (a : Bit) (g : widthGroup G n)
    (x : Fin (oddLogicalChargeDegree hn ζ) → ℂ) :
    (g.val : QubitMatrix n).mulVec (oddPhysicalChargeWrite G hn hG ζ a x) =
      oddPhysicalChargeWrite G hn hG ζ a
        ((oddLogicalActualChargeUnitary G hn hG ζ g).val.mulVec x) := by
  let E := logicalFunctions n
  let S := oddLogicalChargeEvaluation G hn hG ζ
  change (g.val : QubitMatrix n).mulVec (oddGaugeWrite hn a (E (S x))) =
    oddGaugeWrite hn a (E (S ((oddLogicalActualChargeUnitary G hn hG ζ g).val.mulVec x)))
  rw [oddGaugeWrite_width_action G hn hG]
  exact congrArg ((oddGaugeWrite hn a) ∘ E)
    (IntertwiningMap.isIntertwining _ _ S g x).symm

/-- Read one actual spectral component from one physical gauge row. -/
def oddPhysicalChargeRead (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) {ζ : ℂ} (hζ : ζ^3=1) (a : Bit) :
    State n →ₗ[ℂ] (Fin (oddLogicalChargeDegree hn ζ) → ℂ) :=
  let T := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let P := cubicProjection T ζ
  let Y := P.codRestrict (oddLogicalChargeSpace hn ζ)
    (cubicProjection_isProj T ζ (oddLogicalCubic_euclidean_cube hn) hζ).map_mem
  (oddLogicalChargeCoordinateEquiv G hn hG ζ).symm.toLinearEquiv.toLinearMap.comp
    (Y.comp ((logicalFunctions n).symm.toLinearMap.comp (oddGaugeRead hn a)))

theorem oddPhysicalChargeRead_covariant (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) {ζ : ℂ} (hζ : ζ^3=1)
    (a : Bit) (g : widthGroup G n) (x : State n) :
    oddPhysicalChargeRead G hn hG hζ a ((g.val : QubitMatrix n).mulVec x) =
      (oddLogicalActualChargeUnitary G hn hG ζ g).val.mulVec
        (oddPhysicalChargeRead G hn hG hζ a x) := by
  let D := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let ρ := oddLogicalEuclideanAction G n hG
  let P := cubicProjection D ζ
  let Y := P.codRestrict (oddLogicalChargeSpace hn ζ)
    (cubicProjection_isProj D ζ (oddLogicalCubic_euclidean_cube hn) hζ).map_mem
  let E := logicalFunctions n
  let e := (oddLogicalChargeCoordinateEquiv G hn hG ζ).symm
  have hD : Commute (ρ g) D := by
    let A : OddLogicalMatrix n := (oddLogicalUnitary G (libraryGlobals_of_tetrahedral G hG) n g).val
    have he := congrArg (fun B : OddLogicalMatrix n => B.toEuclideanLin)
      (oddLogicalWidth_commutes_cubic G hn hG g).symm.eq
    change A.toEuclideanLin.comp D = D.comp A.toEuclideanLin
    simpa only [A,D,Matrix.toEuclideanLin,Matrix.toLpLin_mul_same] using he
  have hP : Commute P (ρ g) := by
    symm
    change ρ g * cubicProjection D ζ = cubicProjection D ζ * ρ g
    simp only [cubicProjection,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
      hD.eq,(hD.pow_right 2).eq,mul_one,one_mul]
  rw [show oddPhysicalChargeRead G hn hG hζ a ((g.val : QubitMatrix n).mulVec x) =
    e (Y (E.symm (oddGaugeRead hn a ((g.val : QubitMatrix n).mulVec x)))) from rfl,
    oddGaugeRead_width_action G hn hG]
  let y := E.symm (oddGaugeRead hn a x)
  have hY : Y (ρ g y) = (oddLogicalChargeSubrepresentation G hn hG ζ).toRepresentation g (Y y) :=
    Subtype.ext (congrArg (fun A : Module.End ℂ _ => A y) hP.eq)
  change e (Y (ρ g y)) = (oddLogicalActualChargeUnitary G hn hG ζ g).val.mulVec (e (Y y))
  rw [hY]
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (Y y)

theorem oddPhysicalChargeRead_all_zero (G : GateLibrary) {n : ℕ} (hn : Odd n)
    (hG : ∀ g, Fixed (G.matrix g)) (w : ℂ) (hw : IsPrimitiveRoot w 3) (x : State n)
    (hRoots : ∀ i : Fin 3, (w^i.val)^3=1)
    (hx : ∀ (a : Bit) (i : Fin 3), oddPhysicalChargeRead G hn hG (hRoots i) a x=0) :
    x=0 := by
  apply oddGaugeRead_all_zero hn
  intro a
  let T := Matrix.toEuclideanLin (oddLogicalCubic hn)
  let v := (logicalFunctions n).symm (oddGaugeRead hn a x)
  have hz (i : Fin 3) : cubicProjection T (w^i.val) v=0 := by
    let e := (oddLogicalChargeCoordinateEquiv G hn hG (w^i.val)).symm
    let y : oddLogicalChargeSpace hn (w^i.val) :=
      ⟨cubicProjection T (w^i.val) v,
        (cubicProjection_isProj T (w^i.val)
          (oddLogicalCubic_euclidean_cube hn) (hRoots i)).map_mem v⟩
    have hRead : e.toLinearEquiv y = 0 := hx a i
    have he : y = 0 := e.toLinearEquiv.injective (hRead.trans (map_zero _).symm)
    exact congrArg Subtype.val he
  apply (logicalFunctions n).symm.injective
  rw [map_zero]
  have h := congrArg (fun A : Module.End ℂ _ => A v) (cubicProjection_sum_primitive T w hw)
  change cubicProjection T 1 v+cubicProjection T w v+cubicProjection T (w^2) v=v at h
  rw [show cubicProjection T 1 v=0 by simpa using hz 0,
    show cubicProjection T w v=0 by simpa using hz 1,
    show cubicProjection T (w^2) v=0 from hz (2 : Fin 3),zero_add,zero_add] at h
  exact h.symm

end
end AdditiveDichotomyRebuild.NativeTetrahedral
