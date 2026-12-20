import AdditiveDichotomyRebuild.UnarySymmetryGroups
import AdditiveDichotomyRebuild.NativeAbelianDiagonalization
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.IntegralDomain

/-! The original projective unary symmetry acts on the actual complex
rays of the one-qubit space. -/
namespace AdditiveDichotomyRebuild.NativeUnaryProjectiveRayAction

open GateSemantics UnarySymmetryGroups Projectivization
open scoped LinearAlgebra.Projectivization MatrixGroups

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev UnarySpace := Fin 2 → ℂ
abbrev UnaryRay := Projectivization ℂ UnarySpace

def unaryLinear : U2 →* (UnarySpace ≃ₗ[ℂ] UnarySpace) :=
  ((Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := ℂ)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ UnarySpace)).toMonoidHom.comp
    unaryUnitarySubgroup.subtype

theorem unaryLinear_apply (u : U2) (x : UnarySpace) :
    unaryLinear u x = (matrix u).mulVec x := rfl

private def unaryRayMap (u : U2) : UnaryRay → UnaryRay :=
  Projectivization.map (unaryLinear u).toLinearMap (unaryLinear u).injective

private theorem unaryRayMap_one : unaryRayMap 1 = id := by
  calc
    unaryRayMap 1 = Projectivization.map
        (1 : UnarySpace ≃ₗ[ℂ] UnarySpace).toLinearMap (LinearEquiv.refl ℂ UnarySpace).injective :=
      congrArg (fun f : UnarySpace ≃ₗ[ℂ] UnarySpace => Projectivization.map f.toLinearMap f.injective)
        (map_one unaryLinear)
    _ = id := Projectivization.map_id

private theorem unaryRayMap_mul (u v : U2) :
    unaryRayMap (u*v) = unaryRayMap u ∘ unaryRayMap v := by
  calc
    unaryRayMap (u*v) = Projectivization.map
        (unaryLinear u * unaryLinear v).toLinearMap (unaryLinear u * unaryLinear v).injective :=
      congrArg (fun f : UnarySpace ≃ₗ[ℂ] UnarySpace => Projectivization.map f.toLinearMap f.injective)
        (map_mul unaryLinear u v)
    _ = unaryRayMap u ∘ unaryRayMap v :=
      Projectivization.map_comp (unaryLinear v).toLinearMap (unaryLinear v).injective
        (unaryLinear u).toLinearMap (unaryLinear u).injective _

private def unaryRayPerm : U2 →* Equiv.Perm UnaryRay where
  toFun u :=
    { toFun := unaryRayMap u
      invFun := unaryRayMap u⁻¹
      left_inv := by
        intro x
        have h := congrFun (unaryRayMap_mul u⁻¹ u) x
        rw [inv_mul_cancel, unaryRayMap_one] at h
        exact h.symm
      right_inv := by
        intro x
        have h := congrFun (unaryRayMap_mul u u⁻¹) x
        rw [mul_inv_cancel, unaryRayMap_one] at h
        exact h.symm }
  map_one' := by
    ext x
    exact congrFun unaryRayMap_one x
  map_mul' u v := by
    ext x
    exact congrFun (unaryRayMap_mul u v) x

private theorem unaryRayPerm_scalar : scalarUnitaries ≤ unaryRayPerm.ker := by
  rintro u ⟨z,hz⟩
  apply Equiv.ext
  intro x
  induction x using Projectivization.ind with
  | h v hv =>
    change unaryRayMap u (Projectivization.mk ℂ v hv) = _
    rw [unaryRayMap, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨z, ?_⟩
    change z • v = unaryLinear u v
    rw [unaryLinear_apply, hz, Matrix.smul_mulVec, Matrix.one_mulVec]

def projectiveUnaryRayPerm : PU2 →* Equiv.Perm UnaryRay :=
  QuotientGroup.lift scalarUnitaries unaryRayPerm unaryRayPerm_scalar

instance : MulAction PU2 UnaryRay where
  smul g := projectiveUnaryRayPerm g
  one_smul x := by
    change projectiveUnaryRayPerm 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change projectiveUnaryRayPerm (g*h) x = projectiveUnaryRayPerm g (projectiveUnaryRayPerm h x)
    rw [map_mul]
    rfl

theorem smul_mk_unaryRay (u : U2) (v : UnarySpace) (hv : v ≠ 0) :
    projectivize u • Projectivization.mk ℂ v hv =
      Projectivization.mk ℂ (unaryLinear u v)
        (map_zero (unaryLinear u) ▸ (unaryLinear u).injective.ne hv) := by
  change unaryRayMap u (Projectivization.mk ℂ v hv) = _
  exact Projectivization.map_mk _ _ _ _

private def literalUnitary : U2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun u := ⟨matrix u, Matrix.mem_unitaryGroup_iff'.mpr (matrix_unitary u).1⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem unary_distinct_eigenbasis (u : U2) (hu : projectivize u ≠ 1) :
    ∃ (b : Module.Basis (Fin 2) ℂ UnarySpace) (e : Fin 2 → ℂ),
      Function.Injective e ∧ ∀ i, unaryLinear u (b i) = e i • b i := by
  let Z := Subgroup.zpowers u
  let U : Z := ⟨u, Subgroup.mem_zpowers u⟩
  let : IsCyclic Z := inferInstanceAs (IsCyclic (Subgroup.zpowers u))
  let : IsMulCommutative Z := IsCyclic.isMulCommutative
  obtain ⟨b₀, eg, hb⟩ := NativeAbelianDiagonalization.abelian_orthonormal_eigenbasis
    (literalUnitary.comp Z.subtype) (fun a b => mul_comm' a b)
  let b := b₀.toBasis.map (WithLp.linearEquiv 2 ℂ UnarySpace)
  let e := eg U
  have heig (i : Fin 2) : unaryLinear u (b i) = e i • b i := hb U i
  refine ⟨b, e, ?_, heig⟩
  intro i j hij
  by_contra hneq
  have hec (k : Fin 2) : e k = e i := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  apply hu
  apply (projectivize_eq_one_iff u).2
  refine ⟨e i, ?_⟩
  change matrix u = e i • (1 : UnaryMatrix)
  apply Matrix.toLin'.injective
  apply b.ext
  intro k
  rw [map_smul, Matrix.toLin'_one, LinearMap.smul_apply]
  change unaryLinear u (b k) = e i • b k
  rw [heig,hec]

private theorem rep_coordinate_after_unaryLinear (u : U2)
    (b : Module.Basis (Fin 2) ℂ UnarySpace) (e : Fin 2 → ℂ)
    (he : ∀ i, unaryLinear u (b i) = e i • b i)
    (x : UnarySpace) (i : Fin 2) :
    b.repr (unaryLinear u x) i = e i * b.repr x i := by
  classical
  have h : (b.coord i).comp (unaryLinear u).toLinearMap = e i • b.coord i := by
    apply b.ext
    intro j
    change b.repr (unaryLinear u (b j)) i = e i * b.repr (b j) i
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  exact DFunLike.congr_fun h x

/-- Every nonidentity original projective rotation fixes exactly two rays. -/
theorem card_fixedBy_unaryRay (g : PU2) (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy UnaryRay g) = 2 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective scalarUnitaries g
  change projectivize u ≠ 1 at hg
  change Nat.card (MulAction.fixedBy UnaryRay (projectivize u)) = 2
  obtain ⟨b, e, heInj, he⟩ := unary_distinct_eigenbasis u hg
  let P (i : Fin 2) : UnaryRay := Projectivization.mk ℂ (b i) (b.ne_zero i)
  have hP (i : Fin 2) : P i ∈ MulAction.fixedBy UnaryRay (projectivize u) := by
    change projectivize u • P i = P i
    dsimp only [P]
    rw [smul_mk_unaryRay]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    exact ⟨e i, (he i).symm⟩
  let F (i : Fin 2) : MulAction.fixedBy UnaryRay (projectivize u) := ⟨P i, hP i⟩
  have hi : Function.Injective F := by
    intro i j h
    have hR := congrArg Subtype.val h
    change P i = P j at hR
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hR
    by_contra hn
    have hcheck := congrArg (fun v => b.repr v i) hc
    simpa [Module.Basis.repr_self_apply, hn, Ne.symm hn] using hcheck
  have hs : Function.Surjective F := by
    rintro ⟨x, hx⟩
    have hx' : projectivize u • x = x := hx
    let v := x.rep
    have hv : v ≠ 0 := x.rep_nonzero
    rw [← Projectivization.mk_rep x, smul_mk_unaryRay] at hx'
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hx'
    have hcoor (j : Fin 2) (hj : b.repr v j ≠ 0) : e j = c := by
      have hj' := congrArg (fun x => b.repr x j) hc
      rw [rep_coordinate_after_unaryLinear u b e he] at hj'
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hj'
      exact (mul_right_cancel₀ hj hj').symm
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! h
      exact hv (b.repr.injective (by ext j; simp [h]))
    have hvanish (j : Fin 2) (hj : j ≠ i) : b.repr v j = 0 := by
      by_contra hn
      exact hj (heInj ((hcoor j hn).trans (hcoor i hi).symm))
    refine ⟨i, Subtype.ext ?_⟩
    change P i = x
    rw [← Projectivization.mk_rep x]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨(b.repr v i)⁻¹, ?_⟩
    change (b.repr v i)⁻¹ • v = b i
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, inv_mul_cancel₀ hi]
    · rw [ite_eq_right hij, hvanish j (Ne.symm hij), mul_zero]
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hi, hs⟩), Nat.card_fin]

private def coordinateVector : UnarySpace := Pi.single 0 1

private theorem coordinateVector_ne_zero : coordinateVector ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  simp [coordinateVector] at h₀

private def coordinateRay : UnaryRay :=
  Projectivization.mk ℂ coordinateVector coordinateVector_ne_zero

private theorem coordinate_unary_entries (u : U2)
    (h : projectivize u • coordinateRay = coordinateRay) :
    matrix u 1 0 = 0 ∧ matrix u 0 1 = 0 ∧ matrix u 0 0 ≠ 0 ∧ matrix u 1 1 ≠ 0 := by
  change projectivize u • Projectivization.mk ℂ coordinateVector coordinateVector_ne_zero =
    Projectivization.mk ℂ coordinateVector coordinateVector_ne_zero at h
  rw [smul_mk_unaryRay] at h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have h10 : matrix u 1 0 = 0 := by
    have h₁ := congrFun hc 1
    rw [unaryLinear_apply] at h₁
    simpa [coordinateVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₁.symm
  have he (i j : Fin 2) :
      star (matrix u 0 i) * matrix u 0 j + star (matrix u 1 i) * matrix u 1 j =
        (1 : UnaryMatrix) i j := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (matrix_unitary u).1 i) j
  have h00 : matrix u 0 0 ≠ 0 := by
    intro hz
    simpa [hz, h10] using he 0 0
  have h01 : matrix u 0 1 = 0 := by
    have hcheck : star (matrix u 0 0) * matrix u 0 1 = 0 := by simpa [h10] using he 0 1
    exact (mul_eq_zero.mp hcheck).resolve_left (star_ne_zero.mpr h00)
  have h11 : matrix u 1 1 ≠ 0 := by
    intro hz
    simpa [hz, h01] using he 1 1
  exact ⟨h10, h01, h00, h11⟩

private theorem isCyclic_of_finite_in_coordinate_stabilizer (S : Subgroup PU2) [Finite S]
    (hS : S ≤ MulAction.stabilizer PU2 coordinateRay) : IsCyclic S := by
  let P := S.comap projectivize
  let π : P →* S := (projectivize.comp P.subtype).codRestrict S (fun u => u.property)
  have hsur : Function.Surjective π := by
    intro g
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective scalarUnitaries g.val
    refine ⟨⟨u, ?_⟩, Subtype.ext hu⟩
    change projectivize u ∈ S
    change projectivize u = g.val at hu
    rw [hu]
    exact g.property
  have hu (u : P) : projectivize u.val • coordinateRay = coordinateRay :=
    hS u.property
  have hEntry (u : P) := coordinate_unary_entries u.val (hu u)
  have hne (u : P) (i : Fin 2) : matrix u.val i i ≠ 0 := by
    fin_cases i
    · exact (hEntry u).2.2.1
    · exact (hEntry u).2.2.2
  let e (i : Fin 2) : P →* ℂˣ :=
    { toFun := fun u => Units.mk0 (matrix u.val i i) (hne u i)
      map_one' := Units.ext (by simp)
      map_mul' := fun u v => Units.ext (by
        fin_cases i
        · change matrix (u.val * v.val) 0 0 = matrix u.val 0 0 * matrix v.val 0 0
          rw [matrix_mul, Matrix.mul_apply, Fin.sum_univ_two, (hEntry u).2.1, zero_mul, add_zero]
        · change matrix (u.val * v.val) 1 1 = matrix u.val 1 1 * matrix v.val 1 1
          rw [matrix_mul, Matrix.mul_apply, Fin.sum_univ_two, (hEntry u).1, zero_mul, zero_add]) }
  let χ : P →* ℂˣ :=
    { toFun := fun u => e 1 u / e 0 u
      map_one' := by simp
      map_mul' := by intro u v; simp only [map_mul, mul_div_mul_comm] }
  have hker : π.ker = χ.ker := by
    ext u
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change π u = 1 ↔ e 1 u / e 0 u = 1
    rw [div_eq_one, ← Subtype.val_inj]
    change projectivize u.val = 1 ↔ e 1 u = e 0 u
    rw [projectivize_eq_one_iff]
    constructor
    · rintro ⟨z, hz⟩
      apply Units.ext
      change matrix u.val 1 1 = matrix u.val 0 0
      simp [hz]
    · intro h
      have he : matrix u.val 1 1 = matrix u.val 0 0 := congrArg Units.val h
      refine ⟨matrix u.val 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp [(hEntry u).2.1]
      · simp [(hEntry u).1]
      · simpa using he
  let E : (P ⧸ π.ker) ≃* S := QuotientGroup.liftEquiv π.ker hsur rfl
  let f := QuotientGroup.lift π.ker χ hker.le
  have hfi : Function.Injective f := (QuotientGroup.injective_lift_iff π.ker χ hker.le).2 hker
  let : Finite (P ⧸ π.ker) := Finite.of_injective E E.injective
  let R := f.range
  let : Finite R := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : IsCyclic R := inferInstanceAs (IsCyclic f.range)
  exact isCyclic_of_injective ((MonoidHom.ofInjective hfi).toMonoidHom.comp E.symm.toMonoidHom)
    ((MonoidHom.ofInjective hfi).injective.comp E.symm.injective)

private theorem ray_eq_coordinate_translate (x : UnaryRay) :
    ∃ u : U2, x = projectivize u • coordinateRay := by
  let v := x.rep
  have hv : v ≠ 0 := x.rep_nonzero
  let t : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
  have ht : 0 < t := by
    by_contra! h
    have h₀ : Complex.normSq (v 0) = 0 := by
      dsimp [t] at h
      linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]
    have h₁ : Complex.normSq (v 1) = 0 := by
      dsimp [t] at h
      linarith [Complex.normSq_nonneg (v 0), Complex.normSq_nonneg (v 1)]
    apply hv
    funext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h₀
    · exact Complex.normSq_eq_zero.mp h₁
  let r : ℂ := (Real.sqrt t : ℝ)
  have hr : r ≠ 0 := by
    change ((Real.sqrt t : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  let a := v 0 / r
  let b := v 1 / r
  let M : UnaryMatrix := !![a, -star b; b, star a]
  have hn : star a * a + star b * b = 1 := by
    have hrR : star r = r := Complex.conj_ofReal _
    have hrsq : r^2 = (t:ℂ) := by
      change (↑(Real.sqrt t) : ℂ)^2 = ↑t
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
    have hvsum : star (v 0)*v 0 + star (v 1)*v 1 = (t:ℂ) := by
      simp only [t, Complex.ofReal_add]
      rw [mul_comm (star (v 0)), mul_comm (star (v 1))]
      simp [Complex.mul_conj]
    dsimp only [a,b]
    rw [star_div₀, star_div₀, hrR, div_mul_div_comm, div_mul_div_comm, ← add_div,
      ← pow_two, hrsq, hvsum]
    exact div_self (by exact_mod_cast ht.ne')
  have hunit₀ : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm] <;>
      exact (show a * star a + b * star b = 1 by
        rw [mul_comm a (star a), mul_comm b (star b)]
        exact hn)
  have hunit : IsUnitary M :=
    ⟨Matrix.mem_unitaryGroup_iff'.mp hunit₀, Matrix.mem_unitaryGroup_iff.mp hunit₀⟩
  let u := ofFrame ⟨M,hunit⟩
  refine ⟨u, ?_⟩
  rw [coordinateRay, smul_mk_unaryRay, ← Projectivization.mk_rep x]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨r, ?_⟩
  rw [unaryLinear_apply]
  funext i
  have hfirst (j : Fin 2) : (matrix u).mulVec coordinateVector j = matrix u j 0 := by
    simp [coordinateVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change r * (matrix u).mulVec coordinateVector i = v i
  rw [hfirst]
  fin_cases i
  · change r * (v 0 / r) = v 0
    rw [mul_comm r, div_mul_cancel₀ _ hr]
  · change r * (v 1 / r) = v 1
    rw [mul_comm r, div_mul_cancel₀ _ hr]

/-- Finite subgroups of the original projective unary group have cyclic
stabilizers on its actual rays. -/
theorem unaryRay_stabilizer_isCyclic (L : Subgroup PU2) [Finite L] (x : UnaryRay) :
    IsCyclic (MulAction.stabilizer L x) := by
  obtain ⟨u, hu⟩ := ray_eq_coordinate_translate x
  let T := MulAction.stabilizer L x
  let f : T →* PU2 := (MulAut.conj (projectivize u)⁻¹).toMonoidHom.comp
    (L.subtype.comp T.subtype)
  have hf : Function.Injective f :=
    (MulAut.conj (projectivize u)⁻¹).injective.comp
      (Subtype.val_injective.comp Subtype.val_injective)
  let S := f.range
  let : Finite S := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : IsCyclic S := isCyclic_of_finite_in_coordinate_stabilizer S (by
    rintro _ ⟨g,rfl⟩
    have hg : (g.val : PU2) • x = x := g.property
    change ((projectivize u)⁻¹ * (g.val : PU2) * projectivize u) • coordinateRay = coordinateRay
    rw [mul_smul, mul_smul, ← hu, hg, hu, inv_smul_smul])
  exact isCyclic_of_injective (MonoidHom.ofInjective hf).toMonoidHom
    (MonoidHom.ofInjective hf).injective

end
end AdditiveDichotomyRebuild.NativeUnaryProjectiveRayAction
