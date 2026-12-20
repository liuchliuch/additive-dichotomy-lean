import AdditiveDichotomyRebuild.NativeDihedralCharacterSums
import AdditiveDichotomyRebuild.NativeDihedralGaugeDescent

/-! The two odd scalar characters of the literal special-unitary
dihedral lift, and their phases on a given product-ray stabilizer. -/
namespace AdditiveDichotomyRebuild.NativeProductRayDihedral

open GateSemantics FiniteCharacterAsymptotics FiniteCharacterMultiplicity
open NativeDihedralSocleExtraction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {L : Subgroup U2}

private theorem matrix_pow (a : L) (n : ℕ) :
    matrix (a ^ n).val = matrix a.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Subgroup.coe_mul, matrix_mul, ih, pow_succ]

private theorem square_trace_det (A : UnaryMatrix) :
    A ^ 2 = Matrix.trace A • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

theorem dihedral_q_eq_one_iff (e : projectiveImage L ≃* D3Perm) (a : L) :
    dihedralGaugeMap e a = 1 ↔ a ∈ scalarKernel L := by
  change e ((projectiveMap L).rangeRestrict a) = 1 ↔ projectiveMap L a = 1
  rw [map_eq_one_iff _ e.injective]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem dihedral_q_pow_eq_one_iff (e : projectiveImage L ≃* D3Perm) (a : L) (n : ℕ) :
    dihedralGaugeMap e a ^ n = 1 ↔ projectiveMap L a ^ n = 1 := by
  rw [← (dihedralGaugeMap e).map_pow, dihedral_q_eq_one_iff]
  change projectiveMap L (a ^ n) = 1 ↔ _
  rw [map_pow]

private theorem perm_rot_mul : ∀ x y : D3Perm, x^3=1 → y^3=1 → (x*y)^3=1 := by decide
private theorem perm_rot_inv : ∀ x : D3Perm, x^3=1 → (x⁻¹)^3=1 := by decide
theorem perm_dihedral_reflection : ∀ x : D3Perm, x^3≠1 → x^2=1 := by decide
private theorem perm_rot_exists : ∃ x : D3Perm, x≠1 ∧ x^3=1 := by decide
private theorem perm_ref_exists : ∃ x : D3Perm, x^3≠1 := by decide
private theorem perm_rot_generator :
    ∀ x y : D3Perm, x≠1 → x^3=1 → y^3=1 → y=1 ∨ y=x ∨ y=x^2 := by decide
private theorem perm_flip :
    ∀ x t : D3Perm, t^3≠1 → ((x*t)^3=1 ↔ x^3≠1) := by decide

/-- The rotations in the actual finite lift, including the scalar fibre. -/
def rotations (e : projectiveImage L ≃* D3Perm) : Subgroup L where
  carrier := {a | dihedralGaugeMap e a ^ 3 = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change dihedralGaugeMap e (a*b)^3=1
    rw [map_mul]
    exact perm_rot_mul _ _ ha hb
  inv_mem' := fun {a} ha => by
    change dihedralGaugeMap e a⁻¹ ^ 3=1
    rw [map_inv]
    exact perm_rot_inv _ ha

theorem rotation_cube_scalar (e : projectiveImage L ≃* D3Perm) {a : L}
    (ha : a ∈ rotations e) : a ^ 3 ∈ scalarKernel L := by
  apply (dihedral_q_eq_one_iff e _).mp
  rw [map_pow]
  exact ha

private theorem scalar_commutes {a : L} (ha : a ∈ scalarKernel L) (b : L) :
    Commute a b := by
  change a*b = b*a
  exact Subtype.ext (scalar_commute ((mem_scalarKernel_iff L a).mp ha) b.val)

private theorem rotations_commute (e : projectiveImage L ≃* D3Perm)
    (a b : rotations e) : Commute (a.val : L) b.val := by
  let q := dihedralGaugeMap e
  have hq : Function.Surjective q := e.surjective.comp (projectiveMap L).rangeRestrict_surjective
  obtain ⟨p,hp,hp₃⟩ := perm_rot_exists
  obtain ⟨g,hg⟩ := hq p
  have hpow (x : rotations e) : ∃ n : ℕ, q x.val = q (g^n) := by
    have hx : (q x.val)^3 = 1 := x.property
    rcases perm_rot_generator p (q x.val) hp hp₃ hx with h | h | h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa [hg] using h⟩
    · exact ⟨2,by rwa [map_pow,hg]⟩
  have hdecomp (x : rotations e) : ∃ n : ℕ, ∃ c : L, c ∈ scalarKernel L ∧ x.val = c*g^n := by
    obtain ⟨n,hn⟩ := hpow x
    refine ⟨n,x.val*(g^n)⁻¹,(dihedral_q_eq_one_iff e _).mp ?_,by simp⟩
    change q (x.val*(g^n)⁻¹) = 1
    rw [map_mul,map_inv,hn,mul_inv_cancel]
  obtain ⟨m,c,hc,ha⟩ := hdecomp a
  obtain ⟨n,d,hd,hb⟩ := hdecomp b
  rw [ha,hb]
  exact ((scalar_commutes hc d).mul_right (scalar_commutes hc (g^n))).mul_left
    (((scalar_commutes hd (g^m)).symm).mul_right ((Commute.refl g).pow_pow m n))

private def scalarUnits : scalarKernel L →* ℂˣ where
  toFun a := Units.mk0 (scalarCoefficient a.val) (by
    intro h
    simpa [h] using scalar_star_mul a.property)
  map_one' := by apply Units.ext; simp [scalarCoefficient]
  map_mul' a b := by
    apply Units.ext
    have h := congrArg (fun M : UnaryMatrix => M 0 0) (show
      matrix (a.val*b.val).val = (scalarCoefficient a.val * scalarCoefficient b.val) • 1 by
        rw [Subgroup.coe_mul,matrix_mul,scalar_matrix a.property,scalar_matrix b.property,
          smul_mul_smul,one_mul])
    simpa [scalarCoefficient] using h

private def rotationCharacter (e : projectiveImage L ≃* D3Perm) : rotations e →* ℂˣ :=
  scalarUnits.comp
    { toFun := fun a => ⟨a.val^3,rotation_cube_scalar e a.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := by
        apply Subtype.ext
        change (a.val * b.val)^3 = a.val^3 * b.val^3
        exact (rotations_commute e a b).mul_pow 3 }

private theorem rotationCharacter_conj (e : projectiveImage L ≃* D3Perm)
    (t : L) (a : rotations e) (h : t*a.val*t⁻¹ ∈ rotations e) :
    rotationCharacter e ⟨t*a.val*t⁻¹,h⟩ = rotationCharacter e a := by
  have hc := scalar_commutes (rotation_cube_scalar e a.property) t
  have hpow : (t*a.val*t⁻¹)^3 = t*a.val^3*t⁻¹ := by
    simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj t) a.val 3).symm
  have hEq : (t*a.val*t⁻¹)^3 = a.val^3 := by
    rw [hpow,← hc.eq,mul_assoc,mul_inv_cancel,mul_one]
  exact congrArg scalarUnits (Subtype.ext hEq)

theorem reflection_square_matrix (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {t : L}
    (ht : t ∉ rotations e) :
    matrix (t^2).val = -(1 : UnaryMatrix) := by
  have ht₂ := (dihedral_q_pow_eq_one_iff e t 2).mp (perm_dihedral_reflection _ ht)
  have hnt : projectiveMap L t ≠ 1 := fun h => ht (by
    change dihedralGaugeMap e t ^ 3 = 1
    rw [(dihedral_q_eq_one_iff e t).mpr h,one_pow])
  have hz := physical_character_of_projective_two hdet t (n:=1) (by decide) hnt ht₂
  rw [physicalRepresentation_character,pow_one] at hz
  rw [matrix_pow,square_trace_det,hz,hdet,zero_smul,one_smul,zero_sub]

/-- Each square root of minus one gives an odd lift character.
The two choices agree on rotation cubes and differ at the chosen reflection. -/
theorem exists_odd_dihedral_character (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1)
    (t : L) (ht : t ∉ rotations e) (ξ : ℂˣ) (hξ : (ξ:ℂ)^2 = -1) :
    ∃ χ : L →* ℂˣ, (∀ a : L, a ∈ rotations e → (χ a : ℂ) = scalarCoefficient (a^3)) ∧
      χ t = ξ := by
  classical
  let R := rotations e
  let q := dihedralGaugeMap e
  let α := rotationCharacter e
  have htinv : t⁻¹ ∉ R := fun h => ht (by simpa using R.inv_mem h)
  have hflip (x : L) : x*t ∈ R ↔ x ∉ R := by
    change q (x*t)^3 = 1 ↔ q x^3 ≠ 1
    rw [map_mul]
    exact perm_flip _ _ ht
  have hflip' (x : L) : x*t⁻¹ ∈ R ↔ x ∉ R := by
    change q (x*t⁻¹)^3 = 1 ↔ q x^3 ≠ 1
    rw [map_mul]
    exact perm_flip _ _ htinv
  have ht2 : t^2 ∈ R := by
    change q (t^2)^3 = 1
    rw [map_pow,perm_dihedral_reflection _ ht,one_pow]
  let u : R := ⟨t^2,ht2⟩
  have hu : α u = ξ^2 := by
    apply Units.ext
    change scalarCoefficient ((t^2)^3) = (ξ:ℂ)^2
    rw [hξ]
    unfold scalarCoefficient
    rw [matrix_pow,reflection_square_matrix e hdet ht]
    norm_num [neg_pow]
  let c (r : R) : R :=
    ⟨t*r.val*t⁻¹,by
      change q (t*r.val*t⁻¹)^3=1
      rw [show q (t*r.val*t⁻¹) = MulAut.conj (q t) (q r.val) by simp [MulAut.conj_apply],
        ← map_pow,show q r.val ^ 3=1 from r.property,map_one]⟩
  have hc (r : R) : α (c r) = α r := rotationCharacter_conj e t r _
  let f (x : L) : ℂˣ := if h : x ∈ R then α ⟨x,h⟩ else α ⟨x*t⁻¹,(hflip' x).mpr h⟩ * ξ
  have hR (r : R) : f r.val = α r := dif_pos r.property
  have hRt (r : R) : f (r.val*t) = α r * ξ := by
    unfold f
    rw [dif_neg (fun h => (hflip r.val).mp h r.property)]
    congr 1
    apply congrArg α
    exact Subtype.ext (by simp)
  have hmult (a b : L) : f (a*b) = f a*f b := by
    have hform (a : L) : (∃ r : R, a = r.val) ∨ ∃ r : R, a = r.val*t := by
      by_cases ha : a ∈ R
      · exact Or.inl ⟨⟨a,ha⟩,rfl⟩
      · exact Or.inr ⟨⟨a*t⁻¹,(hflip' a).mpr ha⟩,by simp⟩
    rcases hform a with ⟨r,rfl⟩ | ⟨r,rfl⟩ <;>
      rcases hform b with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · change f (r*s).val = _
      rw [hR,hR,hR,map_mul]
    · rw [← mul_assoc]
      change f ((r*s).val*t) = _
      rw [hRt,hR,hRt,map_mul,mul_assoc]
    · rw [show r.val*t*s.val = (r*c s).val*t by change _ = (r.val*(t*s.val*t⁻¹))*t; group]
      rw [hRt,hRt,hR,map_mul,hc]
      ac_rfl
    · rw [show r.val*t*(s.val*t) = (r*c s*u).val by
        change _ = (r.val*(t*s.val*t⁻¹))*t^2
        group]
      rw [hR,hRt,hRt,map_mul,map_mul,hc,hu,pow_two]
      ac_rfl
  let χ : L →* ℂˣ :=
    { toFun := f
      map_one' := by change f (1:R).val = 1; rw [hR,map_one]
      map_mul' := hmult }
  refine ⟨χ,fun a ha => ?_,?_⟩
  · change (f a : ℂ) = _
    rw [hR ⟨a,ha⟩]
    rfl
  · change f t = ξ
    simpa using hRt (1:R)

-- The two choices are distinguished on any fixed reflection lift.
theorem exists_two_odd_dihedral_characters (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) (t : L) (ht : t ∉ rotations e) :
    ∃ χplus χminus : L →* ℂˣ,
      (∀ a : L, a ∈ rotations e →
        (χplus a : ℂ) = scalarCoefficient (a^3) ∧ (χminus a : ℂ) = scalarCoefficient (a^3)) ∧
      (χplus t : ℂ) = Complex.I ∧ (χminus t : ℂ) = -Complex.I := by
  let ξplus := Units.mk0 Complex.I Complex.I_ne_zero
  let ξminus := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  obtain ⟨χplus,hplus,htplus⟩ := exists_odd_dihedral_character e hdet t ht ξplus (by
    change Complex.I^2 = -1
    rw [pow_two,Complex.I_mul_I])
  obtain ⟨χminus,hminus,htminus⟩ := exists_odd_dihedral_character e hdet t ht ξminus (by
    change (-Complex.I)^2 = -1
    rw [pow_two,neg_mul_neg,Complex.I_mul_I])
  exact ⟨χplus,χminus,fun a ha => ⟨hplus a ha,hminus a ha⟩,
    congrArg Units.val htplus,congrArg Units.val htminus⟩

private theorem mulVec_scalar_pow {A : UnaryMatrix} {v : UnaryState} {c : ℂ}
    (h : A.mulVec v = c • v) (k : ℕ) : (A^k).mulVec v = c^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,ih,
        smul_smul,pow_succ,mul_comm]

theorem scalar_rotation_eigenphase (e : projectiveImage L ≃* D3Perm)
    {a : L} (ha : a ∈ rotations e) {v : UnaryState} (hv : v ≠ 0) {c : ℂ}
    (hc : (matrix a.val).mulVec v = c • v) :
    scalarCoefficient (a^3) = c^3 := by
  apply smul_left_injective ℂ hv
  calc
    scalarCoefficient (a^3) • v = (matrix (a^3).val).mulVec v := by
      rw [scalar_matrix (rotation_cube_scalar e ha),Matrix.smul_mulVec,Matrix.one_mulVec]
    _ = c^3 • v := by rw [matrix_pow,mulVec_scalar_pow hc]

/-- A ray selects one of the two odd characters. Every stabilizing
element then has the prescribed cube phase on the literal lift. -/
theorem exists_odd_dihedral_character_matching_ray (e : projectiveImage L ≃* D3Perm)
    (hdet : ∀ a : L, (matrix a.val).det = 1) {v : UnaryState} (hv : v ≠ 0) :
    ∃ χ : L →* ℂˣ,
      (∀ a : L, a ∈ rotations e → (χ a : ℂ) = scalarCoefficient (a^3)) ∧
      ∀ a : L, ∀ c : ℂ, (matrix a.val).mulVec v = c • v → (χ a : ℂ) = c^3 := by
  classical
  let R := rotations e
  let q := dihedralGaugeMap e
  by_cases hs : ∃ t : L, t ∉ R ∧ ∃ z : ℂ, (matrix t.val).mulVec v = z • v
  · obtain ⟨t,ht,z,hz⟩ := hs
    have hz2 : z^2 = -1 := by
      apply smul_left_injective ℂ hv
      have h := mulVec_scalar_pow hz 2
      rw [← matrix_pow,reflection_square_matrix e hdet ht,Matrix.neg_mulVec,Matrix.one_mulVec] at h
      simpa using h.symm
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz2
    let ξ := Units.mk0 (z^3) (pow_ne_zero _ hz0)
    have hξ : (ξ:ℂ)^2 = -1 := by
      change (z^3)^2 = -1
      rw [← pow_mul,show 3*2=2*3 by decide,pow_mul,hz2]
      norm_num
    obtain ⟨χ,hχ,hχt⟩ := exists_odd_dihedral_character e hdet t ht ξ hξ
    refine ⟨χ,hχ,fun a c hc => ?_⟩
    by_cases ha : a ∈ R
    · exact (hχ a ha).trans (scalar_rotation_eigenphase e ha hv hc)
    have hrt : a*t⁻¹ ∈ R := by
      change q (a*t⁻¹)^3=1
      rw [map_mul]
      apply (perm_flip _ _ _).mpr ha
      exact fun h => ht (by simpa using R.inv_mem (show t⁻¹ ∈ R from h))
    have hti : (matrix (t⁻¹).val).mulVec v = z⁻¹ • v := by
      have h := congrArg (fun x : UnaryState => (matrix (t⁻¹).val).mulVec x) hz
      rw [Matrix.mulVec_mulVec,← matrix_mul,← Subgroup.coe_mul,inv_mul_cancel,
        Subgroup.coe_one,matrix_one,Matrix.one_mulVec,Matrix.mulVec_smul] at h
      have hh := congrArg (fun x : UnaryState => z⁻¹ • x) h
      rw [smul_smul,inv_mul_cancel₀ hz0,one_smul] at hh
      exact hh.symm
    have hact : (matrix (a*t⁻¹).val).mulVec v = (z⁻¹*c) • v := by
      rw [Subgroup.coe_mul,matrix_mul,← Matrix.mulVec_mulVec,hti,Matrix.mulVec_smul,hc,smul_smul]
    have hχr := (hχ _ hrt).trans (scalar_rotation_eigenphase e hrt hv hact)
    have h := congrArg (fun x : ℂ => x * z^3) hχr
    rw [map_mul,map_inv,hχt,Units.val_mul,Units.val_inv_eq_inv_val] at h
    change ((χ a : ℂ) * (z^3)⁻¹) * z^3 = (z⁻¹*c)^3*z^3 at h
    rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz0),mul_one,mul_pow,inv_pow] at h
    rwa [mul_comm ((z^3)⁻¹),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz0),mul_one] at h
  · obtain ⟨p,hp⟩ := perm_ref_exists
    obtain ⟨t,ht⟩ := (e.surjective.comp (projectiveMap L).rangeRestrict_surjective) p
    have hqt : q t = p := ht
    have htR : t ∉ R := by
      change q t ^ 3 ≠ 1
      rw [hqt]
      exact hp
    let ξ := Units.mk0 Complex.I Complex.I_ne_zero
    obtain ⟨χ,hχ,_⟩ := exists_odd_dihedral_character e hdet t htR ξ (by
      change Complex.I^2 = -1
      rw [pow_two,Complex.I_mul_I])
    exact ⟨χ,hχ,fun a c hc => by
      have ha : a ∈ R := by by_contra h; exact hs ⟨a,h,c,hc⟩
      exact (hχ a ha).trans (scalar_rotation_eigenphase e ha hv hc)⟩

end
end AdditiveDichotomyRebuild.NativeProductRayDihedral
