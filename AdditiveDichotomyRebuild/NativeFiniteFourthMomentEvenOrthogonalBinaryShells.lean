import AdditiveDichotomyRebuild.NativeFiniteFourthMomentEvenOrthogonalBinaryPairOrbit

/-! Removing one hyperbolic pair gives the exact recursive count
of both binary quadratic levels. -/
namespace AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple

open CFSG.ClassicalGroups.Orthogonal QuadraticMap Module

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K T : Type} [Field K] [Finite K] [CharP K 2]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T] {Q : QuadraticForm K T}

private theorem hypPair_value (P : HypPair Q) (a b : K) (z : P.perp) :
    Q (a • P.e + b • P.f + (z : T)) = a*b+Q (z : T) := by
  obtain ⟨h₁,h₂⟩ := HypPair.mem_perp.mp z.property
  rw [QuadraticMap.map_add Q,QuadraticMap.map_add Q,QuadraticMap.map_smul,QuadraticMap.map_smul,
    P.Q_e,P.Q_f,polar_smul_left_eq,polar_smul_right_eq,P.polar_ef,polar_add_left,
    polar_smul_left_eq,polar_smul_left_eq,h₁,h₂]
  simp

private theorem hypPair_coords_injective (P : HypPair Q) :
    Function.Injective (fun p : K × K × P.perp => p.1 • P.e + p.2.1 • P.f + (p.2.2 : T)) := by
  rintro ⟨a,b,z⟩ ⟨c,d,w⟩ h
  obtain ⟨h₁,h₂⟩ := HypPair.mem_perp.mp z.property
  obtain ⟨h₃,h₄⟩ := HypPair.mem_perp.mp w.property
  change a • P.e + b • P.f + (z : T) = c • P.e + d • P.f + (w : T) at h
  have ha := congrArg (polar Q P.f) h
  simp only [polar_add_right,polar_smul_right_eq,P.polar_fe,P.polar_ff,h₂,h₄,
    mul_one,mul_zero,add_zero] at ha
  have hb := congrArg (polar Q P.e) h
  simp only [polar_add_right,polar_smul_right_eq,P.polar_ee,P.polar_ef,h₁,h₃,
    mul_one,mul_zero,add_zero,zero_add] at hb
  subst c
  subst d
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (add_left_cancel h)))

private def binaryLevelCoords (hK : Nat.card K = 2) (P : HypPair Q) (r : K) :
    P.perp ⊕ (K × {z : P.perp // Q (z : T) = r}) ≃ {x : T // Q x = r} := by
  let f : P.perp ⊕ (K × {z : P.perp // Q (z : T) = r}) → {x : T // Q x = r}
    | Sum.inl z => ⟨(r-Q (z : T)) • P.e + P.f + (z : T),by
        simpa only [one_smul,mul_one,sub_add_cancel] using hypPair_value P (r-Q (z : T)) 1 z⟩
    | Sum.inr ⟨a,z⟩ => ⟨a • P.e + (z.val : T),by
        simpa only [zero_smul,add_zero,mul_zero,zero_add,z.property] using hypPair_value P a 0 z.val⟩
  have hInjective : Function.Injective f := by
    intro u v h
    have he := congrArg Subtype.val h
    cases u with
    | inl z =>
      cases v with
      | inl w =>
        have h' : (r-Q (z:T), (1:K), z) = (r-Q (w:T), (1:K), w) :=
          hypPair_coords_injective P (by simpa only [one_smul] using he)
        exact congrArg Sum.inl (congrArg (fun p => p.2.2) h')
      | inr v =>
        obtain ⟨a,w⟩ := v
        have h' : (r-Q (z:T), (1:K), z) = (a, (0:K), w.val) :=
          hypPair_coords_injective P (by simpa only [one_smul,zero_smul,add_zero] using he)
        exact (one_ne_zero (congrArg (fun p => p.2.1) h')).elim
    | inr u =>
      obtain ⟨a,z⟩ := u
      cases v with
      | inl w =>
        have h' : (a, (0:K), z.val) = (r-Q (w:T), (1:K), w) :=
          hypPair_coords_injective P (by simpa only [one_smul,zero_smul,add_zero] using he)
        exact (zero_ne_one (congrArg (fun p => p.2.1) h')).elim
      | inr v =>
        obtain ⟨b,w⟩ := v
        have h' : (a, (0:K), z.val) = (b, (0:K), w.val) :=
          hypPair_coords_injective P (by simpa only [zero_smul,add_zero] using he)
        have hab : a = b := congrArg (fun p : K × K × P.perp => p.1) h'
        have hzw : z.val = w.val := congrArg (fun p : K × K × P.perp => p.2.2) h'
        exact congrArg Sum.inr (Prod.ext hab (Subtype.ext hzw))
  refine Equiv.ofBijective f ⟨hInjective,?_⟩
  intro x
  let a := polar Q x.val P.f
  let b := polar Q x.val P.e
  let z : P.perp := ⟨P.proj x.val,P.proj_mem_perp x.val⟩
  have hx : x.val = a • P.e + b • P.f + (z : T) := P.eq_add_proj _
  have hr : a*b+Q (z:T) = r := (hypPair_value P a b z).symm.trans (hx ▸ x.property)
  by_cases hb : b = 0
  · have hz : Q (z:T) = r := by simpa only [hb,mul_zero,zero_add] using hr
    refine ⟨Sum.inr (a,⟨z,hz⟩),Subtype.ext ?_⟩
    simpa only [hb,zero_smul,add_zero] using hx.symm
  · obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hK
    have hb' : b = 1 := (hu b hb).trans (hu 1 one_ne_zero).symm
    have ha : a = r-Q (z:T) := by rw [hb',mul_one] at hr; exact eq_sub_of_add_eq hr
    refine ⟨Sum.inl z,Subtype.ext ?_⟩
    simpa only [hb',ha,one_smul] using hx.symm

/-- The slice with nonzero first polar coordinate contributes one tail.
The zero-coordinate slice contributes two copies of the tail level. -/
theorem binary_quadratic_level_card_recurrence (hK : Nat.card K = 2)
    (P : HypPair Q) (r : K) :
    Nat.card {x : T // Q x = r} =
      Nat.card P.perp + 2*Nat.card {z : P.perp // Q.restrict P.perp z = r} := by
  letI : Finite T := Module.finite_of_finite K
  change Nat.card {x : T // Q x = r} =
    Nat.card P.perp + 2*Nat.card {z : P.perp // Q (z : T) = r}
  rw [← Nat.card_congr (binaryLevelCoords hK P r),Nat.card_sum,Nat.card_prod,hK]

theorem binary_hypPair_tail_card (hK : Nat.card K = 2) (P : HypPair Q) :
    Nat.card T = 4*Nat.card P.perp := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := T),
    Module.natCard_eq_pow_finrank (K := K) (V := P.perp),hK,
    ← P.finrank_perp_add_two_of_polar,pow_add]
  norm_num [mul_comm]

/-- Four hyperbolic pairs force either binary level into a narrow
interval around half of the vectors, independently of the residual form. -/
theorem binary_quadratic_level_four_pair_bounds (hK : Nat.card K = 2)
    (P : HypPair Q) (L : HypPair (Q.restrict P.perp))
    (N : HypPair ((Q.restrict P.perp).restrict L.perp))
    (R : HypPair (K := K) (V := N.perp)
      (((Q.restrict P.perp).restrict L.perp).restrict N.perp)) (r : K) :
    15*Nat.card T ≤ 32*Nat.card {x : T // Q x = r} ∧
      32*Nat.card {x : T // Q x = r} ≤ 17*Nat.card T := by
  letI : Finite T := Module.finite_of_finite K
  have h₀ := binary_quadratic_level_card_recurrence hK P r
  have h₁ := binary_quadratic_level_card_recurrence hK L r
  have h₂ := binary_quadratic_level_card_recurrence hK N r
  have h₃ := binary_quadratic_level_card_recurrence hK R r
  have hT₀ := binary_hypPair_tail_card hK P
  have hT₁ := binary_hypPair_tail_card hK L
  have hT₂ := binary_hypPair_tail_card hK N
  have hT₃ := binary_hypPair_tail_card hK R
  have hRest := Nat.card_le_card_of_injective
    (fun z : {z : R.perp // (((Q.restrict P.perp).restrict L.perp).restrict N.perp).restrict R.perp z = r} =>
      z.val) Subtype.val_injective
  constructor <;> omega

end
end AdditiveDichotomyRebuild.NativeFiniteFourthMomentAlmostSimple
