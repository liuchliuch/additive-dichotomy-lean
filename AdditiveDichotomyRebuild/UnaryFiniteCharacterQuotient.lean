import AdditiveDichotomyRebuild.UnarySymmetryGroups

/-!
# The finite quotient of unary symmetries by exact symmetries

The native characters define a homomorphism from `H G` to a product
of copies of the sign group, one per gate. Its kernel is `KInH G`,
so the quotient embeds in this product and has at most
`2 ^ G.size` elements. In particular, finiteness of `K G` implies
finiteness of `H G`. The quotient bound holds for every library,
including empty libraries and those with zero-arity gates.
-/

namespace AdditiveDichotomyRebuild.UnaryFiniteCharacterQuotient

open GateSemantics UnarySymmetryGroups

noncomputable section

/-! ## The concrete two-element group of complex signs -/

/-- The actual subgroup {1,-1} of the complex unit group. -/
def signUnits : Subgroup ℂˣ where
  carrier := {z | z = 1 ∨ z = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro z w (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro z (rfl | rfl) <;> simp

theorem unit_neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have hc := congrArg (fun z : ℂˣ => (z : ℂ)) h
  norm_num at hc

/-- A finite encoding only; the group law remains complex multiplication. -/
def signBit (z : signUnits) : Bool := by
  classical
  exact if (z : ℂˣ) = 1 then false else true

theorem signBit_injective : Function.Injective signBit := by
  classical
  intro x y h
  by_cases hx : (x : ℂˣ) = 1
  · have hy : (y : ℂˣ) = 1 := by
      by_contra hy
      simpa [signBit, hx, hy] using h
    exact Subtype.ext (hx.trans hy.symm)
  · have hy : (y : ℂˣ) ≠ 1 := by
      intro hy
      simpa [signBit, hx, hy] using h
    have hx' : (x : ℂˣ) = -1 := x.property.resolve_left hx
    have hy' : (y : ℂˣ) = -1 := y.property.resolve_left hy
    exact Subtype.ext (hx'.trans hy'.symm)

theorem signBit_surjective : Function.Surjective signBit := by
  intro b
  cases b
  · exact ⟨⟨1, Or.inl rfl⟩, by simp [signBit]⟩
  · exact ⟨⟨-1, Or.inr rfl⟩, by simp [signBit, unit_neg_one_ne_one]⟩

def signEquivBool : signUnits ≃ Bool :=
  Equiv.ofBijective signBit ⟨signBit_injective, signBit_surjective⟩

instance signUnitsFintype : Fintype signUnits :=
  Fintype.ofInjective signBit signBit_injective

@[simp] theorem signUnits_card : Fintype.card signUnits = 2 := by
  simpa using Fintype.card_congr signEquivBool

/-- The finite sign group with exactly one coordinate per native gate. -/
abbrev SignVector (G : GateLibrary) := Fin G.size → signUnits

@[simp] theorem signVector_card (G : GateLibrary) :
    Fintype.card (SignVector G) = 2 ^ G.size := by
  simp [SignVector, Fintype.card_fun]

/-! ## Restrict the already constructed native characters -/

/-- The restriction uses the proved native sign theorem. There is no
character or sign hypothesis in the arguments of this construction. -/
def nativeSignHom (G : GateLibrary) (g : Fin G.size) : H G →* signUnits where
  toFun q := ⟨nativeCharacterHom G g q, by
    rcases nativeCharacterHom_sign G g q with h | h
    · left
      apply Units.ext
      exact h
    · right
      apply Units.ext
      exact h⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (nativeCharacterHom G g)
  map_mul' q p := by
    apply Subtype.ext
    exact map_mul (nativeCharacterHom G g) q p

@[simp] theorem nativeSignHom_coe (G : GateLibrary) (g : Fin G.size) (q : H G) :
    (nativeSignHom G g q : ℂˣ) = nativeCharacterHom G g q := rfl

/-- The simultaneous character homomorphism on the actual unary group H. -/
def nativeSignVectorHom (G : GateLibrary) : H G →* SignVector G where
  toFun q g := nativeSignHom G g q
  map_one' := by
    funext g
    exact map_one (nativeSignHom G g)
  map_mul' q p := by
    funext g
    exact map_mul (nativeSignHom G g) q p

@[simp] theorem nativeSignVectorHom_apply (G : GateLibrary) (q : H G)
    (g : Fin G.size) : nativeSignVectorHom G q g = nativeSignHom G g q := rfl

/-- The simultaneous sign map has kernel `KInH G`, the common
kernel of the native characters. -/
theorem nativeSignVectorHom_ker (G : GateLibrary) :
    (nativeSignVectorHom G).ker = KInH G := by
  rw [KInH_eq_iInf_ker]
  ext q
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
  constructor
  · intro h g
    exact congrArg (fun z : signUnits => (z : ℂˣ)) (congrFun h g)
  · intro h
    funext g
    apply Subtype.ext
    exact h g

/-! ## The actual quotient embeds into the finite sign group -/

/-- K is taken as a normal subgroup of H, not of all of PU(2). -/
abbrev UnaryCharacterQuotient (G : GateLibrary) := H G ⧸ KInH G

/-- The homomorphism from the manuscript's literal H/K into {1,-1}^|G|. -/
def quotientSignHom (G : GateLibrary) : UnaryCharacterQuotient G →* SignVector G :=
  QuotientGroup.lift (KInH G) (nativeSignVectorHom G)
    (nativeSignVectorHom_ker G).symm.le

@[simp] theorem quotientSignHom_mk (G : GateLibrary) (q : H G) :
    quotientSignHom G (QuotientGroup.mk q) = nativeSignVectorHom G q :=
  QuotientGroup.lift_mk (KInH G) (nativeSignVectorHom_ker G).symm.le q

theorem quotientSignHom_injective (G : GateLibrary) :
    Function.Injective (quotientSignHom G) := by
  exact (QuotientGroup.injective_lift_iff (KInH G) (nativeSignVectorHom G)
    (nativeSignVectorHom_ker G).symm.le).mpr (nativeSignVectorHom_ker G).symm

/-- The same injective group homomorphism packaged as a type embedding. -/
def quotientSignEmbedding (G : GateLibrary) : UnaryCharacterQuotient G ↪ SignVector G where
  toFun := quotientSignHom G
  inj' := quotientSignHom_injective G

instance unaryCharacterQuotientFintype (G : GateLibrary) :
    Fintype (UnaryCharacterQuotient G) :=
  Fintype.ofInjective (quotientSignHom G) (quotientSignHom_injective G)

/-- Unconditional finiteness of H/K, independent of finiteness of H or K. -/
theorem unaryCharacterQuotient_finite (G : GateLibrary) :
    Finite (UnaryCharacterQuotient G) := inferInstance

/-- The explicit manuscript bound, also valid when G.size = 0. -/
theorem unaryCharacterQuotient_card_le (G : GateLibrary) :
    Fintype.card (UnaryCharacterQuotient G) ≤ 2 ^ G.size := by
  calc
    Fintype.card (UnaryCharacterQuotient G) ≤ Fintype.card (SignVector G) :=
      Fintype.card_le_of_injective (quotientSignHom G) (quotientSignHom_injective G)
    _ = 2 ^ G.size := signVector_card G

theorem unaryCharacterQuotient_natCard_le (G : GateLibrary) :
    Nat.card (UnaryCharacterQuotient G) ≤ 2 ^ G.size := by
  simpa only [Nat.card_eq_fintype_card] using unaryCharacterQuotient_card_le G

/-! ## Finiteness of H remains conditional on finiteness of the actual K -/

/-- K inside H and K inside PU(2) have the same elements. The inverse uses
the established inclusion K ≤ H; neither finiteness nor a new normality
hypothesis is supplied. -/
def KInHEquivK (G : GateLibrary) : KInH G ≃* K G where
  toFun q := ⟨q.val.val, q.property⟩
  invFun q := ⟨⟨q.val, K_le_H G q.property⟩, q.property⟩
  left_inv q := rfl
  right_inv q := rfl
  map_mul' q p := rfl

theorem KInH_finite_of_K_finite (G : GateLibrary) (hK : Finite (K G)) :
    Finite (KInH G) := by
  letI : Finite (K G) := hK
  exact Finite.of_injective (KInHEquivK G) (KInHEquivK G).injective

/-- Finiteness of K implies finiteness of H by the finite-extension argument. -/
theorem H_finite_of_K_finite (G : GateLibrary) (hK : Finite (K G)) :
    Finite (H G) := by
  letI : Finite (KInH G) := KInH_finite_of_K_finite G hK
  exact Finite.of_subgroup_quotient (KInH G)

/-! ## Empty libraries and zero-arity native coordinates -/

/-- The empty product has one element, so the actual quotient is trivial.
This does not assert that its numerator or denominator is finite. -/
theorem unaryCharacterQuotient_subsingleton_of_size_zero (G : GateLibrary)
    (hG : G.size = 0) : Subsingleton (UnaryCharacterQuotient G) := by
  constructor
  intro q p
  apply quotientSignHom_injective G
  funext g
  have hg := g.isLt
  omega

theorem unaryCharacterQuotient_card_of_size_zero (G : GateLibrary)
    (hG : G.size = 0) : Fintype.card (UnaryCharacterQuotient G) = 1 := by
  have hle := unaryCharacterQuotient_card_le G
  rw [hG, pow_zero] at hle
  have hpos : 0 < Fintype.card (UnaryCharacterQuotient G) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  omega

/-- A zero-arity gate contributes only the identity sign, even after descent
to H/K. No positive-arity premise is hidden in the finite-product argument. -/
theorem quotientSignHom_eq_one_of_zero_arity (G : GateLibrary)
    (g : Fin G.size) (hg : G.arity g = 0) (q : UnaryCharacterQuotient G) :
    quotientSignHom G q g = 1 := by
  refine Quotient.inductionOn q ?_
  intro a
  rw [quotientSignHom_mk]
  apply Subtype.ext
  exact nativeCharacterHom_eq_one_of_zero_arity G g hg a

theorem unaryCharacterQuotient_subsingleton_of_all_zero_arity (G : GateLibrary)
    (hG : ∀ g, G.arity g = 0) : Subsingleton (UnaryCharacterQuotient G) := by
  constructor
  intro q p
  apply quotientSignHom_injective G
  funext g
  rw [quotientSignHom_eq_one_of_zero_arity G g (hG g) q,
    quotientSignHom_eq_one_of_zero_arity G g (hG g) p]

end

end AdditiveDichotomyRebuild.UnaryFiniteCharacterQuotient
