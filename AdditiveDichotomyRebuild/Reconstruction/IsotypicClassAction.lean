import AdditiveDichotomyRebuild.Reconstruction.IsotypicConjugation

/-! For a normal subgroup `H` of `G`, translation of simple `H`-submodules
induces an action of `G` on their equivariant isomorphism classes. -/
namespace AdditiveDichotomyRebuild.IsotypicClassAction
open NormalInvariantTransport IsotypicActualClasses IsotypicConstituentBridge
open IsotypicConjugation
variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
variable (ρ : G →* (V ≃ₗ[K] V)) (H : Subgroup G)
variable (hn : ∀ g h : G, h ∈ H → g * h * g⁻¹ ∈ H)

abbrev ActualClass := Class (fun P : Constituent ρ H => P.val)
  (fun P => restrictedEnd ρ H P)

def classOf (P : Constituent ρ H) : ActualClass ρ H :=
  label (fun Q : Constituent ρ H => Q.val) (fun Q => restrictedEnd ρ H Q) P

def classMap (g : G) : ActualClass ρ H → ActualClass ρ H :=
  Quotient.map (fun P => translated ρ H hn P g)
    (fun P Q h => conjugation_preserves_iso ρ H hn P Q g h)

@[simp] theorem classMap_classOf (g : G) (P : Constituent ρ H) :
    classMap ρ H hn g (classOf ρ H P) =
      classOf ρ H (translated ρ H hn P g) := rfl

theorem translated_one (P : Constituent ρ H) :
    translated ρ H hn P 1 = P := by
  apply Subtype.ext
  exact translate_one ρ P.val

theorem translated_mul (g k : G) (P : Constituent ρ H) :
    translated ρ H hn P (g * k) =
      translated ρ H hn (translated ρ H hn P k) g := by
  apply Subtype.ext
  exact translate_mul ρ g k P.val

@[simp] theorem classMap_one (c : ActualClass ρ H) :
    classMap ρ H hn 1 c = c := by
  refine Quotient.inductionOn c ?_
  intro P
  change classOf ρ H (translated ρ H hn P 1) = classOf ρ H P
  rw [translated_one]

theorem classMap_mul (g k : G) (c : ActualClass ρ H) :
    classMap ρ H hn (g * k) c =
      classMap ρ H hn g (classMap ρ H hn k c) := by
  refine Quotient.inductionOn c ?_
  intro P
  change classOf ρ H (translated ρ H hn P (g * k)) =
    classOf ρ H (translated ρ H hn (translated ρ H hn P k) g)
  rw [translated_mul]

/-- Actual class permutations, with the inverse derived from the action law. -/
def classEquiv (g : G) : ActualClass ρ H ≃ ActualClass ρ H where
  toFun := classMap ρ H hn g
  invFun := classMap ρ H hn g⁻¹
  left_inv c := by rw [← classMap_mul]; simp
  right_inv c := by rw [← classMap_mul]; simp

end AdditiveDichotomyRebuild.IsotypicClassAction
