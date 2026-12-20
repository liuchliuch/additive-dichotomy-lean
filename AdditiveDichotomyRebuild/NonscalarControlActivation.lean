import AdditiveDichotomyRebuild.HomogeneousPowerActivationEquatorial
import AdditiveDichotomyRebuild.SeededControlCalculus
import AdditiveDichotomyRebuild.ComputationalAxisRecipes

/-! Every actual nonscalar Hermitian control in a nonmonomial native library
has a finite shared recipe ending at a nonscalar unary control or hopping. -/
namespace AdditiveDichotomyRebuild.NonscalarControlActivation
open GateSemantics ComputationalSlicing GlobalCommonDiagonal
open HomogeneousPowerActivation TransverseControlReduction
noncomputable section

/-- Passing from Bit to Bits 1 is an actual one-wire coordinate equivalence. -/
theorem unaryQubitMatrix_hermitian {P : UnaryMatrix} (hP : P.conjTranspose=P) :
    (unaryQubitMatrix P).conjTranspose=unaryQubitMatrix P := by
  change (P.submatrix (fun x : Bits 1 => x 0) (fun x : Bits 1 => x 0)).conjTranspose = _
  rw [Matrix.conjTranspose_submatrix,hP]
  rfl

theorem unaryQubitMatrix_nonscalar {P : UnaryMatrix} (hP : ¬ IsScalar P) :
    ¬ IsScalar (unaryQubitMatrix P) := by
  rintro ⟨c,hc⟩
  apply hP
  refine ⟨c, ?_⟩
  ext b d
  have he := congrArg (fun M : QubitMatrix 1 => M (fun _ => b) (fun _ => d)) hc
  simpa [unaryQubitMatrix,Matrix.one_apply,funext_iff] using he

/-- The supplied initial control is substituted at every leaf of the finite
recipe, retaining every actual ordered placement and complete endpoint. -/
theorem unaryOrHopping_bind {G : GateLibrary} {s t : ℕ}
    {S : QubitMatrix s} {T : QubitMatrix t} (rT : SeededControlRecipe G S T)
    (h : SeededUnaryOrHopping G T) : SeededUnaryOrHopping G S := by
  rcases h with ⟨A,hA,hn,⟨rA⟩⟩ | hD
  · exact Or.inl ⟨A,hA,hn,⟨SeededControlRecipe.bind rT rA⟩⟩
  · exact Or.inr ⟨SeededControlRecipe.bind rT hD.some⟩

/-- The dimension lower bound is consumed internally; no external
reindexing, transverse-classification or homogeneous-power witness is needed. -/
theorem transverse_control_activation {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (hnonmono : ¬ SatisfiesMonomialCondition G) (hn : 2 ≤ n)
    {A : QubitMatrix n} (hT : IsTransverse A) (hH : A.conjTranspose=A) (hA : A≠0)
    (rA : SeededControlRecipe G S A) : SeededUnaryOrHopping G S := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have he : n=k+2 := by omega
  clear hk
  subst n
  rcases transverse_alternatives hT hH hA with ⟨c,P,hc,hP,he⟩ | hD
  · have he' : A=(c:ℂ) • tensorPower P (k+2) := he
    have rP : SeededControlRecipe G S (tensorPower P (k+2)) :=
      (rA.scale c⁻¹).cast (by
        rw [he',smul_smul,Complex.ofReal_inv,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc),one_smul])
    exact unaryOrHopping_bind rP
      (homogeneous_equatorial_power_activation G (by omega) P hP hnonmono)
  · exact Or.inr ⟨rA.ofTransverse hD⟩

/-- The complete nonscalar-control matrix step of the infinite branch.
Computational slicing, every nonzero support choice, transverse reduction and
power activation are derived, and all outputs use the original seed S. -/
theorem nonscalar_control_activation {G : GateLibrary} {s n : ℕ} {S : QubitMatrix s}
    (hnonmono : ¬ SatisfiesMonomialCondition G) {A : QubitMatrix n}
    (hH : A.conjTranspose=A) (hA : ¬ IsScalar A)
    (rA : SeededControlRecipe G S A) : SeededUnaryOrHopping G S := by
  rcases computational_slicing hH hA with ⟨i,z,hn,hh,_heq⟩ | ⟨c,t,z,ht,hne,hh,htrans⟩
  · exact Or.inl ⟨unaryQubitMatrix (unarySlice A i z), unaryQubitMatrix_hermitian hh,
      unaryQubitMatrix_nonscalar hn, ⟨ComputationalAxisControl.recipe_unarySlice rA i z⟩⟩
  · have rB := (rA.sub (SeededControlRecipe.scale c (SeededControlRecipe.identity n))).compress t z
    exact transverse_control_activation hnonmono ht htrans hh hne rB

/-- In particular the original nonscalar Hermitian matrix may itself be the
initial seed; no availability or construction premise then remains. -/
theorem nonscalar_seed_activation (G : GateLibrary) (hnonmono : ¬ SatisfiesMonomialCondition G)
    {n : ℕ} (A : QubitMatrix n) (hH : A.conjTranspose=A) (hA : ¬ IsScalar A) :
    SeededUnaryOrHopping G A :=
  nonscalar_control_activation hnonmono hH hA SeededControlRecipe.seed

end
end AdditiveDichotomyRebuild.NonscalarControlActivation
