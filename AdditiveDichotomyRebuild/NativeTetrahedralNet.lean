import AdditiveDichotomyRebuild.NativeTetrahedralCubic
import AdditiveDichotomyRebuild.NativeFiniteTowerCliffordAssemblyBlockIntersections
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! Intersections of the supported tetrahedral commutants are calculated
inside the same ambient algebra. Consequently, normalizing all blocks of
a fixed size also normalizes the algebra on every smaller support. -/
namespace AdditiveDichotomyRebuild.NativeTetrahedral

open GateSemantics
open NativeFiniteTowerCliffordAssemblyLocalAlgebras
open NativeFiniteTowerCliffordAssemblyBlockIntersections

noncomputable section
set_option backward.isDefEq.respectTransparency false

def localFixed {n : ℕ} (S : Finset (Fin n)) : Subalgebra ℂ (QubitMatrix n) :=
  localAlgebra S ⊓ fixedAlgebra n

theorem mem_localFixed {n : ℕ} (S : Finset (Fin n)) (A : QubitMatrix n) :
    A ∈ localFixed S ↔ A ∈ localSpace (S : Set (Fin n)) ∧ Fixed A :=
  Algebra.mem_inf

theorem localFixed_eq_iInf_blocksAbove {n k : ℕ} (L : Finset (Fin n))
    (hL : L.card ≤ k) (hk : k < n) :
    localFixed L = ⨅ J : BlocksAbove L k, localFixed J.val := by
  have hnonempty : Nonempty (BlocksAbove L k) := by
    classical
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ L := by
      by_contra h
      push Not at h
      have he : L = Finset.univ := Finset.eq_univ_of_forall h
      rw [he, Finset.card_univ, Fintype.card_fin] at hL
      omega
    obtain ⟨J, _⟩ := exists_block_avoiding L hL hk i hi
    exact ⟨J⟩
  ext A
  simp only [Algebra.mem_iInf, mem_localFixed, localSpace_eq_iInf_blocksAbove L hL hk,
    Submodule.mem_iInf]
  constructor
  · exact fun h J => ⟨h.1 J, h.2⟩
  · intro h
    obtain ⟨J⟩ := hnonempty
    exact ⟨fun K => (h K).1, (h J).2⟩

def Normalizes {n : ℕ} (C : (QubitMatrix n)ˣ)
    (A : Subalgebra ℂ (QubitMatrix n)) : Prop :=
  ∀ M : QubitMatrix n, M ∈ A ↔ (C : QubitMatrix n) * M * (↑C⁻¹ : QubitMatrix n) ∈ A

theorem normalizes_localFixed {n k : ℕ} (C : (QubitMatrix n)ˣ) (hk : k < n)
    (hblocks : ∀ J : Finset (Fin n), J.card = k → Normalizes C (localFixed J))
    (L : Finset (Fin n)) (hL : L.card ≤ k) : Normalizes C (localFixed L) := by
  rw [localFixed_eq_iInf_blocksAbove L hL hk]
  intro M
  simp only [Algebra.mem_iInf]
  exact forall_congr' (fun J => hblocks J.val J.property.2 M)

end
end AdditiveDichotomyRebuild.NativeTetrahedral
