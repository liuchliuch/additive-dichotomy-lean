import AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover

/-! A family of double transpositions with one shared pair supplies
pairwise anticommuting elements of the actual perfect double cover. -/
namespace AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover

open Equiv Equiv.Perm Subgroup CFSG.Alternating.Multipliers
open CFSG.GH74.Uniqueness.SU.SU13.TA

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Group E] [Finite E] {n : ℕ}

theorem spin_generators {k : ℕ} (hn : 8 ≤ n) (hk : 2*k+2 ≤ n)
    (p : E →* alternatingGroup (Fin n)) (hp : TwoCover p) :
    ∃ z : E, z ≠ 1 ∧ z ∈ p.ker ∧ z^2 = 1 ∧
      (∀ u ∈ p.ker, u = 1 ∨ u = z) ∧
      ∃ X : Fin k → E, (∀ i, X i ^ 2 = z) ∧
        ∀ i j, i ≠ j → X j * X i = z * (X i * X j) := by
  obtain ⟨z,hz,hzUnique⟩ := (Nat.card_eq_two_iff' (1 : p.ker)).mp hp.card_ker
  have hz1 : (z:E) ≠ 1 := fun h => hz (Subtype.ext h)
  have hz2 : (z:E)^2 = 1 := by
    have hd := orderOf_dvd_natCard z
    rw [hp.card_ker] at hd
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hzK (u : E) (hu : u ∈ p.ker) : u = 1 ∨ u = z := by
    by_cases h : u = 1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (hzUnique ⟨u,hu⟩ (fun hh => h (congrArg Subtype.val hh))))
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c (i : Fin k) : Fin n := ⟨2*i.val+2,by have := i.isLt; omega⟩
  let d (i : Fin k) : Fin n := ⟨2*i.val+3,by have := i.isLt; omega⟩
  have hbase (i : Fin k) : [a,b,c i,d i].Nodup := by
    simp [List.nodup_cons,Fin.ext_iff,a,b,c,d] <;> omega
  have hdis (i j : Fin k) (hij : i ≠ j) : [c i,d i,c j,d j].Nodup := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [List.nodup_cons,Fin.ext_iff,c,d]
    omega
  let v (i : Fin k) : alternatingGroup (Fin n) :=
    ⟨swap a b * swap (c i) (d i),
      swap_mul_swap_mem_alternatingGroup (by simp [a,b]) (by simp [c,d])⟩
  choose X hX using fun i => hp.surj (v i)
  have hsquare (u : E) (hu : (p u).val.cycleType = {2,2}) : u^2 = (z:E) := by
    have he := TwoCover.sq_mem_ker_ne_one_of_cycleType_two_two hp (by omega) hu
    exact (hzK _ he.1).resolve_left he.2
  have hx (i : Fin k) : X i ^ 2 = (z:E) :=
    hsquare _ (by rw [hX]; exact cycleType_swap_mul_swap_of_nodup (hbase i))
  refine ⟨z,hz1,z.property,hz2,hzK,X,hx,?_⟩
  intro i j hij
  have hprod : (X i * X j)^2 = (z:E) := by
    apply hsquare
    rw [map_mul,hX,hX]
    change ((swap a b * swap (c i) (d i)) * (swap a b * swap (c j) (d j))).cycleType = _
    have hc := (disjoint_swap_swap (hbase i)).commute
    have he : (swap a b * swap (c i) (d i)) * (swap a b * swap (c j) (d j)) =
        swap (c i) (d i) * swap (c j) (d j) := by
      rw [hc.eq]
      calc
        _ = swap (c i) (d i) * (swap a b * swap a b) * swap (c j) (d j) := by group
        _ = _ := by rw [swap_mul_self,mul_one]
    rw [he]
    exact cycleType_swap_mul_swap_of_nodup (hdis i j hij)
  have hcen (x : E) : Commute (z:E) x :=
    (Subgroup.mem_center_iff.mp (hp.ker_le_center z.property) x).symm
  have hinv (i : Fin k) : (X i)⁻¹ = (z:E) * X i := by
    apply inv_eq_of_mul_eq_one_right
    calc
      X i * ((z:E)*X i) = (z:E)*(X i)^2 := by
        rw [← mul_assoc,(hcen (X i)).eq.symm,mul_assoc,← pow_two]
      _ = 1 := by rw [hx,← pow_two,hz2]
  calc
    X j * X i = (X i)⁻¹ * ((X i*X j)^2) * (X j)⁻¹ := by rw [pow_two]; group
    _ = ((z:E)*X i) * (z:E) * ((z:E)*X j) := by rw [hprod,hinv i,hinv j]
    _ = (z:E) * (X i * X j) := by
      calc
        _ = (z:E)*X i*((z:E)^2)*X j := by rw [pow_two]; group
        _ = _ := by rw [hz2,mul_one,mul_assoc]

end
end AdditiveDichotomyRebuild.NativeCFSGAlternatingLargeCover
