import AdditiveDichotomyRebuild.BinaryAlgebraicTableLookup

/-! A single actual polynomial-time machine for a runtime-addressed native
gate entry. The address is the fixed finite enumeration of all original
gate/row/column triples; precision is charged by a physical unary word. -/
namespace AdditiveDichotomyRebuild.BinaryNativeAlgebraicEntryLookup

open ComputationalBitModel GateSemantics BinaryAlgebraicComplexApproximation
noncomputable section

def addressEquiv (G : GateLibrary) : GateEntry G ≃ Fin (Fintype.card (GateEntry G)) :=
  Fintype.equivFin (GateEntry G)

def tableValue (G : GateLibrary) (i : Fin (Fintype.card (GateEntry G))) : ℂ :=
  gateEntryValue G ((addressEquiv G).symm i)

theorem tableValue_algebraic (G : GateLibrary) (i : Fin (Fintype.card (GateEntry G))) :
    IsAlgebraic ℚ (tableValue G i) := by
  exact G.algebraic _ _ _

def entryOutput (G : GateLibrary) : Binary → Binary :=
  BinaryAlgebraicTableLookup.lookupOutput (tableValue G) (tableValue_algebraic G)

theorem bitPolyTime_entryOutput (G : GateLibrary) : BitPolyTime (entryOutput G) :=
  BinaryAlgebraicTableLookup.bitPolyTime_lookupOutput (tableValue G) (tableValue_algebraic G)

/-- Original algebraicity alone supplies this entry evaluator. No efficient
entry-evaluation function, number code, or numerical runtime is an input. -/
theorem entryOutput_correct (G : GateLibrary) (e : GateEntry G) (clock : Binary) :
    ∃ d : DyadicComplex, complexCodec.decode
        (entryOutput G (natCodec.put (addressEquiv G e).val ++ block clock)) = some d ∧
      ‖complexValue d - gateEntryValue G e‖ ≤ (2:ℝ)^(-(clock.length:ℤ)) := by
  have h := BinaryAlgebraicTableLookup.lookupOutput_on_encoded (tableValue G)
    (tableValue_algebraic G) (addressEquiv G e) clock []
  have hout : entryOutput G (natCodec.put (addressEquiv G e).val ++ block clock) =
      complexOutput (gateEntryValue G e) (G.algebraic e.1 e.2.1 e.2.2) clock := by
    simpa only [entryOutput, tableValue, List.append_nil, Equiv.symm_apply_apply] using h
  rw [hout]
  exact complexOutput_correct (gateEntryValue G e) (G.algebraic e.1 e.2.1 e.2.2) clock

end
end AdditiveDichotomyRebuild.BinaryNativeAlgebraicEntryLookup
