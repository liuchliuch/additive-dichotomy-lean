import AdditiveDichotomyRebuild.NativeSocleCFSGUniverse
import AdditiveDichotomyRebuild.NativeResidualAlmostSimpleRestriction
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

/-! Transport of the actual almost-simple conjugation realization to a
CFSG catalogue group. All group equivalences in this module are real
input data; the separate source assembly obtains them by applying CFSG. -/
namespace AdditiveDichotomyRebuild.NativeResidualCFSGAlmostSimple
open NativeResidualAlmostSimple NativeSocleCFSGUniverse
open NativeResidualAlmostSimpleOuter
open CFSG.ComponentClassification.OuterAutomorphisms
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {Q : Type*} [Group Q]

/-- This is constructed output data: the original almost-simple group,
its actual simple socle, a CFSG catalogue identification of that socle,
and the faithful ambient action inside the catalogue automorphism group. -/
structure CataloguedCoreData (source : AlmostSimpleData Q) where
  catalogue : TauCeti.CFSGIndex
  coreEquiv : source.simpleSubgroup ≃* catalogue.Group
  catalogue_simple : IsSimpleGroup catalogue.Group
  catalogue_nonabelian : ¬ IsMulCommutative catalogue.Group
  action : Q →* MulAut catalogue.Group
  action_injective : Function.Injective action
  contains_inner : (inner catalogue.Group) ≤ action.range
  action_eq : action = (MulAut.congr coreEquiv).toMonoidHom.comp
    (@MulAut.conjNormal Q _ source.simpleSubgroup source.minimalNormal.1)

/-- The original group is isomorphic to this actual subgroup of the
catalogue automorphism group, which contains every inner automorphism. -/
def CataloguedCoreData.realization {A : AlmostSimpleData Q} (C : CataloguedCoreData A) :
    Q ≃* C.action.range := MonoidHom.ofInjective C.action_injective

/-- The index of the actual simple socle is constrained by the full outer
group of its actual catalogue model. The quotient embedding was already
constructed from original ambient conjugation. -/
theorem CataloguedCoreData.index_dvd_card_outer [Finite Q] {A : AlmostSimpleData Q}
    (C : CataloguedCoreData A) :
    A.simpleSubgroup.index ∣ Nat.card
      (CFSG.ComponentClassification.OuterAutomorphisms.Outer C.catalogue.Group) := by
  rw [← Nat.card_congr
    (CFSG.ComponentClassification.OuterAutomorphisms.equivalence C.coreEquiv).toEquiv]
  exact NativeResidualAlmostSimpleOuter.index_dvd_card_outer A

/-- Transport the actual faithful conjugation action through an actual
identification of its simple core with a catalogue group. -/
def modelOfEquiv (A : AlmostSimpleData Q) (c : TauCeti.CFSGIndex)
    (e : A.simpleSubgroup ≃* c.Group) : CataloguedCoreData A := by
  haveI : IsSimpleGroup A.simpleSubgroup := A.simple
  let a : Q →* MulAut c.Group := (MulAut.congr e).toMonoidHom.comp
    (@MulAut.conjNormal Q _ A.simpleSubgroup A.minimalNormal.1)
  have ha : Function.Injective a := (MulAut.congr e).injective.comp A.conjugation_injective
  have hinner : inner c.Group ≤ a.range := by
    rw [← inner_map_congr e]
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨q,hq⟩ := A.contains_inner hu
    exact ⟨q,congrArg (MulAut.congr e) hq⟩
  exact
    { catalogue := c
      coreEquiv := e
      catalogue_simple := e.symm.isSimpleGroup
      catalogue_nonabelian := nonabelian_of_mulEquiv e A.nonabelian
      action := a
      action_injective := ha
      contains_inner := hinner
      action_eq := rfl }

/-- The actual source group and its catalogue realization are retained
together; the representation restriction refers to the same simple core. -/
structure CataloguedAlmostSimpleData (Q : Type*) [Group Q] where
  source : AlmostSimpleData Q
  model : CataloguedCoreData source

def CataloguedAlmostSimpleData.realization (C : CataloguedAlmostSimpleData Q) :
    Q ≃* C.model.action.range := C.model.realization

end
end AdditiveDichotomyRebuild.NativeResidualCFSGAlmostSimple
