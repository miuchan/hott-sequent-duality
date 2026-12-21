import SyntacticCwFHammockOrdinaryLocalization
import SyntacticCwFHoTTJudgmentalHammockRoofComposition
import SyntacticCwFHoTTJudgmentalRoofLocalization

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockComponents

open SyntacticCwF.Hammock
open HammockRoofWords (contextualMarking acyclicVertex acyclicRefinement_marked)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureHypercoverLocalization (ofRoof)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable {X Y : TelescopeContext}

noncomputable abbrev category : SortCategory := Components.category contextualMarking

noncomputable def graph : Functor Judgmental.category category := Components.inclusion contextualMarking

private theorem homotopyInverts : Evaluation.Inverts contextualMarking homotopyQuotient :=
  fun arrow good => (weak_iff_iso arrow).mp good

private theorem graphInverts (Y : TelescopeContext) :
    Nonempty (Inverse (graph.map (contextualPath Y).refl)) :=
  ⟨Components.marked_inverse contextualMarking (contextualPath Y).refl
    (actualContextualPathObjects.refl_weak Y)⟩

/-- The component category of the actual reduced hammocks, evaluated in
    the judgmental homotopy quotient. -/
noncomputable def toHomotopy : Functor category homotopyCategory :=
  Components.descend contextualMarking homotopyQuotient homotopyInverts

noncomputable def fromHomotopy : Functor homotopyCategory category :=
  actualContextualPathObjects.descend graph graphInverts

theorem graph_toHomotopy : graph.comp toHomotopy = homotopyQuotient :=
  Components.descend_agrees contextualMarking homotopyQuotient homotopyInverts

theorem quotient_fromHomotopy : homotopyQuotient.comp fromHomotopy = graph :=
  actualContextualPathObjects.descend_agrees graph graphInverts

theorem roundtrip_hammock : toHomotopy.comp fromHomotopy = Nerve.identity category := by
  have agrees : graph.comp (toHomotopy.comp fromHomotopy) = graph :=
    (congrArg (fun F => F.comp fromHomotopy) graph_toHomotopy).trans quotient_fromHomotopy
  let graphInvertsAll : Evaluation.Inverts contextualMarking graph :=
    fun f weak => ⟨Components.marked_inverse contextualMarking f weak⟩
  obtain ⟨lifter, _, unique⟩ := Components.universal contextualMarking graph graphInvertsAll
  exact (unique (toHomotopy.comp fromHomotopy) agrees).trans (unique (Nerve.identity category) rfl).symm

theorem roundtrip_homotopy : fromHomotopy.comp toHomotopy = Nerve.identity homotopyCategory := by
  let inverts : ∀ Y, Nonempty (Inverse (homotopyQuotient.map (contextualPath Y).refl)) :=
    fun Y => (weak_iff_iso _).mp (actualContextualPathObjects.refl_weak Y)
  have agrees : homotopyQuotient.comp (fromHomotopy.comp toHomotopy) = homotopyQuotient :=
    (congrArg (fun F => F.comp toHomotopy) quotient_fromHomotopy).trans graph_toHomotopy
  exact (actualContextualPathObjects.descend_unique homotopyQuotient inverts
    (fromHomotopy.comp toHomotopy) agrees).trans
    (actualContextualPathObjects.descend_unique homotopyQuotient inverts
      (Nerve.identity homotopyCategory) rfl).symm

/-- Reading a strict roof vertex in the hammock component category is
    the ordinary fraction of its original two arrows. -/
theorem reads_roof (roof : Cocycle (D := Judgmental.category) RoofDenominator X Y)
    (inverse : Inverse (homotopyQuotient.map roof.left)) :
    toHomotopy.map (Components.classOf (acyclicVertex roof)) =
      homotopyCategory.thenDo inverse.inv (homotopyQuotient.map roof.right) := by
  let vertex := SyntacticCwF.Hammock.RoofComposition.roofVertex roof
  let middle := RoofWords.apexColumn contextualMarking RoofDenominator acyclicRefinement_marked vertex
  let left := RoofWords.leftLeg contextualMarking RoofDenominator acyclicRefinement_marked vertex
  let right := RoofWords.rightLeg contextualMarking RoofDenominator acyclicRefinement_marked vertex
  exact Evaluation.atZero_twoColumns contextualMarking homotopyQuotient homotopyInverts middle left
    (RoofWords.leftLeg_marked contextualMarking RoofDenominator acyclicRefinement_marked
      (fun _ marked => WeakUnderPullback.weak marked.2) vertex) right inverse

private theorem equal_map {C D : SortCategory} {F G : Functor C D} (equal : F = G)
    {A B : C.Obj} (arrow : C.Hom A B) : HEq (F.map arrow) (G.map arrow) := by
  cases equal
  rfl

noncomputable def fromRoofComponents : Functor RoofComponents.category category :=
  RoofComponents.toHomotopy.comp fromHomotopy

/-- The ordinary comparison is induced by the actual simplicial
    entrance of strict acyclic roofs, on every roof vertex. -/
theorem roofComponents_reads (roof : Cocycle (D := Judgmental.category) RoofDenominator X Y) :
    fromRoofComponents.map (ofRoof roof) = Components.classOf (acyclicVertex roof) := by
  obtain ⟨inverse⟩ := homotopyInverts roof.left (WeakUnderPullback.weak roof.cover.2)
  have same := (RoofComponents.reads_fraction roof inverse).trans (reads_roof roof inverse).symm
  exact (congrArg fromHomotopy.map same).trans
    (eq_of_heq (equal_map roundtrip_hammock (Components.classOf (acyclicVertex roof))))

noncomputable def toRoofComponents : Functor category RoofComponents.category :=
  toHomotopy.comp RoofComponents.fromHomotopy

theorem roofComponents_inverse : fromRoofComponents.comp toRoofComponents = Nerve.identity RoofComponents.category := by
  change (((RoofComponents.toHomotopy.comp fromHomotopy).comp toHomotopy).comp RoofComponents.fromHomotopy) = _
  have same := congrArg (fun F => (RoofComponents.toHomotopy.comp F).comp RoofComponents.fromHomotopy) roundtrip_homotopy
  exact same.trans RoofComponents.roundtrip_roofs

theorem hammockComponents_inverse : toRoofComponents.comp fromRoofComponents = Nerve.identity category := by
  change (((toHomotopy.comp RoofComponents.fromHomotopy).comp RoofComponents.toHomotopy).comp fromHomotopy) = _
  have same := congrArg (fun F => (toHomotopy.comp F).comp fromHomotopy) RoofComponents.roundtrip_homotopy
  exact same.trans roundtrip_hammock

end SyntacticCwF.HoTTComprehension.Judgmental.HammockComponents
