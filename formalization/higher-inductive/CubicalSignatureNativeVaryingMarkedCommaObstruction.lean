import CubicalSignatureNativeVaryingTransportComma
import CubicalSignatureNativeGuardedVerticalRoofFibres
import CubicalSignatureSimplicialZeroBoundary

namespace NatCubical.Glue.Sections.SignatureNativeVaryingMarkedCommaObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEnds)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativeDependentSortInitiality (emptyOver emptyExtension)
open SignatureNativeDependentSortDisplays (identitySort)
open SignatureNativeCodeLineInitiality (emptyFamily emptyArrow)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingSpanLineSampling (centerChoice)
open SignatureNativeGuardedVerticalRoofFibres (no_contraction_of_observation)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection RoofNerves
open SignatureCocycleNerveInitiality (Contraction)

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev old := Prefix.native base
private abbrev arity := external old.paths base
private abbrev ends := unitEnds arity

/-- The original empty and inhabited native indices are actual earlier
    models, both of which admit the chosen constant unit signed line. -/
def emptyModel : old.models.Obj := emptyOver (emptyFamily base)

def unitModel : old.models.Obj := identitySort (unitFamily base)

def openIndex : old.models.Hom emptyModel unitModel :=
  emptyExtension unitModel (emptyArrow (unitFamily base))

private def line (V : old.models.Obj) : Model ends where
  native := SignatureNativePrefixUniverseTerminal.terminalAt (cylinder arity) V
  atEnd side := unit_reindex ((signed arity side).map V)

private def opened : Arrow (line emptyModel) (line unitModel) where
  native := SignatureNativePrefixUniverseTerminal.arrow (cylinder arity) (line emptyModel).native openIndex
  atEnd _ := rfl

private abbrev seed := (transport ends).obj (line emptyModel)
private abbrev Under := MarkedComma.category (transport ends) seed

/-- The first route is the actual identity of the transported empty-index
    line. The other uses the strict earlier map to the unit index. -/
def within : Under.Obj := ⟨line emptyModel, (SignatureNativeVaryingReedySpans.category ends).id seed⟩

def across : Under.Obj := ⟨line unitModel, (transport ends).map opened⟩

def originalArrow : Under.Hom within across :=
  ⟨opened, (SignatureNativeVaryingReedySpans.category ends).id_then _⟩

private abbrev MarkedMove {X Y : Under.Obj} (move : Under.Hom X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked old ends move.val

/-- Keep all genuine comma objects and narrow its refinements to the
    original native line marks. -/
def markedRefinements : SortCategory.{1,1} where
  Obj := Under.Obj
  Hom first next := {move : Under.Hom first next // MarkedMove move}
  id X := ⟨Under.id X, (old.adjoinUniverse (cylinder arity)).identityMarked X.model.native⟩
  thenDo f g := ⟨Under.thenDo f.val g.val, (old.adjoinUniverse (cylinder arity)).composeMarked f.property g.property⟩
  id_then f := Subtype.ext (Under.id_then f.val)
  then_id f := Subtype.ext (Under.then_id f.val)
  assoc f g h := Subtype.ext (Under.assoc f.val g.val h.val)

private def inhabitedIndex (V : old.models.Obj) : Prop :=
  Nonempty (V.index.family.total.At 0)

private theorem index_marked {V W : old.models.Obj} (move : old.models.Hom V W) (mark : old.Marked move) :
    inhabitedIndex V = inhabitedIndex W := by
  apply propext
  constructor
  · rintro ⟨point⟩
    exact ⟨move.index.value.apply point⟩
  · rintro ⟨point⟩
    exact ⟨(Classical.choice mark.1).contractedFibres.centre.apply point⟩

private def observe (X : Under.Obj) : ULift.{1} Prop := ⟨inhabitedIndex X.model.old⟩

private theorem observations {first next : markedRefinements.Obj} (move : markedRefinements.Hom first next) :
    observe first = observe next :=
  congrArg ULift.up (index_marked move.val.val.native.old move.property.1)

private theorem emptyIndex : ¬ inhabitedIndex emptyModel := by
  rintro ⟨point⟩
  exact point.2.elim

private theorem unitIndex : inhabitedIndex unitModel := ⟨⟨PUnit.unit, PUnit.unit⟩⟩

private theorem distinct : observe within ≠ observe across := fun same =>
  emptyIndex ((congrArg ULift.down same).mpr unitIndex)

private theorem path_observation {first next : markedRefinements.Obj}
    (path : Nerve.EdgePath markedRefinements first next) : observe first = observe next := by
  induction path with
  | constant _ => rfl
  | edge move => exact observations move
  | backward move => exact (observations move).symm
  | thenPath _ _ first next => exact first.trans next

/-- Restricting only the comma refinements separates two vertices of
    the same actual varying transport comma. -/
theorem noMarkedPath : ¬ Nonempty (Nerve.EdgePath markedRefinements within across) :=
  fun ⟨path⟩ => distinct (path_observation path)

theorem noContraction : ¬ Nonempty (Contraction markedRefinements) :=
  no_contraction_of_observation observe observations distinct

/-- The actual chosen centre arrow into the across-base object fails
    the original marking test already at its earlier index. -/
theorem chosen_not_marked : ¬ SignatureNativeMixedCodeLineExtension.Marked old ends ((centerChoice seed).choose across) :=
  fun mark => emptyIndex ((index_marked openIndex mark.1).mpr unitIndex)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingMarkedCommaObstruction
