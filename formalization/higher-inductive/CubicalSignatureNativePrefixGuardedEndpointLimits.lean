import CubicalSignatureNativePrefixGuardedEndpoints
import CubicalSignatureNativePrefixCodeLineMatchingGlue

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativeGuardedCellModelsPullbacks (JointlyMonic TotalPullback)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback HypercoverSystem)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}

section Terminal

variable (rule) (X : C.Obj)

/-- Only the fibres demanded at the earlier terminal input need to
    have exactly one cube. Unused fibres of the output may be arbitrary. -/
structure TerminalFibres where
  chosen : ∀ {d} (point : (rule.input.space X).At d),
    {value : (entry.family X).family.total.At d //
      (entry.family X).family.projection.apply value = (rule.result.map X).apply point}
  unique : ∀ {d} (point : (rule.input.space X).At d)
    (value : (entry.family X).family.total.At d),
    (entry.family X).family.projection.apply value = (rule.result.map X).apply point →
      value = (chosen point).val

namespace TerminalFibres

variable {rule X} (fibres : TerminalFibres rule X)

include fibres in
theorem same {d : Nat} (point : (rule.input.space X).At d)
    {first next : (entry.family X).family.total.At d}
    (left : (entry.family X).family.projection.apply first = (rule.result.map X).apply point)
    (right : (entry.family X).family.projection.apply next = (rule.result.map X).apply point) :
    first = next :=
  (fibres.unique point first left).trans (fibres.unique point next right).symm

def value : Map (rule.input.space X) (entry.family X).family.total where
  apply point := (fibres.chosen point).val
  natural point sub := fibres.unique ((rule.input.space X).restrict point sub) _ (
    ((entry.family X).family.projection.natural _ sub).symm.trans
      ((congrArg (fun named => (D.space X).restrict named sub) (fibres.chosen point).property).trans
        ((rule.result.map X).natural point sub)))

theorem over : fibres.value.thenMap (entry.family X).family.projection = rule.result.map X :=
  Map.equal_of_apply_eq fun point => (fibres.chosen point).property

/-- A displayed projection with a strict inverse gives the condition
    at every demanded index, including the usual terminal unit family. -/
def ofInverse (rule : Rule entry motion) (X : C.Obj)
    (read : Map (D.space X) (entry.family X).family.total)
    (sectionEq : read.thenMap (entry.family X).family.projection = Map.identityMap _)
    (retractEq : (entry.family X).family.projection.thenMap read = Map.identityMap _) :
    TerminalFibres rule X where
  chosen point := ⟨read.apply ((rule.result.map X).apply point),
    congrArg (fun map => map.apply ((rule.result.map X).apply point)) sectionEq⟩
  unique _point value fits :=
    (congrArg (fun map => map.apply value) retractEq).symm.trans (congrArg read.apply fits)

end TerminalFibres

variable (terminal : Terminal carrier) (fibres : TerminalFibres rule terminal.obj)

def terminalModel : Model rule where
  old := terminal.obj
  value := fibres.value
  over := fibres.over
  onBoundary := Map.equal_of_apply_eq fun point => fibres.same point.val
    (congrArg (fun name => name.apply point.val) fibres.over)
    (congrArg (fun name => (name.map terminal.obj).apply point) rule.describes)

def terminalArrow (source : Model rule) : Arrow source (terminalModel rule terminal fibres) where
  old := terminal.arrow source.old
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    let old := terminal.arrow source.old
    let input := (rule.input.change old).apply point
    apply fibres.same input
    · exact ((entry.change old).over (source.value.apply point)).trans
        ((congrArg (D.change old).apply (congrArg (fun map => map.apply point) source.over)).trans
          (congrArg (fun map => map.apply point) (rule.result.natural old)))
    · exact (fibres.chosen input).property

theorem terminalArrow_unique (source : Model rule) (candidate : Arrow source (terminalModel rule terminal fibres)) :
    candidate = terminalArrow rule terminal fibres source :=
  Arrow.ext (terminal.unique candidate.old)

/-- The earlier native carriers retain the same chosen terminal.
    The actual guarded value there is the unique section at its index. -/
def extendTerminal : Terminal (earlierCarrier rule) where
  obj := terminalModel rule terminal fibres
  arrow := terminalArrow rule terminal fibres
  unique f := terminalArrow_unique rule terminal fibres _ f
  fibration source := terminal.fibration source.old
  sectionMap := terminal.sectionMap
  section_over := terminal.section_over
  retract := terminal.retract

end Terminal

section Pullbacks

variable (entry)

/-- The total maps supply the pulled value. The base maps need only
    jointly detect its index, and the input arity itself need not
    preserve this pullback. -/
structure Preserved {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (pb : Pullback a b) where
  base : JointlyMonic (D.change pb.left) (D.change pb.right)
  total : TotalPullback (entry.change a).value (entry.change b).value
    (entry.change pb.left).value (entry.change pb.right).value

variable {entry} {X Y Z : Model rule} (a : Arrow X Z) (b : Arrow Y Z) (pb : Pullback a.old b.old)
  (selected : Preserved entry pb)

private abbrev leftValue := (rule.input.change pb.left).thenMap X.value
private abbrev rightValue := (rule.input.change pb.right).thenMap Y.value

private theorem values_agree :
    (leftValue a b pb).thenMap (entry.change a.old).value = (rightValue a b pb).thenMap (entry.change b.old).value :=
  let aritySquare := (rule.input.change_comp pb.left a.old).symm.trans
    ((congrArg (fun old => rule.input.change old) pb.square).trans (rule.input.change_comp pb.right b.old))
  (congrArg (rule.input.change pb.left).thenMap a.preserves).trans
    ((congrArg (fun move => move.thenMap Z.value) aritySquare).trans
      (congrArg (rule.input.change pb.right).thenMap b.preserves).symm)

/-- Pair the two actual old constructor values and retain their complete
    compatible total member at the new chosen earlier model. -/
def pullbackValue : Map (rule.input.space pb.apex) (entry.family pb.apex).family.total :=
  selected.total.lift (leftValue a b pb) (rightValue a b pb) (values_agree a b pb)

theorem pullbackValue_left :
    (pullbackValue a b pb selected).thenMap (entry.change pb.left).value = leftValue a b pb :=
  selected.total.lift_left _ _ _

theorem pullbackValue_right :
    (pullbackValue a b pb selected).thenMap (entry.change pb.right).value = rightValue a b pb :=
  selected.total.lift_right _ _ _

private theorem sees_result {T : Model rule} (leg : C.Hom pb.apex T.old)
    (reads : (pullbackValue a b pb selected).thenMap (entry.change leg).value = (rule.input.change leg).thenMap T.value) :
    ((pullbackValue a b pb selected).thenMap (entry.family pb.apex).family.projection).thenMap (D.change leg) =
      (rule.result.map pb.apex).thenMap (D.change leg) :=
  (congrArg (pullbackValue a b pb selected).thenMap ((projection entry motion).natural leg)).trans
    ((congrArg (fun map => map.thenMap (entry.family T.old).family.projection) reads).trans
      ((congrArg (rule.input.change leg).thenMap T.over).trans (rule.result.natural leg).symm))

theorem pullbackValue_over :
    (pullbackValue a b pb selected).thenMap (entry.family pb.apex).family.projection = rule.result.map pb.apex :=
  JointlyMonic.hom_ext selected.base
    (sees_result a b pb selected pb.left (pullbackValue_left a b pb selected))
    (sees_result a b pb selected pb.right (pullbackValue_right a b pb selected))

private theorem sees_boundary {T : Model rule} (leg : C.Hom pb.apex T.old)
    (reads : (pullbackValue a b pb selected).thenMap (entry.change leg).value = (rule.input.change leg).thenMap T.value) :
    ((rule.includeGuard.map pb.apex).thenMap (pullbackValue a b pb selected)).thenMap (entry.change leg).value =
      (rule.boundary.map pb.apex).thenMap (entry.change leg).value :=
  (congrArg (rule.includeGuard.map pb.apex).thenMap reads).trans
    ((congrArg (fun map => map.thenMap T.value) (rule.includeGuard.natural leg)).trans
      ((congrArg (rule.guard.change leg).thenMap T.onBoundary).trans (rule.boundary.natural leg).symm))

theorem pullbackValue_boundary :
    (rule.includeGuard.map pb.apex).thenMap (pullbackValue a b pb selected) = rule.boundary.map pb.apex :=
  selected.total.hom_ext
    (sees_boundary a b pb selected pb.left (pullbackValue_left a b pb selected))
    (sees_boundary a b pb selected pb.right (pullbackValue_right a b pb selected))

def pullbackModel : Model rule :=
  ⟨pb.apex, pullbackValue a b pb selected, pullbackValue_over a b pb selected, pullbackValue_boundary a b pb selected⟩

def pullbackLeft : Arrow (pullbackModel a b pb selected) X :=
  ⟨pb.left, pullbackValue_left a b pb selected⟩

def pullbackRight : Arrow (pullbackModel a b pb selected) Y :=
  ⟨pb.right, pullbackValue_right a b pb selected⟩

section Lift

variable {T : Model rule} (left : Arrow T X) (right : Arrow T Y) (agrees : left.thenMap a = right.thenMap b)

private abbrev old_agrees := congrArg Arrow.old agrees

private theorem sees_leg {W : Model rule} (move : Arrow T W) (leg : C.Hom pb.apex W.old)
    (earlier : C.Hom T.old pb.apex) (chosen : C.thenDo earlier leg = move.old)
    (retains : (pullbackValue a b pb selected).thenMap (entry.change leg).value = (rule.input.change leg).thenMap W.value) :
    (T.value.thenMap (entry.change earlier).value).thenMap (entry.change leg).value =
      ((rule.input.change earlier).thenMap (pullbackValue a b pb selected)).thenMap (entry.change leg).value :=
  (congrArg T.value.thenMap (entry.map_comp earlier leg).symm).trans
    ((congrArg (fun arrow => T.value.thenMap (entry.change arrow).value) chosen).trans
      (move.preserves.trans
        ((congrArg (fun arrow => (rule.input.change arrow).thenMap W.value) chosen.symm).trans
          ((congrArg (fun map => map.thenMap W.value) (rule.input.change_comp earlier leg)).trans
            (congrArg (rule.input.change earlier).thenMap retains.symm)))))

def lift : Arrow T (pullbackModel a b pb selected) where
  old := pb.lift left.old right.old (old_agrees a b left right agrees)
  preserves := selected.total.hom_ext
    (sees_leg a b pb selected left pb.left _
      (pb.lift_left left.old right.old (old_agrees a b left right agrees)) (pullbackValue_left a b pb selected))
    (sees_leg a b pb selected right pb.right _
      (pb.lift_right left.old right.old (old_agrees a b left right agrees)) (pullbackValue_right a b pb selected))

end Lift

/-- Literal guarded pullbacks over any evaluated output satisfying
    the selected comparison. Both legs preserve the original boundary
    and the original earlier cone is unchanged. -/
def chosenPullback : Pullback (D := category rule) a b where
  apex := pullbackModel a b pb selected
  left := pullbackLeft a b pb selected
  right := pullbackRight a b pb selected
  square := Arrow.ext pb.square
  lift := lift a b pb selected
  lift_left left right agrees := Arrow.ext (pb.lift_left left.old right.old (old_agrees a b left right agrees))
  lift_right left right agrees := Arrow.ext (pb.lift_right left.old right.old (old_agrees a b left right agrees))
  unique left right agrees candidate one two :=
    Arrow.ext (pb.unique left.old right.old (old_agrees a b left right agrees) candidate.old
      (congrArg Arrow.old one) (congrArg Arrow.old two))

end Pullbacks

section Earlier

variable {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (arity : old.Supported D) (output : EndpointSupport old entry)

/-- Existing evaluated endpoint support suffices at the actual earlier
    regular choice of cone. -/
def regularSupport {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z)
    (chosen : old.Fibration b) : Preserved entry (old.pullback a b chosen).1.cone :=
  ⟨(arity a b chosen).jointlyMonic, output a b chosen⟩

def markedPreserved {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z)
    (chosen : old.Marked b) : Preserved entry (old.markedPullback a b chosen).val.cone :=
  ⟨(markedSupport old D arity a b chosen).jointlyMonic, output.marked old a b chosen⟩

/-- At a supported endpoint, the old marks still give actual guarded roofs
    on the arbitrary result, using the literal old marked pullback. -/
def hypercovers : HypercoverSystem (D := category rule) (fun {_ _} move => old.Marked move.old) where
  identities X := old.identityMarked X.old
  composition first next := old.composeMarked first next
  isomorphisms picked := picked.elim fun inverse =>
    old.isoMarked ⟨inverse.inv.old, congrArg Arrow.old inverse.forward_inv, congrArg Arrow.old inverse.inv_forward⟩
  baseChange a b mark :=
    let chosen := old.markedPullback a.old b.old mark
    ⟨chosenPullback a b chosen.val.cone (markedPreserved arity output a.old b.old mark), chosen.property⟩

end Earlier
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
