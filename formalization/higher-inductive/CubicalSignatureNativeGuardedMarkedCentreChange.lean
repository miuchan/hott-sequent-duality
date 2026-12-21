import CubicalSignatureNativeGuardedStationaryFieldPaths
import CubicalSignatureMarkedRoofSourceChange
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeGuardedMarkedCentreChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category hypercovers TerminalFibres adjoin)
open SignatureNativeGuardedEndpointRoofLifting (ThinAt arrowIntoThin)
open SignatureNativeGuardedStationaryFieldPaths (Field model left right)
open SignatureMarkedRoofSourceChange (push pull unit counit)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (base : old.Supported D) (support : EndpointSupport old entry)

private abbrev marks {A B : Model rule} (move : Arrow A B) := old.Marked move.old
abbrev Initial (object : Model rule) := InitialAt (C := category rule) marks object

variable {first next : Model rule} (move : Arrow first next) (marked : marks move)

/-- Pull higher initiality through an original marked source comparison. -/
def beforeMark (prior : Initial next) : Initial first := fun target =>
  (prior target).retractAlong
    (push marks (hypercovers base support) move marked target)
    (pull marks (hypercovers base support) move target)
    (.reverse (.step (Nerve.transformationHomotopy (unit marks (hypercovers base support) move marked target))))

/-- Compose the original left leg with a mark to transport higher initiality. -/
def afterMark (prior : Initial first) : Initial next := fun target =>
  (prior target).retract (pull marks (hypercovers base support) move target)
    (push marks (hypercovers base support) move marked target)
    (counit marks (hypercovers base support) move marked target)

section Specialization

variable (names : Naming entry motion) (terminal : TerminalFibres rule old.terminal.obj)
  (source centre : Model rule) (known : Initial centre)

/-- An actual marked specialization to a thin proved centre gives the
    chosen source field higher initiality, without requiring that the
    source itself have thin fibres or a covered guard. -/
def specialize (special : old.models.Hom source.old centre.old) (mark : old.Marked special)
    (thin : ThinAt rule centre.old) : SignatureNativeRawRoofInitiality.Model (adjoin rule names terminal base support) :=
  ⟨source, beforeMark base support (arrowIntoThin rule special thin) mark known⟩

end Specialization

section FieldPath

variable {X : old.models.Obj} (first next : Field rule X)
  (names : Naming entry motion)
  (uniform : UniformFillers (over := (entry.family X).family.projection) Cofibrations.original)

/-- When the right evaluation of the actual stationary earlier path
    is marked as well, arbitrary original field choices over that
    earlier model have equivalent outgoing marked roof nerves. -/
def alongFieldPath (rightMarked : old.Marked (old.paths (old.models.id X)).right)
    (initial : Initial (model first)) : Initial (model next) :=
  afterMark base support (right first next names uniform) rightMarked
    (beforeMark base support (left first next names uniform) (old.leftMarked (old.models.id X)) initial)

end FieldPath

end
end NatCubical.Glue.Sections.SignatureNativeGuardedMarkedCentreChange
