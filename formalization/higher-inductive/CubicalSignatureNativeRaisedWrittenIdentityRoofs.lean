import CubicalSignatureNativeRaisedWrittenIdentityCell
import CubicalSignatureNativeRaisedStructuralRecursiveKan

namespace NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeCompiledTelescope (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint sourceType ends)
open SignatureNativePrefixSourceIdentityCells (declaration)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativeRaisedWrittenIdentityCell (EndpointReads activeRule raisedRule compiledChart)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open SignatureNativeRaisedStructuralRecursiveKan
  (selected selectedKan selectedOutgoing originalAttachment originalSeed attachment_seed attachment_cell attachment_result)
open SignatureNativeRelativeKanSmallness (raised)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {X : P.models.Obj}

private abbrev display (P : Prefix B) := native P.paths
private abbrev seed {P : Prefix B} (X : P.models.Obj) := rawSeed (entry := (display P).endpoint) X

/-- A source constructor isn't replaced by its raw generated
presentation. Its actual compiled first attachment and result chart
remain available in the promoted model. -/
structure Represented (P : Prefix B) (X : P.models.Obj) where
  actual : SignatureNativePrefixGuardedEndpoints.Rule (display P).endpoint (display P).motions
  generated : SignatureNativeRaisedStructuralRule.Rule ((indices P.paths).space X)
  chart : FirstStageChart actual X generated.original

/-- An original written member-identity result, with its two actual
checked earlier endpoint values and natural raw reads. -/
structure Head (P : Prefix B) (X : P.models.Obj) where
  host : Host.{u}
  scope : Scope.{u}
  site : Site P.paths scope
  domain : RawTerm
  firstSource : RawTerm
  lastSource : RawTerm
  type : CodeRead host site domain
  first : Endpoint type firstSource
  last : Endpoint type lastSource
  input : SiteChart site type.index (seed X)
  sides : EndpointReads type first last X input

namespace Head

variable (head : Head P X)

def constructor : Represented P X :=
  ⟨activeRule head.type head.first head.last, raisedRule head.type head.first head.last X head.input head.sides,
    compiledChart head.type head.first head.last X head.input head.sides⟩

theorem checks :
    RawType.elaborate head.host head.scope (.decode (.memberIdentity head.domain head.firstSource head.lastSource)) =
      some (.decoded (sourceType head.type head.first head.last)) :=
  SignatureNativeRaisedWrittenIdentityCell.checked head.type head.first head.last

end Head

namespace Represented

variable {I : Type (u+1)} (written : I → Represented P X)

abbrev rules := fun i => (written i).generated

/-- All represented original constructors contribute to one promoted
recursive Kan carrier under their actual common seed. -/
abbrev installed := selected (rules written) (seed X)
def kan := selectedKan (rules written) (seed X)
def markedRoofs := selectedOutgoing (rules written) (seed X)

def attachment (i : I) : Map (rawAttached (written i).actual X).total (installed written).algebra.carrier.total :=
  (written i).chart.enter.val.thenMap (originalAttachment (rules written) (seed X) i)

theorem readSeed (i : I) :
    (seedLeg (written i).actual X).val.thenMap (attachment written i) = originalSeed (rules written) (seed X) :=
  (congrArg (fun move => move.val.thenMap (originalAttachment (rules written) (seed X) i))
    (written i).chart.enter_seed).trans (attachment_seed (rules written) (seed X) i)

theorem readResult (i : I) :
    (attachment written i).thenMap (installed written).algebra.carrier.project =
      (rawAttached (written i).actual X).project.thenMap
        (⟨ULift.up, fun _ _ => rfl⟩ : Map ((indices P.paths).space X) (raised ((indices P.paths).space X))) :=
  (congrArg (written i).chart.enter.val.thenMap (attachment_result (rules written) (seed X) i)).trans
    (congrArg (fun map => map.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map ((indices P.paths).space X) (raised ((indices P.paths).space X))))
      (written i).chart.enter.property)

def emitted (i : I) : Map ((written i).actual.input.space X) (installed written).algebra.carrier.total :=
  (cellLeg (written i).actual X).val.thenMap (attachment written i)

theorem readBoundary (i : I) :
    (rawInclusion (written i).actual X).val.thenMap (emitted written i) =
      (rawBoundary (written i).actual X).val.thenMap (originalSeed (rules written) (seed X)) :=
  (congrArg (fun map => map.thenMap (attachment written i))
    (SignatureNativePrefixCellAttachment.glue (rawInclusion (written i).actual X).val
      (rawBoundary (written i).actual X).val)).symm.trans
    (congrArg (rawBoundary (written i).actual X).val.thenMap (readSeed written i))

end Represented

end
end NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityRoofs
