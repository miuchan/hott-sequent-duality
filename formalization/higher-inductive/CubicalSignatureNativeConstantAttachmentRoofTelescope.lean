import CubicalSignatureNativeExpandedPointLoopEarlierRoofs
import CubicalSignatureNativeSmallAttachmentProductPrefix
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeConstantAttachmentRoofTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentProductPrefix (extended)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativeAttachmentRoofCompletion (matchingSeed contractFromEarlier EarlierRoofRetraction retractToEarlier)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeRawTorusProduct (Torus)
open SignatureNativeRawTorusInitiality (torusSmall)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureCocycleNerveInitiality (InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

/-- A fixed cell at every point of a fixed small parameter context. -/
structure Declaration where
  parameters : Context.{u}
  cell : Context.{u}
  smallParameters : Small.{u} parameters
  smallCell : Small.{u} cell

variable {B : Context.{u}} (P : Prefix B) (decl : Declaration.{u})

abbrev arity := external P.paths decl.parameters
abbrev attached := attachment (arity P decl) decl.cell
abbrev next := extended (arity P decl) decl.cell

private abbrev parameterSize (_ : P.models.Obj) := decl.smallParameters
private abbrev rawSize (X : P.models.Obj) := SignatureNativeSmallAttachmentProducts.small
  (arity P decl) decl.cell (X := X) decl.smallParameters decl.smallCell

abbrev model (start : P.models.Obj) : (next P decl).models.Obj :=
  candidate (attached := attached P decl) (parameterSize P decl) (rawSize P decl start)

private def identityChart (A : Context.{u}) : Iso A A :=
  ⟨Map.identityMap A, Map.identityMap A, fun _ => rfl, fun _ => rfl⟩

theorem matchingLifts {start X : P.models.Obj} (leg : P.models.Hom X start) :
    Lifts (matchingSeed (model P decl start) leg).project :=
  SignatureNativeAttachmentMatchingLift.product decl.cell (model P decl start) leg
    (identityChart decl.parameters) rfl
    (nativeCompletion (raw (attached P decl) start).carrier decl.smallParameters (rawSize P decl start))

/-- Each fixed small attachment gives a retraction onto the literal
    earlier roof nerve, with its original left mark. -/
def retraction {start : P.models.Obj} (target : (next P decl).models.Obj) :
    EarlierRoofRetraction (model P decl start) target :=
  retractToEarlier (model P decl start) (parameterSize P decl) target (rawSize P decl)
    (fun f _ => @matchingLifts _ P decl _ _ f)

/-- Install a literal independent attachment over the reached prefix.
    Its predecessor may be initial only through its actual roof nerves. -/
def install (prior : Model P) : Model (next P decl) where
  object := model P decl prior.object
  outgoing target := contractFromEarlier (model P decl prior.object) (parameterSize P decl) target
    (rawSize P decl) (fun f _ => @matchingLifts _ P decl _ _ f) (prior.outgoing target.old)

/-- The actual native prefix produced by successive fixed attachments. -/
def follow (P : Prefix B) : List Declaration.{u} → Prefix B
  | [] => P
  | decl :: tail => follow (next P decl) tail

/-- Every finite sequence of independent small attachments, of arbitrary
    shape, has a completed model with contracted original roof nerves. -/
def installAll (P : Prefix B) (prior : Model P) :
    (declarations : List Declaration.{u}) → Model (follow P declarations)
  | [] => prior
  | decl :: tail => installAll (next P decl) (install P decl prior) tail

private theorem pointSmall : Small.{u} onePoint.{u+1} :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

abbrev rawTorus : Declaration.{u} :=
  ⟨onePoint.{u+1}, Torus.{u}, pointSmall, torusSmall⟩

/-- The exact written point and loop followed by the four-faced raw
    torus is an instance of the iterated roof initiality theorem. -/
def checkedLoopThenRawTorus (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)
    (earlier : InitialAt stage.old.Marked stage.center) : Model (next (native stage.old host reflexive) rawTorus) :=
  install (native stage.old host reflexive) rawTorus
    ⟨SignatureNativeExpandedPointLoopInitiality.model stage host reflexive,
      SignatureNativeExpandedPointLoopEarlierRoofs.checkedInitial stage host reflexive earlier⟩

theorem torusRetainsCheckedLoop (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)
    (earlier : InitialAt stage.old.Marked stage.center) :
    (checkedLoopThenRawTorus stage host reflexive earlier).object.old =
      SignatureNativeExpandedPointLoopInitiality.model stage host reflexive := rfl

end
end NatCubical.Glue.Sections.SignatureNativeConstantAttachmentRoofTelescope
