import CubicalSignatureNativeCheckedTorusRecordedFull
import CubicalSignatureLocalizedRoofRefinements

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthFull

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open SignatureLocalizedRoofRefinements (StrictLift)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (presentFunctor retainBetween introduce_retain_map retain_introduce_map)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth recorded presentation)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal)
open SignatureNativeSmallAttachmentModels (category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)

universe u v w x y z

noncomputable section

private def composeLift {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} {E : SortCategory.{y,z}}
    (first : Functor C D) (second : Functor D E) (left : StrictLift first) (right : StrictLift second) :
    StrictLift (first.comp second) where
  lift f := left.lift (right.lift f)
  reads f := (congrArg (fun map => second.map map) (left.reads (right.lift f))).trans (right.reads f)
  recovers f := (congrArg (fun map => left.lift map) (right.recovers (first.map f))).trans (left.recovers f)

private def presentationLift {C : SortCategory.{v,w}} (D : Diagram.{u,v,w} C) :
    StrictLift (presentFunctor D) where
  lift f := retainBetween D f
  reads f := introduce_retain_map D f
  recovers f := retain_introduce_map D f

private def finish {C : SortCategory.{v,w}} {E : SortCategory.{x,y}} (D : Diagram.{u,v,w} C)
    (target : Functor (SignatureNativeCheckedTorusRecordedArrows.models D) E) (right : StrictLift target) :
    StrictLift ((presentFunctor D).comp target) :=
  composeLift (presentFunctor D) target (presentationLift D) right

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram

open SignatureNativeCheckedTorusRecordedFull (lift lift_reads lift_global)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The recorded presentation lifts and reflects ordinary arrows
    between its named geometric models. -/
abbrev recordedLift :=
  @StrictLift.mk (recorded site host converts) (category (attachment site.input Globular.{u}))
    (global site host converts)
    (@lift B P scope site host (@converts))
    (@lift_reads B P scope site host (@converts))
    (@lift_global B P scope site host (@converts))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The literal whole-horn fifth presentation has exact inverse hom maps
    onto the actual global globular attachments at its selected objects. -/
abbrev strictLift :=
  @finish (SignatureNativeCheckedTorusPrefix.installed site host converts).models
    (category (attachment site.input Globular.{u})) (diagram site host converts)
    (global site host converts) (recordedLift site host converts)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthFull
