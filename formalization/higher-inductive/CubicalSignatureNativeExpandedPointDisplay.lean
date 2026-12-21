import CubicalSignatureNativeExpandedPointModel
import CubicalSignatureNativeCheckedLoopArrows

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointDisplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (head)
open SignatureNativeCheckedGuardedTelescope (rule installed)
open SignatureNativeExpandedAttachmentSite
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeExpandedPointModel (Pointed point)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily change_reads)
open SignatureNativeSmallAttachmentPrefix (guardedMotion weakenMap selectedCell)
open SignatureNativeCheckedLoopArrows (read_change read_projects)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeSmallAttachmentModels (Arrow)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u})

private abbrev checked := head P host
private abbrev original := chosen (checked P host)
abbrev code := expandedMeaning (checked P host)
private abbrev ruleAt := rule (checked P host)
private abbrev result := weakenMap (SignatureNativeExpandedPointModel.pointAttachment P host) (guardedMotion (ruleAt P host)) (ruleAt P host).result

variable (X : Pointed P host)

private abbrev pull := includeFamily (original P host) (result P host) X

private abbrev codeFamily := (code P host).endpoint.family X

private theorem exactFamily : codeFamily P host X = (expanded (checked P host)).family X :=
  congrArg (fun entry => entry.family X) (expandedMeaning_exact (checked P host))

private def intoPulled : Map X.total ((expanded (checked P host)).family X).family.total :=
  liftMap (X.family.family.reindexLift ((result P host).map X)) X.project (Map.identityMap _)
    (fun _ => rfl)

/-- Read the concrete newly classified display in the actual chosen
    native family without changing the preceding point attachment. -/
def out : Map (codeFamily P host X).family.total X.total :=
  (readSame (exactFamily P host X).symm).thenMap (pull P host X).value

def back : Map X.total (codeFamily P host X).family.total :=
  (intoPulled P host X).thenMap (readSame (exactFamily P host X))

private theorem retagCancel {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap _ := by
  cases same
  rfl

theorem out_over : (out P host X).thenMap X.project = (codeFamily P host X).family.projection :=
  (congrArg (readSame (exactFamily P host X).symm).thenMap
    (Map.equal_of_apply_eq (pull P host X).over)).trans (read_projects (exactFamily P host X).symm)

private theorem pulled_back : (intoPulled P host X).thenMap (pull P host X).value = Map.identityMap _ :=
  Map.equal_of_apply_eq fun _probe => (X.family.family.reindexLift ((result P host).map X)).lift_value _ _ rfl

private theorem pulled_out : (pull P host X).value.thenMap (intoPulled P host X) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d probe
  apply (X.family.family.reindexLift ((result P host).map X)).ext
  · rfl
  · exact congrArg (fun map => map.apply ((pull P host X).value.apply probe)) (pulled_back P host X)

theorem back_out : (back P host X).thenMap (out P host X) = Map.identityMap _ :=
  (congrArg (fun map => ((intoPulled P host X).thenMap map).thenMap (pull P host X).value)
    (retagCancel (exactFamily P host X))).trans (pulled_back P host X)

theorem out_back : (out P host X).thenMap (back P host X) = Map.identityMap _ :=
  (congrArg (fun map => ((readSame (exactFamily P host X).symm).thenMap map).thenMap (readSame (exactFamily P host X)))
    (pulled_out P host X)).trans (retagCancel (exactFamily P host X).symm)

theorem back_over : (back P host X).thenMap (codeFamily P host X).family.projection = X.project :=
  (congrArg (back P host X).thenMap (out_over P host X).symm).trans
    (congrArg (fun map => map.thenMap X.project) (back_out P host X))

variable {X} {Y : Pointed P host} (f : Arrow X Y)

theorem natural :
    ((code P host).endpoint.change f).value.thenMap (out P host Y) =
      (out P host X).thenMap f.value := by
  have first := read_change f (expandedMeaning_exact (checked P host)).symm
  exact (congrArg (fun map => map.thenMap (pull P host Y).value) first).trans
    (congrArg (readSame (exactFamily P host X).symm).thenMap
      (change_reads (original P host) (result P host) f))

section Member

private def moved {D : Shape (installed (checked P host)).paths} {F G : Endpoint D}
    (same : F = G) (motion : Motions F) (value : Morphism D (total F motion)) :
    Morphism D (total G (same ▸ motion)) := by
  cases same
  exact value

private theorem moved_out {D : Shape (installed (checked P host)).paths} {F G : Endpoint D}
    (same : F = G) (motion : Motions F) (value : Morphism D (total F motion)) (X : Pointed P host) :
    ((moved P host same motion value).map X).thenMap (readSame (congrArg (fun entry => entry.family X) same)) =
      value.map X := by
  cases same
  rfl

theorem selected_point (reflexive : Reflexive host) (X : Pointed P host) :
    ((selectedMember (checked P host) reflexive).value.map X).thenMap (out P host X) = (point P host X).value :=
  (congrArg (fun map => map.thenMap (pull P host X).value)
    (moved_out P host (expandedMeaning_exact (checked P host)).symm (expandedMotion (checked P host))
      (actualMember (checked P host)) X)).trans
    (congrArg (fun map => map.map X) (actualMember_reads (checked P host)))

end Member

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointDisplay
