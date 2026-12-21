import CubicalSignatureNativeExpandedAttachmentDownstream
import CubicalSignatureNativeCheckedLoopArrows

namespace NatCubical.Glue.Sections.SignatureNativeExpandedLoopDisplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed rule)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativePrefixGuardedCellAttachment (newLeg)
open SignatureNativeExpandedAttachmentSite
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeSmallAttachmentPrefix (guardedMotion weakenMap)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily change_reads)
open SignatureNativeCheckedLoopArrows (read_change read_projects read_injective)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)

private abbrev result := weakenMap (attachment (rule head)) (guardedMotion (rule head)) (rule head).result

variable (X : (installed head).models.Obj)

abbrev family := (expandedMeaning head).endpoint.family X
abbrev resultAt := (result head).map X

private abbrev pull := includeFamily (chosen head) (result head) X
private abbrev pulledLift := X.family.family.reindexLift (resultAt head X)

private theorem exactFamily : family head X = (expanded head).family X :=
  congrArg (fun entry => entry.family X) (expandedMeaning_exact head)

/-- A whole proof at the expanded code is over the original actual
    argument even while reading its value in the larger chosen display. -/
def out : FamilyMap (family head X).family.projection X.project (resultAt head X) where
  value := (readSame (exactFamily head X).symm).thenMap (pull head X).value
  over point := ((pull head X).over ((readSame (exactFamily head X).symm).apply point)).trans
    (congrArg (resultAt head X).apply
      (congrArg (fun map => map.apply point) (read_projects (exactFamily head X).symm)))

private theorem retagCancel {S : Context.{u}} {F G : Fibrant.{u+1,u} S} (same : F = G) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap _ := by
  cases same
  rfl

/-- The whole expanded display is the Cartesian cut of the chosen
    display. In particular its readback is unique at each original argument. -/
def outLift : (out head X).Lift where
  lift point value fits := (readSame (exactFamily head X)).apply ((pulledLift head X).lift point value fits)
  lift_parameter point value fits :=
    (congrArg (fun map => map.apply ((pulledLift head X).lift point value fits))
      (read_projects (exactFamily head X))).trans ((pulledLift head X).lift_parameter point value fits)
  lift_value point value fits := by
    let atProbe := (pulledLift head X).lift point value fits
    have cancelled : (readSame (exactFamily head X).symm).apply ((readSame (exactFamily head X)).apply atProbe) = atProbe :=
      congrArg (fun map : Map ((expanded head).family X).family.total ((expanded head).family X).family.total =>
        map.apply atProbe) (retagCancel (exactFamily head X))
    exact (congrArg (pull head X).value.apply cancelled).trans ((pulledLift head X).lift_value point value fits)
  ext {d} {first next} parameters images := by
    let read := readSame (exactFamily head X).symm
    apply read_injective (exactFamily head X).symm
    apply (pulledLift head X).ext
    · exact (congrArg (fun map => map.apply first) (read_projects (exactFamily head X).symm)).trans
        (parameters.trans (congrArg (fun map => map.apply next) (read_projects (exactFamily head X).symm)).symm)
    · exact images

section Map

variable {S : Context.{u}} (argument : Map S ((memberSite head).input.space X)) (value : Map S X.total)
  (fits : value.thenMap X.project = argument.thenMap (resultAt head X))

/-- Name an entire compact-input map by simultaneous readback of its
    parameter and its full ambient value. -/
def back : FamilyMap argument (family head X).family.projection (Map.identityMap _) where
  value := liftMap (outLift head X) argument value (fun point => congrArg (fun map => map.apply point) fits)
  over _point := (outLift head X).lift_parameter _ _ _

theorem back_out : (back head X argument value fits).value.thenMap (out head X).value = value :=
  Map.equal_of_apply_eq fun _point => (outLift head X).lift_value _ _ _

variable {argument} {first next : FamilyMap argument (family head X).family.projection (Map.identityMap _)}

theorem read_ext (same : first.value.thenMap (out head X).value = next.value.thenMap (out head X).value) :
    first = next := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (outLift head X).ext ((first.over point).trans (next.over point).symm)
    (congrArg (fun map => map.apply point) same)

end Map

variable {X} {Y : (installed head).models.Obj} (f : (installed head).models.Hom X Y)

theorem natural :
    ((expandedMeaning head).endpoint.change f).value.thenMap (out head Y).value =
      (out head X).value.thenMap f.value := by
  have first := read_change f (expandedMeaning_exact head).symm
  exact (congrArg (fun map => map.thenMap (pull head Y).value) first).trans
    (congrArg (readSame (exactFamily head X).symm).thenMap
      (change_reads (chosen head) (result head) f))

section Member

private def moved {D : Shape (installed head).paths} {F G : Endpoint D}
    (same : F = G) (motion : Motions F) (value : Morphism D (total F motion)) :
    Morphism D (total G (same ▸ motion)) := by
  cases same
  exact value

private theorem moved_out {D : Shape (installed head).paths} {F G : Endpoint D}
    (same : F = G) (motion : Motions F) (value : Morphism D (total F motion)) (X : (installed head).models.Obj) :
    ((moved head same motion value).map X).thenMap (readSame (congrArg (fun entry => entry.family X) same)) =
      value.map X := by
  cases same
  rfl

/-- The selected lexical point becomes the entire old raw constructor
    name on readback, also at nonconstant parameters and on the guard. -/
theorem selected_point (reflexive : Reflexive host) (X : (installed head).models.Obj) :
    ((selectedMember head reflexive).value.map X).thenMap (out head X).value =
      (newLeg (rule head) X.old).thenMap X.name.value :=
  (congrArg (fun map => map.thenMap (pull head X).value)
    (moved_out head (expandedMeaning_exact head).symm (expandedMotion head)
      (actualMember head) X)).trans
    (congrArg (fun map => map.map X) (actualMember_reads head))

end Member
end
end NatCubical.Glue.Sections.SignatureNativeExpandedLoopDisplay
