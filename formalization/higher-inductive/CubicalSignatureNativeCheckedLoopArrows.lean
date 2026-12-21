import CubicalSignatureNativeCheckedLoopAttachment

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopArrows

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed code motion loopCode endpointRead whole)
open SignatureNativeCheckedLoopAttachment (attachmentMap attachment_whole)
open SignatureNativePrefixLoopAttachment (Loop mapAlong maps_iff)
open SignatureNativePrefixMemberIdentitySemantics (evaluated members members_at evaluatedIdentity evaluatedProjection
  evaluatedProofLine meaning_endpoint proofLine_change)
open SignatureNativePrefixMemberIdentitySections (proof_ext)
open SignatureNativePrefixGuardedEndpoints (Arrow)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths)

universe u x y

noncomputable section

section Coordinates

variable {A : Context.{u}} {L R : Fibrant.{u+1,u} A} (same : L = R)

theorem read_projects :
    (readSame same).thenMap L.family.projection = R.family.projection := by
  cases same
  rfl

theorem read_injective {d : Nat} {first next : R.family.total.At d}
    (equal : (readSame same).apply first = (readSame same).apply next) : first = next := by
  cases same
  exact equal

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {D E : Endpoint S} {X Y : C.Obj} (f : C.Hom X Y)

theorem read_change (same : D = E) :
    (E.change f).value.thenMap (readSame (congrArg (fun T => T.family Y) same)) =
      (readSame (congrArg (fun T => T.family X) same)).thenMap (D.change f).value := by
  cases same
  rfl

end Coordinates

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)

private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev argument := (SignatureNativeCheckedPointedUniverse.finish site host).input
private abbrev atPoint := endpointRead site host accepted
private abbrev compact := evaluatedIdentity (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted)
private abbrev moveBase := Morphism.id (argument site host)
private abbrev ends := members (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted)
private abbrev typed := members_at (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted)
private abbrev display := evaluated (code site host) (motion site host)
private abbrev named := (loopCode site host accepted).endpoint

private theorem chosen : compact site host accepted = named site host accepted :=
  (meaning_endpoint (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted)).symm

private abbrev label (X : (pointed site host).models.Obj) :=
  readSame (congrArg (fun T => T.family X) (chosen site host accepted))

private abbrev observeAt (X : (pointed site host).models.Obj) :=
  (label site host accepted X).thenMap
    (evaluatedProofLine (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted) X)

private theorem observe_change {X Y : (pointed site host).models.Obj} (f : (pointed site host).models.Hom X Y) :
    ((named site host accepted).change f).value.thenMap (observeAt site host accepted Y) =
      (observeAt site host accepted X).thenMap (applyPaths (((code site host).endpoint.change f).value)) := by
  let old := evaluatedProofLine (code site host) (motion site host) (atPoint site host accepted) (atPoint site host accepted) Y
  exact (congrArg (fun map => map.thenMap old) (read_change f (chosen site host accepted))).trans
    (congrArg (label site host accepted X).thenMap (proofLine_change (display site host) (moveBase site host)
      (ends site host accepted) (typed site host accepted) f))

private theorem observe_ext (X : (pointed site host).models.Obj) {d : Nat}
    {first next : ((named site host accepted).family X).family.total.At d}
    (atBase : ((named site host accepted).family X).family.projection.apply first =
      ((named site host accepted).family X).family.projection.apply next)
    (atLine : (observeAt site host accepted X).apply first = (observeAt site host accepted X).apply next) : first = next := by
  apply read_injective (congrArg (fun T => T.family X) (chosen site host accepted))
  apply proof_ext (display site host) (moveBase site host) (ends site host accepted) (typed site host accepted) X
  · have projects := read_projects (congrArg (fun T => T.family X) (chosen site host accepted))
    exact (congrArg (fun map => map.apply first) projects).trans
      (atBase.trans (congrArg (fun map => map.apply next) projects).symm)
  · exact atLine

variable {X Y : (installed site host accepted).models.Obj} (f : (pointed site host).models.Hom X.old Y.old)

/-- A pointed model map preserves the strict loop field exactly when its
    whole underlying line agrees over the original change of arity. -/
theorem preserves_iff :
    (X.value.thenMap (((named site host accepted).change f).value) =
      ((argument site host).change f).thenMap Y.value) ↔
    ((whole site host accepted X).thenMap (applyPaths (((code site host).endpoint.change f).value)) =
      ((argument site host).change f).thenMap (whole site host accepted Y)) := by
  have compared := congrArg X.value.thenMap (observe_change site host accepted f)
  constructor
  · intro strict
    exact compared.symm.trans (congrArg (fun map => map.thenMap (observeAt site host accepted Y.old)) strict)
  · intro preserved
    apply Map.equal_of_apply_eq
    intro d point
    let base := (argument site host).change f
    have earlier := congrArg (fun map => map.apply point) X.over
    have later := congrArg (fun map => map.apply (base.apply point)) Y.over
    apply observe_ext site host accepted Y.old
    · exact (((named site host accepted).change f).over (X.value.apply point)).trans
        ((congrArg base.apply earlier).trans later.symm)
    · exact congrArg (fun map => map.apply point) (compared.trans preserved)

/-- Construct the actual guarded arrow from its ordinary pointed map and
    preservation of the complete checked line. -/
def ofWhole (preserved :
    (whole site host accepted X).thenMap (applyPaths (((code site host).endpoint.change f).value)) =
      ((argument site host).change f).thenMap (whole site host accepted Y)) :
    (installed site host accepted).models.Hom X Y :=
  ⟨f, (preserves_iff site host accepted f).2 preserved⟩

theorem readsWhole (arrow : (installed site host accepted).models.Hom X Y) :
    (whole site host accepted X).thenMap (applyPaths (((code site host).endpoint.change arrow.old).value)) =
      ((argument site host).change arrow.old).thenMap (whole site host accepted Y) :=
  (preserves_iff site host accepted arrow.old).1 arrow.preserves

variable (A : (installed site host accepted).models.Obj)

private theorem full_read :
    (Loop.read (attachmentMap site host accepted A)).pathMap = whole site host accepted A :=
  Map.equal_of_apply_eq fun point => congrArg (fun rel => rel.line point) (attachment_whole site host accepted A)

variable {A}

/-- The triangle under the actual attached loop precisely detects
    strict preservation of the third checked declaration. -/
theorem attachment_iff :
    (X.value.thenMap (((named site host accepted).change f).value) =
      ((argument site host).change f).thenMap Y.value) ↔
    ((attachmentMap site host accepted X).value.thenMap ((code site host).endpoint.change f).value =
      (mapAlong ((argument site host).change f)).value.thenMap (attachmentMap site host accepted Y).value) := by
  let first := attachmentMap site host accepted X
  let next := attachmentMap site host accepted Y
  let cap := ((argument site host).change f)
  let move := ((code site host).endpoint.change f).value
  have left := congrArg (fun map => map.value.thenMap move) (Loop.name_read first)
  have right := congrArg (fun map => (mapAlong cap).value.thenMap map.value) (Loop.name_read next)
  have wholeLeft := congrArg (fun read => read.thenMap (applyPaths move)) (full_read site host accepted X)
  have wholeRight := congrArg cap.thenMap (full_read site host accepted Y)
  let reads := maps_iff cap move (Loop.read first) (Loop.read next)
  constructor
  · intro strict
    have lines := (preserves_iff site host accepted f).1 strict
    exact left.symm.trans ((reads.2 (wholeLeft.trans (lines.trans wholeRight.symm))).trans right)
  · intro square
    have lines := reads.1 (left.trans (square.trans right.symm))
    exact (preserves_iff site host accepted f).2 (wholeLeft.symm.trans (lines.trans wholeRight))

/-- An attachment triangle over a pointed map constructs the actual
    strict arrow of the original three-declaration telescope. -/
def ofAttachment (square :
    (attachmentMap site host accepted X).value.thenMap ((code site host).endpoint.change f).value =
      (mapAlong ((argument site host).change f)).value.thenMap (attachmentMap site host accepted Y).value) :
    (installed site host accepted).models.Hom X Y :=
  ⟨f, (attachment_iff site host accepted f).2 square⟩

theorem readsAttachment (arrow : (installed site host accepted).models.Hom X Y) :
    (attachmentMap site host accepted X).value.thenMap ((code site host).endpoint.change arrow.old).value =
      (mapAlong ((argument site host).change arrow.old)).value.thenMap (attachmentMap site host accepted Y).value :=
  (attachment_iff site host accepted arrow.old).1 arrow.preserves

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopArrows
