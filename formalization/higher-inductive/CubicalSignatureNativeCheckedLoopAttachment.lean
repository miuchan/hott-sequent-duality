import CubicalSignatureNativeCheckedPointedLoop
import CubicalSignatureNativePrefixLoopAttachmentArrows
import CubicalSignatureNativePrefixMemberIdentitySections

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed code motion loopCode endpointRead whole whole_end whole_projects)
open SignatureNativePrefixMemberIdentitySemantics
  (evaluated evaluatedProjection members members_at meaning_endpoint evaluatedIdentity)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixLoopAttachment (Loop attachment projection maps_iff)
open SignatureNativePrefixMemberIdentitySections (Lines Proofs name read read_name name_read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)

private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev pointSite := SignatureNativeCheckedPointedUniverse.finish site host
private abbrev point := endpointRead site host accepted
private abbrev display := evaluated (code site host) (motion site host)
private abbrev index := Morphism.id (pointSite site host).input
private abbrev ends := members (code site host) (motion site host) (point site host accepted) (point site host accepted)
private abbrev typed := members_at (code site host) (motion site host) (point site host accepted) (point site host accepted)

variable (X : (pointed site host).models.Obj)

abbrev arity := (pointSite site host).input.space X
private abbrev over := (evaluatedProjection (code site host) (motion site host)).map X

private theorem compared :
    (loopCode site host accepted).endpoint.family X =
      (evaluatedIdentity (code site host) (motion site host) (point site host accepted) (point site host accepted)).family X :=
  congrArg (fun entry => entry.family X)
    (meaning_endpoint (code site host) (motion site host) (point site host accepted) (point site host accepted))

private theorem read_projects {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (readSame same).thenMap first.family.projection = next.family.projection := by
  cases same
  rfl

private theorem inverse_reads {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap _ := by
  cases same
  rfl

/-- Name the actual constructor field for any full loop with its two
    prescribed endpoints over the original chosen pointed model. -/
def build (path : Lines (evaluatedProjection (code site host) (motion site host)) (index site host)
    (ends site host accepted) X) : (installed site host accepted).models.Obj where
  old := X
  value := (name (display site host) (index site host) (ends site host accepted) (typed site host accepted) X path).value.thenMap
    (readSame (compared site host accepted X))
  over := (congrArg (name (display site host) (index site host) (ends site host accepted)
    (typed site host accepted) X path).value.thenMap (read_projects (compared site host accepted X))).trans
      (Map.equal_of_apply_eq (name (display site host) (index site host) (ends site host accepted)
        (typed site host accepted) X path).over)
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

private def proofAt (Y : (installed site host accepted).models.Obj) :
    Proofs (display site host) (index site host) (ends site host accepted) (typed site host accepted) Y.old where
  value := Y.value.thenMap (readSame (compared site host accepted Y.old).symm)
  over point := congrArg (fun map => map.apply point) <|
    (congrArg Y.value.thenMap (read_projects (compared site host accepted Y.old).symm)).trans Y.over

private abbrev linesAt (Y : (installed site host accepted).models.Obj) :=
  read (display site host) (index site host) (ends site host accepted) (typed site host accepted) Y.old
    (proofAt site host accepted Y)

/-- Equipping an old model with a checked loop is exactly equipping it
    with its original full line and the two specified ends. -/
theorem build_reads (path : Lines (evaluatedProjection (code site host) (motion site host)) (index site host)
    (ends site host accepted) X) :
    (linesAt site host accepted (build site host accepted X path)).value = path.value := by
  let named := name (display site host) (index site host) (ends site host accepted) (typed site host accepted) X path
  have proofEq : proofAt site host accepted (build site host accepted X path) = named := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun map => map.apply (named.value.apply point)) (inverse_reads (compared site host accepted X))
  exact (congrArg (fun p => p.value) ((congrArg
    (read (display site host) (index site host) (ends site host accepted) (typed site host accepted) X) proofEq).trans
      (read_name (display site host) (index site host) (ends site host accepted) (typed site host accepted) X path)))

theorem whole_build (path : Lines (evaluatedProjection (code site host) (motion site host)) (index site host)
    (ends site host accepted) X) :
    whole site host accepted (build site host accepted X path) = path.value :=
  build_reads site host accepted X path

section Read

variable (Y : (installed site host accepted).models.Obj)

private def asRelative : RelativeMapHomotopy (Map.identityMap (arity site host Y.old)) (over site host Y.old) where
  line point := (whole site host accepted Y).apply point
  lineAt point := congrArg (fun map => map.apply point) (whole_projects site host accepted Y)
  natural point sub := (whole site host accepted Y).natural point sub

private def loopData : Loop (over site host Y.old) :=
  Loop.ofRelative (asRelative site host accepted Y) ((point site host accepted).value.map Y.old)
    (congrArg (fun map => map.map Y.old) (point site host accepted).sectionAt)
    (whole_end site host accepted Y)

/-- The actual third declaration names a map from the literal cubical
    loop attachment, over its original parameter shape. -/
def attachmentMap :
    FamilyMap (projection (arity site host Y.old)) (over site host Y.old) (Map.identityMap _) :=
  (loopData site host accepted Y).name

theorem attachment_whole :
    (Loop.read (attachmentMap site host accepted Y)).asRelative = asRelative site host accepted Y :=
  (congrArg Loop.asRelative (Loop.read_name (loopData site host accepted Y))).trans
    (Loop.asRelative_ofRelative (asRelative site host accepted Y) ((point site host accepted).value.map Y.old)
      (congrArg (fun map => map.map Y.old) (point site host accepted).sectionAt) (whole_end site host accepted Y))

theorem attachment_point :
    (Loop.read (attachmentMap site host accepted Y)).point = ((point site host accepted).value.map Y.old) :=
  congrArg Loop.point (Loop.read_name (loopData site host accepted Y))

private theorem rebuild_value :
    (build site host accepted Y.old (linesAt site host accepted Y)).value = Y.value := by
  let original := proofAt site host accepted Y
  have named := name_read (display site host) (index site host) (ends site host accepted) (typed site host accepted) Y.old original
  exact (congrArg (fun proof => proof.value.thenMap (readSame (compared site host accepted Y.old))) named).trans
    (congrArg Y.value.thenMap (inverse_reads (compared site host accepted Y.old).symm))

private theorem model_ext {X Y : (installed site host accepted).models.Obj}
    (old : X.old = Y.old) (value : HEq X.value Y.value) : X = Y := by
  cases X
  cases Y
  cases old
  cases value
  rfl

/-- Returning through the actual proof decoder restores the same loop
    model over the same pointed prefix. -/
theorem rebuild :
    build site host accepted Y.old (linesAt site host accepted Y) = Y :=
  model_ext site host accepted rfl (heq_of_eq (rebuild_value site host accepted Y))

end Read

section Write

variable (map : FamilyMap (projection (arity site host X)) (over site host X) (Map.identityMap _))
  (samePoint : (Loop.read map).point = ((point site host accepted).value.map X))

private def fromMapLines :
    Lines (evaluatedProjection (code site host) (motion site host)) (index site host) (ends site host accepted) X where
  value := ⟨(Loop.read map).asRelative.line, (Loop.read map).asRelative.natural⟩
  signed side := ((Loop.read map).relative_end side).trans (by cases side <;> exact samePoint)
  project := Map.equal_of_apply_eq (Loop.read map).asRelative.lineAt

/-- Every map under the fixed attachment that reads the original point
    is realized by the checked loop binder. -/
def fromAttachment : (installed site host accepted).models.Obj :=
  build site host accepted X (fromMapLines site host accepted X map samePoint)

theorem fromAttachment_whole :
    whole site host accepted (fromAttachment site host accepted X map samePoint) =
      ⟨(Loop.read map).asRelative.line, (Loop.read map).asRelative.natural⟩ :=
  whole_build site host accepted X (fromMapLines site host accepted X map samePoint)

theorem attachment_from :
    attachmentMap site host accepted (fromAttachment site host accepted X map samePoint) = map := by
  let written := fromAttachment site host accepted X map samePoint
  have wholeProof : asRelative site host accepted written = (Loop.read map).asRelative := by
    have values := fromAttachment_whole site host accepted X map samePoint
    have lines : @(asRelative site host accepted written).line = @(Loop.read map).asRelative.line :=
      funext fun d => funext fun point => congrArg (fun result => result.apply (d := d) point) values
    generalize asRelative site host accepted written = first at lines ⊢
    generalize (Loop.read map).asRelative = next at lines ⊢
    cases first
    cases next
    cases lines
    rfl
  have sameLine : (Loop.read (attachmentMap site host accepted written)).asRelative = (Loop.read map).asRelative :=
    (attachment_whole site host accepted written).trans wholeProof
  let first := Loop.read (attachmentMap site host accepted written)
  let next := Loop.read map
  have mapped : first.name.value = next.name.value :=
    (maps_iff (Map.identityMap (arity site host X)) (Map.identityMap _) first next).2
      (Map.equal_of_apply_eq fun point => congrArg (fun rel => rel.line point) sameLine)
  exact (Loop.name_read _).symm.trans ((FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun name => name.apply point) mapped).trans (Loop.name_read _))

end Write
end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopAttachment
