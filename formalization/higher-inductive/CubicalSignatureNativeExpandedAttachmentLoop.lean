import CubicalSignatureNativeExpandedAttachmentIdentity
import CubicalSignatureNativeCheckedLoopArrows
import CubicalSignatureNativePrefixMemberIdentitySections

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentLoop

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativeExpandedAttachmentSite (memberSite expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentDownstream (Reflexive selectedMember)
open SignatureNativeExpandedAttachmentIdentity
open SignatureNativePrefixMemberIdentitySemantics
  (evaluated evaluatedProjection evaluatedIdentity evaluatedProofLine members members_at meaning_endpoint proofLine_change)
open SignatureNativePrefixMemberIdentitySections (Lines Proofs name read read_name name_read proof_ext)
open SignatureNativePrefixLoopAttachment (Loop mapAlong maps_iff)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_change read_injective)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (reflexive : Reflexive host)

private abbrev code := expandedMeaning head
private abbrev motion := expandedMeaning_motion head
private abbrev point := selectedMember head reflexive
private abbrev over := evaluatedProjection (code head) (motion head)
private abbrev shown := evaluated (code head) (motion head)
private abbrev index := Morphism.id (memberSite head).input
private abbrev ends := members (code head) (motion head) (point head reflexive) (point head reflexive)
private abbrev typed := members_at (code head) (motion head) (point head reflexive) (point head reflexive)

variable (X : (installed head).models.Obj)

abbrev RawLoop :=
  { data : Loop ((over head).map X) // data.point = (point head reflexive).value.map X }

private abbrev Data := Lines (over head) (index head) (ends head reflexive) X
private abbrev Code := identity head reflexive

private def toLines (data : RawLoop head reflexive X) : Data head reflexive X where
  value := ⟨data.val.asRelative.line, data.val.asRelative.natural⟩
  signed side := (data.val.relative_end side).trans (by cases side <;> exact data.property)
  project := Map.equal_of_apply_eq data.val.asRelative.lineAt

private def asLine (data : Data head reflexive X) : RelativeMapHomotopy (Map.identityMap _) ((over head).map X) :=
  ⟨data.value.apply, (fun probe => congrArg (fun map => map.apply probe) data.project), data.value.natural⟩

private def fromLines (data : Data head reflexive X) : RawLoop head reflexive X :=
  ⟨Loop.ofRelative (asLine head reflexive X data) ((point head reflexive).value.map X)
    (congrArg (fun map => map.map X) (point head reflexive).sectionAt) (fun side => by cases side <;> exact data.signed _), rfl⟩

private theorem from_to_lines (data : RawLoop head reflexive X) : fromLines head reflexive X (toLines head reflexive X data) = data := by
  apply Subtype.ext
  apply Loop.ext
  · exact data.property.symm
  · have reads := congrArg (fun loop : Loop ((over head).map X) => loop.line)
      (Loop.ofRelative_asRelative data.val)
    exact (Map.equal_of_apply_eq fun _ => rfl).trans reads

private theorem to_from_lines (data : Data head reflexive X) : toLines head reflexive X (fromLines head reflexive X data) = data := by
  apply Lines.ext
  apply Map.equal_of_apply_eq
  intro d point
  change (fromLines head reflexive X data).val.asRelative.line point = (asLine head reflexive X data).line point
  unfold fromLines
  exact congrArg (fun line : RelativeMapHomotopy (Map.identityMap _) ((over head).map X) => line.line point)
    (Loop.asRelative_ofRelative (asLine head reflexive X data) _ _ _)

private theorem compare : (Code head reflexive).endpoint.family X =
    (evaluatedIdentity (code head) (motion head) (point head reflexive) (point head reflexive)).family X :=
  congrArg (fun entry => entry.family X) (meaning_endpoint (code head) (motion head) (point head reflexive) (point head reflexive))

private theorem read_projects {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (readSame same).thenMap first.family.projection = next.family.projection := by
  cases same
  rfl

private theorem inverse_reads {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap _ := by
  cases same
  rfl

/-- An arbitrary full loop about the actual chosen constructor is
    named in the true continued native prefix. -/
def fromLoop (supported : P.Supported head.result) (data : RawLoop head reflexive X) :
    (next head reflexive supported).models.Obj where
  old := X
  value := (name (shown head) (index head) (ends head reflexive) (typed head reflexive) X
    (toLines head reflexive X data)).value.thenMap (readSame (compare head reflexive X))
  over := (congrArg (fun map =>
    (name (shown head) (index head) (ends head reflexive) (typed head reflexive) X
      (toLines head reflexive X data)).value.thenMap map) (read_projects (compare head reflexive X))).trans
        (Map.equal_of_apply_eq (name (shown head) (index head) (ends head reflexive) (typed head reflexive) X
          (toLines head reflexive X data)).over)
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

variable {X} (supported : P.Supported head.result)
variable (Y : (next head reflexive supported).models.Obj)

private def proof : Proofs (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old where
  value := Y.value.thenMap (readSame (compare head reflexive Y.old).symm)
  over probe := congrArg (fun map => map.apply probe)
    ((congrArg Y.value.thenMap (read_projects (compare head reflexive Y.old).symm)).trans Y.over)

/-- Every actual newly installed compact proof recovers the original
    point and complete relative loop. -/
def toLoop : RawLoop head reflexive Y.old :=
  fromLines head reflexive Y.old
    (read (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old (proof head reflexive supported Y))

theorem to_from (data : RawLoop head reflexive X) :
    toLoop head reflexive supported (fromLoop head reflexive X supported data) = data := by
  let named := name (shown head) (index head) (ends head reflexive) (typed head reflexive) X (toLines head reflexive X data)
  have same : proof head reflexive supported (fromLoop head reflexive X supported data) = named := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun map => map.apply (named.value.apply point)) (inverse_reads (compare head reflexive X))
  change fromLines head reflexive X
    (read (shown head) (index head) (ends head reflexive) (typed head reflexive) X
      (proof head reflexive supported (fromLoop head reflexive X supported data))) = data
  exact (congrArg (fun proof => fromLines head reflexive X
    (read (shown head) (index head) (ends head reflexive) (typed head reflexive) X proof)) same).trans
      ((congrArg (fromLines head reflexive X) (read_name (shown head) (index head) (ends head reflexive)
        (typed head reflexive) X (toLines head reflexive X data))).trans (from_to_lines head reflexive X data))

private theorem model_ext {A Z : (next head reflexive supported).models.Obj}
    (old : A.old = Z.old) (value : HEq A.value Z.value) : A = Z := by
  cases A
  cases Z
  cases old
  cases value
  rfl

set_option maxHeartbeats 800000 in
theorem from_to : fromLoop head reflexive Y.old supported (toLoop head reflexive supported Y) = Y := by
  let lines := read (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old
    (proof head reflexive supported Y)
  let write : Data head reflexive Y.old → Map _ _ := fun read =>
    (name (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old read).value.thenMap
      (readSame (compare head reflexive Y.old))
  have compared : write lines = Y.value :=
    (congrArg (fun value => value.value.thenMap (readSame (compare head reflexive Y.old)))
      (name_read (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old
        (proof head reflexive supported Y))).trans (congrArg Y.value.thenMap (inverse_reads (compare head reflexive Y.old).symm))
  exact model_ext head reflexive supported rfl (heq_of_eq
    ((congrArg write (to_from_lines head reflexive Y.old lines)).trans compared))

section Arrows

private abbrev observe (X : (installed head).models.Obj) :=
  (readSame (compare head reflexive X).symm).thenMap
    (evaluatedProofLine (code head) (motion head) (point head reflexive) (point head reflexive) X)

private theorem observe_change {A Z : (installed head).models.Obj} (f : (installed head).models.Hom A Z) :
    ((Code head reflexive).endpoint.change f).value.thenMap (observe head reflexive Z) =
      (observe head reflexive A).thenMap (applyPaths ((code head).endpoint.change f).value) :=
  (congrArg (fun map => map.thenMap (evaluatedProofLine (code head) (motion head)
    (point head reflexive) (point head reflexive) Z))
    (read_change f (meaning_endpoint (code head) (motion head) (point head reflexive) (point head reflexive)).symm)).trans
    (congrArg (readSame (compare head reflexive A).symm).thenMap
      (proofLine_change (shown head) (index head) (ends head reflexive) (typed head reflexive) f))

private theorem observe_ext (X : (installed head).models.Obj) {d : Nat}
    {first last : ((Code head reflexive).endpoint.family X).family.total.At d}
    (base : ((Code head reflexive).endpoint.family X).family.projection.apply first =
      ((Code head reflexive).endpoint.family X).family.projection.apply last)
    (line : (observe head reflexive X).apply first = (observe head reflexive X).apply last) : first = last := by
  apply read_injective (compare head reflexive X).symm
  apply proof_ext (shown head) (index head) (ends head reflexive) (typed head reflexive) X
  · exact (congrArg (fun map => map.apply first) (read_projects (compare head reflexive X).symm)).trans
      (base.trans (congrArg (fun map => map.apply last) (read_projects (compare head reflexive X).symm)).symm)
  · exact line

private theorem whole_loop :
    (toLoop head reflexive supported Y).val.pathMap = Y.value.thenMap (observe head reflexive Y.old) := by
  let lines := read (shown head) (index head) (ends head reflexive) (typed head reflexive) Y.old
    (proof head reflexive supported Y)
  exact congrArg Lines.value (to_from_lines head reflexive Y.old lines)

variable {Y} {Z : (next head reflexive supported).models.Obj}
  (f : (installed head).models.Hom Y.old Z.old)

private theorem whole_iff :
    (Y.value.thenMap ((Code head reflexive).endpoint.change f).value =
      ((memberSite head).input.change f).thenMap Z.value) ↔
    ((Y.value.thenMap (observe head reflexive Y.old)).thenMap (applyPaths ((code head).endpoint.change f).value) =
      ((memberSite head).input.change f).thenMap (Z.value.thenMap (observe head reflexive Z.old))) := by
  have compared := congrArg Y.value.thenMap (observe_change head reflexive f)
  constructor
  · intro preservation
    exact compared.symm.trans (congrArg (fun map => map.thenMap (observe head reflexive Z.old)) preservation)
  · intro trajectory
    apply Map.equal_of_apply_eq
    intro d point
    let cut := (memberSite head).input.change f
    apply observe_ext head reflexive Z.old
    · exact (((Code head reflexive).endpoint.change f).over (Y.value.apply point)).trans
        ((congrArg cut.apply (congrArg (fun map => map.apply point) Y.over)).trans
          (congrArg (fun map => map.apply (cut.apply point)) Z.over).symm)
    · exact congrArg (fun map => map.apply point) (compared.trans trajectory)

/-- An arrow of these actual checked models is exactly a map with the
    two complete named loops commuting over its original arity change. -/
theorem preserves_iff :
    (Y.value.thenMap ((Code head reflexive).endpoint.change f).value =
      ((memberSite head).input.change f).thenMap Z.value) ↔
    ((toLoop head reflexive supported Y).val.name.value.thenMap ((code head).endpoint.change f).value =
      (mapAlong ((memberSite head).input.change f)).value.thenMap (toLoop head reflexive supported Z).val.name.value) := by
  have compared := maps_iff ((memberSite head).input.change f) ((code head).endpoint.change f).value
    (toLoop head reflexive supported Y).val (toLoop head reflexive supported Z).val
  have source := congrArg (fun map => map.thenMap (applyPaths ((code head).endpoint.change f).value))
    (whole_loop head reflexive supported Y)
  have target := congrArg ((memberSite head).input.change f).thenMap (whole_loop head reflexive supported Z)
  let selects := whole_iff head reflexive supported f
  exact ⟨fun strict => compared.mpr (source.trans ((selects.mp strict).trans target.symm)),
    fun triangle => selects.mpr (source.symm.trans ((compared.mp triangle).trans target))⟩

end Arrows

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentLoop
