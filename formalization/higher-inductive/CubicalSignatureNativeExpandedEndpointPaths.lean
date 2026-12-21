import CubicalSignatureNativeExpandedEndpointIdentity
import CubicalSignatureNativePointedCubeCurrying
import CubicalSignatureNativePrefixMemberIdentitySections
import CubicalSignatureNativeCheckedLoopArrows
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.SignatureNativeExpandedEndpointPaths

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativeExpandedAttachmentSite (memberSite expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedEndpointIdentity (identity next)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated evaluatedProjection evaluatedIdentity evaluatedProofLine members members_at meaning_endpoint proofLine_change)
open SignatureNativePrefixMemberIdentitySections (Lines Proofs name read read_name name_read proof_ext)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePointedCubeCurrying (LineMap nameLine readLine nameLine_end readLine_end read_nameLine name_readLine)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects read_change read_injective)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

open BrownMappingPaths (paths applyPaths)
open BoundSides (CubeSub)

universe u v
noncomputable section
set_option maxHeartbeats 850000

private def pathOfMap {A E : Context.{u}} (f : Map (Cylinder A) E) : Map A (paths E) :=
  ⟨(SignatureNativeCodeLinePullbacks.readLine f).value, (SignatureNativeCodeLinePullbacks.readLine f).natural⟩

private theorem pathOfMap_injective {A E : Context.{u}} {f g : Map (Cylinder A) E}
    (same : pathOfMap f = pathOfMap g) : f = g := by
  have sameNamed : SignatureNativeCodeLinePullbacks.nameLine (SignatureNativeCodeLinePullbacks.readLine f) =
      SignatureNativeCodeLinePullbacks.nameLine (SignatureNativeCodeLinePullbacks.readLine g) := by
    apply Map.equal_of_apply_eq
    rintro d ⟨arg, phase⟩
    induction phase using Quot.ind with
    | mk clock =>
      exact congrArg (fun map : Map A (paths E) => E.restrict (map.apply arg) (substituteNewest (clock 0))) same
  exact (SignatureNativeCodeLinePullbacks.name_readLine f).symm.trans
    (sameNamed.trans (SignatureNativeCodeLinePullbacks.name_readLine g))

private theorem pathOfMap_post {A E T : Context.{u}} (f : Map (Cylinder A) E) (g : Map E T) :
    pathOfMap (f.thenMap g) = (pathOfMap f).thenMap (applyPaths g) := rfl

private theorem pathOfMap_pre {A C E : Context.{u}} (base : Map A C) (f : Map (Cylinder C) E) :
    pathOfMap ((cylinderMap base).thenMap f) = base.thenMap (pathOfMap f) :=
  Map.equal_of_apply_eq fun probe =>
    congrArg (fun pt => f.apply (pt, Quot.mk _ (fun _ => .literal 0 true))) (base.natural probe CubeSub.weaken).symm

private theorem cylinder_preserves {A C E T : Context.{u}} (base : Map A C) (value : Map E T)
    (first : Map (Cylinder A) E) (last : Map (Cylinder C) T) :
    first.thenMap value = (cylinderMap base).thenMap last ↔
      (pathOfMap first).thenMap (applyPaths value) = base.thenMap (pathOfMap last) :=
  ⟨fun same => (pathOfMap_post first value).symm.trans
      ((congrArg pathOfMap same).trans (pathOfMap_pre base last)),
    fun same => pathOfMap_injective ((pathOfMap_post first value).trans
      (same.trans (pathOfMap_pre base last).symm))⟩

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)

private abbrev code := expandedMeaning head
private abbrev motion := expandedMeaning_motion head
private abbrev over := evaluatedProjection (code head) (motion head)
private abbrev shown := evaluated (code head) (motion head)
private abbrev index := Morphism.id (memberSite head).input
abbrev ends := members (code head) (motion head) lower upper
private abbrev typed := members_at (code head) (motion head) lower upper

variable (X : (installed head).models.Obj)

private abbrev target := (over head).map X

/-- A literal cylinder name at the selected expanded display which
    retains both original checked signed endpoint reads. -/
abbrev RawPath :=
  { data : LineMap (Map.identityMap _) (target head X) //
    ∀ side, (endpointMap ((memberSite head).input.space X) side).thenMap data.value = (ends head lower upper side).map X }

private abbrev Data := Lines (over head) (index head) (ends head lower upper) X
private abbrev Code := identity head lower upper

private def toLines (data : RawPath head lower upper X) : Data head lower upper X where
  value := ⟨(readLine data.val).line, (readLine data.val).natural⟩
  signed side := (congrArg FamilyMap.value (readLine_end data.val side)).trans (data.property side)
  project := Map.equal_of_apply_eq (readLine data.val).lineAt

private def asLine (data : Data head lower upper X) : RelativeMapHomotopy (Map.identityMap _) (target head X) :=
  ⟨data.value.apply, (fun probe => congrArg (fun map => map.apply probe) data.project), data.value.natural⟩

private def fromLines (data : Data head lower upper X) : RawPath head lower upper X :=
  ⟨nameLine (asLine head lower upper X data), fun side =>
    (congrArg FamilyMap.value (nameLine_end (asLine head lower upper X data) side)).trans (data.signed side)⟩

private theorem from_to_lines (data : RawPath head lower upper X) :
    fromLines head lower upper X (toLines head lower upper X data) = data :=
  Subtype.ext (name_readLine data.val)

private theorem to_from_lines (data : Data head lower upper X) :
    toLines head lower upper X (fromLines head lower upper X data) = data := by
  apply Lines.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun line : RelativeMapHomotopy (Map.identityMap _) (target head X) => line.line point)
    (read_nameLine (asLine head lower upper X data))

private theorem compare : (Code head lower upper).endpoint.family X =
    (evaluatedIdentity (code head) (motion head) lower upper).family X :=
  congrArg (fun entry => entry.family X) (meaning_endpoint (code head) (motion head) lower upper)

private theorem inverse_reads {A : Context.{u}} {first last : Fibrant.{u+1,u} A} (same : first = last) :
    (readSame same).thenMap (readSame same.symm) = Map.identityMap _ := by
  cases same
  rfl

/-- The actual checked identity field names the whole cylinder over its
    original parameter, using the two independently checked boundary maps. -/
def fromPath (supported : P.Supported head.result) (data : RawPath head lower upper X) :
    (next head lower upper supported).models.Obj where
  old := X
  value := (name (shown head) (index head) (ends head lower upper) (typed head lower upper) X
    (toLines head lower upper X data)).value.thenMap (readSame (compare head lower upper X))
  over := (congrArg (fun map =>
    (name (shown head) (index head) (ends head lower upper) (typed head lower upper) X
      (toLines head lower upper X data)).value.thenMap map) (read_projects (compare head lower upper X))).trans
        (Map.equal_of_apply_eq (name (shown head) (index head) (ends head lower upper) (typed head lower upper) X
          (toLines head lower upper X data)).over)
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

variable {X} (supported : P.Supported head.result)
variable (Y : (next head lower upper supported).models.Obj)

private def proof : Proofs (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old where
  value := Y.value.thenMap (readSame (compare head lower upper Y.old).symm)
  over probe := congrArg (fun map => map.apply probe)
    ((congrArg Y.value.thenMap (read_projects (compare head lower upper Y.old).symm)).trans Y.over)

/-- A compact checked proof decodes to its original whole cylinder
    and recovers the actual lower and upper endpoint expressions. -/
def toPath : RawPath head lower upper Y.old :=
  fromLines head lower upper Y.old
    (read (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old (proof head lower upper supported Y))

theorem to_from (data : RawPath head lower upper X) :
    toPath head lower upper supported (fromPath head lower upper X supported data) = data := by
  let named := name (shown head) (index head) (ends head lower upper) (typed head lower upper) X (toLines head lower upper X data)
  have same : proof head lower upper supported (fromPath head lower upper X supported data) = named := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun map => map.apply (named.value.apply point)) (inverse_reads (compare head lower upper X))
  change fromLines head lower upper X
    (read (shown head) (index head) (ends head lower upper) (typed head lower upper) X
      (proof head lower upper supported (fromPath head lower upper X supported data))) = data
  exact (congrArg (fun proof => fromLines head lower upper X
    (read (shown head) (index head) (ends head lower upper) (typed head lower upper) X proof)) same).trans
      ((congrArg (fromLines head lower upper X) (read_name (shown head) (index head) (ends head lower upper)
        (typed head lower upper) X (toLines head lower upper X data))).trans (from_to_lines head lower upper X data))

private theorem model_ext {A Z : (next head lower upper supported).models.Obj}
    (old : A.old = Z.old) (value : HEq A.value Z.value) : A = Z := by
  cases A
  cases Z
  cases old
  cases value
  rfl

theorem from_to : fromPath head lower upper Y.old supported (toPath head lower upper supported Y) = Y := by
  let lines := read (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old
    (proof head lower upper supported Y)
  let write : Data head lower upper Y.old → Map _ _ := fun read =>
    (name (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old read).value.thenMap
      (readSame (compare head lower upper Y.old))
  have compared : write lines = Y.value :=
    (congrArg (fun value => value.value.thenMap (readSame (compare head lower upper Y.old)))
      (name_read (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old
        (proof head lower upper supported Y))).trans (congrArg Y.value.thenMap (inverse_reads (compare head lower upper Y.old).symm))
  exact model_ext head lower upper supported rfl (heq_of_eq
    ((congrArg write (to_from_lines head lower upper Y.old lines)).trans compared))

section Arrows

private abbrev observe (X : (installed head).models.Obj) :=
  (readSame (compare head lower upper X).symm).thenMap
    (evaluatedProofLine (code head) (motion head) lower upper X)

private theorem observe_change {A Z : (installed head).models.Obj} (f : (installed head).models.Hom A Z) :
    ((Code head lower upper).endpoint.change f).value.thenMap (observe head lower upper Z) =
      (observe head lower upper A).thenMap (applyPaths ((code head).endpoint.change f).value) :=
  (congrArg (fun map => map.thenMap (evaluatedProofLine (code head) (motion head)
    lower upper Z))
    (read_change f (meaning_endpoint (code head) (motion head) lower upper).symm)).trans
    (congrArg (readSame (compare head lower upper A).symm).thenMap
      (proofLine_change (shown head) (index head) (ends head lower upper) (typed head lower upper) f))

private theorem observe_ext (X : (installed head).models.Obj) {d : Nat}
    {first last : ((Code head lower upper).endpoint.family X).family.total.At d}
    (base : ((Code head lower upper).endpoint.family X).family.projection.apply first =
      ((Code head lower upper).endpoint.family X).family.projection.apply last)
    (line : (observe head lower upper X).apply first = (observe head lower upper X).apply last) : first = last := by
  apply read_injective (compare head lower upper X).symm
  apply proof_ext (shown head) (index head) (ends head lower upper) (typed head lower upper) X
  · exact (congrArg (fun map => map.apply first) (read_projects (compare head lower upper X).symm)).trans
      (base.trans (congrArg (fun map => map.apply last) (read_projects (compare head lower upper X).symm)).symm)
  · exact line

private theorem whole_path :
    pathOfMap (toPath head lower upper supported Y).val.value =
      Y.value.thenMap (observe head lower upper Y.old) := by
  let lines := read (shown head) (index head) (ends head lower upper) (typed head lower upper) Y.old
    (proof head lower upper supported Y)
  exact congrArg Lines.value (to_from_lines head lower upper Y.old lines)

variable {Y} {Z : (next head lower upper supported).models.Obj}
  (f : (installed head).models.Hom Y.old Z.old)

private theorem whole_iff :
    (Y.value.thenMap ((Code head lower upper).endpoint.change f).value =
      ((memberSite head).input.change f).thenMap Z.value) ↔
    ((Y.value.thenMap (observe head lower upper Y.old)).thenMap (applyPaths ((code head).endpoint.change f).value) =
      ((memberSite head).input.change f).thenMap (Z.value.thenMap (observe head lower upper Z.old))) := by
  have compared := congrArg Y.value.thenMap (observe_change head lower upper f)
  constructor
  · intro preservation
    exact compared.symm.trans (congrArg (fun map => map.thenMap (observe head lower upper Z.old)) preservation)
  · intro trajectory
    apply Map.equal_of_apply_eq
    intro d point
    let cut := (memberSite head).input.change f
    apply observe_ext head lower upper Z.old
    · exact (((Code head lower upper).endpoint.change f).over (Y.value.apply point)).trans
        ((congrArg cut.apply (congrArg (fun map => map.apply point) Y.over)).trans
          (congrArg (fun map => map.apply (cut.apply point)) Z.over).symm)
    · exact congrArg (fun map => map.apply point) (compared.trans trajectory)

/-- A strict checked arrow preserves the compact field exactly when
    its original whole cylinder name is preserved. -/
theorem preserves_iff :
    (Y.value.thenMap ((Code head lower upper).endpoint.change f).value =
      ((memberSite head).input.change f).thenMap Z.value) ↔
    ((toPath head lower upper supported Y).val.value.thenMap ((code head).endpoint.change f).value =
      (cylinderMap ((memberSite head).input.change f)).thenMap (toPath head lower upper supported Z).val.value) := by
  let input := (memberSite head).input.change f
  let move := ((code head).endpoint.change f).value
  have comparison := cylinder_preserves input move
    (toPath head lower upper supported Y).val.value (toPath head lower upper supported Z).val.value
  have source := congrArg (fun map => map.thenMap (applyPaths move)) (whole_path head lower upper supported Y)
  have target := congrArg input.thenMap (whole_path head lower upper supported Z)
  let check := whole_iff head lower upper supported f
  exact ⟨fun selected => comparison.mpr (source.trans ((check.mp selected).trans target.symm)),
    fun preserves => check.mpr (source.symm.trans ((comparison.mp preserves).trans target))⟩

end Arrows


end
end NatCubical.Glue.Sections.SignatureNativeExpandedEndpointPaths
