import CubicalSignatureNativeNamedCodeSlots
import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativeNamedCodeSlotRetention

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate synthesize)
open SignatureNativePrefixCodeLineCertificates (synthesizePaths)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixRestrictions (identity_motion)
open SignatureNativeRetainedCodeLineCertificates (SupportedRead SupportedSlots)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawNamedCodeIdentity (Checked)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Context.{u}} {P : Prefix K} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (line : Checked host site first last)

private def canonical (S : Shape P.paths) : Shape line.next.paths where
  space X := S.space X.old
  change f := S.change f.native.old
  change_id X := S.change_id X.old
  change_comp f g := S.change_comp f.native.old g.native.old
  motion f := S.motion f.native.old
  motion_lower f := S.motion_lower f.native.old
  motion_upper f := S.motion_upper f.native.old
  motion_graph f := S.motion_graph f.native.old

private theorem shape_ext {Q : Prefix K} {before after : Shape Q.paths}
    (space : before.space = after.space) (change : HEq (@before.change) (@after.change))
    (motion : HEq (@before.motion) (@after.motion)) : before = after := by
  cases before
  cases after
  cases space
  cases change
  cases motion
  rfl

private theorem shape_reads (S : Shape P.paths) : line.restriction.shape S = canonical line S := by
  refine shape_ext rfl HEq.rfl ?_
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := S) f.native.old

private def canonicalEndpoint {S : Shape P.paths} (E : Endpoint S) : Endpoint (canonical line S) where
  family X := E.family X.old
  change f := E.change f.native.old
  map_id X := E.map_id X.old
  map_comp f g := E.map_comp f.native.old g.native.old

private theorem endpoint_heq {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (atObjects : HEq before.family after.family)
    (atArrows : HEq (@before.change) (@after.change)) : HEq before after := by
  cases same
  cases before
  cases after
  cases atObjects
  cases atArrows
  rfl

private theorem endpoint_reads {S : Shape P.paths} (E : Endpoint S) :
    HEq (endpoint line.restriction E) (canonicalEndpoint line E) :=
  endpoint_heq (shape_reads line S) HEq.rfl HEq.rfl

private def canonicalMotions {S : Shape P.paths} {E : Endpoint S} (m : Motions E) : Motions (canonicalEndpoint line E) where
  value f := m.value f.native.old
  projects f := m.projects f.native.old
  lower f := m.lower f.native.old
  upper f := m.upper f.native.old
  graph f := m.graph f.native.old

private theorem motions_heq {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (display : HEq before after)
    {m : Motions before} {n : Motions after} (values : HEq (@m.value) (@n.value)) : HEq m n := by
  cases same
  cases display
  cases m
  cases n
  cases values
  rfl

private theorem motions_read {S : Shape P.paths} {E : Endpoint S} (m : Motions E) :
    HEq (motions line.restriction m) (canonicalMotions line m) := by
  refine motions_heq (shape_reads line S) (endpoint_reads line E) ?_
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := total E m) f.native.old

private theorem exactPaths_retag {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (display : HEq before after) (found : ExactPaths after) : ExactPaths before := by
  cases same
  cases display
  exact found

/-- A retained old endpoint keeps all four literal exact path equations. -/
theorem ancestor_paths {S : Shape P.paths} {E : Endpoint S} (found : ExactPaths E) : ExactPaths (endpoint line.restriction E) :=
  exactPaths_retag (shape_reads line S) (endpoint_reads line E)
    ⟨fun f => found.family f.native.old, fun f => found.lower f.native.old,
      fun f => found.upper f.native.old, fun f => found.graph f.native.old⟩

private def canonicalRequest {S : Shape P.paths} {E : Endpoint S} {X Y : line.next.models.Obj}
    (f : line.next.models.Hom X Y) {A : Context.{u}} (request : Request (canonicalEndpoint line E) f A) :
    Request E f.native.old A := ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def certificate_retag {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (display : HEq before after)
    {m : Motions before} {n : Motions after} (values : HEq m n)
    (found : Certificate (P := Q) after n) : Certificate (P := Q) before m := by
  cases same
  cases display
  cases values
  exact found

/-- The inherited code sees the original matching cone and terminal old
    model of the named code-line prefix, together with its path names. -/
def ancestor_certificate {S : Shape P.paths} {E : Endpoint S} {m : Motions E} (found : Certificate (P := P) E m) :
    Certificate (P := line.next) (endpoint line.restriction E) (motions line.restriction m) :=
  certificate_retag (shape_reads line S) (endpoint_reads line E) (motions_read line m) {
    naming := {
      value {_ _} f {_} request := found.naming.value f.native.old (canonicalRequest line f request)
      atBase {_ _} f {_} request := found.naming.atBase f.native.old (canonicalRequest line f request)
      atCap {_ _} f {_} request := found.naming.atCap f.native.old (canonicalRequest line f request)
      atFull {_ _} f {_} request := found.naming.atFull f.native.old (canonicalRequest line f request)
      ext f := found.naming.ext f.native.old }
    support a b fib := found.support a.native.old b.native.old fib.1
    terminal := found.terminal }

/-- Preserve the certificate of the precise code returned at the shifted slot. -/
def retained_support {slot : Nat} (read : Read host site (.variable slot)) (found : SupportedRead read) :
    SupportedRead (retained line read) := by
  refine ⟨(ancestor_certificate line (synthesize read.tree read.leaves found.inputs)).changeEndpoint
    (inherited_endpoint line read).symm, ?_⟩
  change ExactPaths (inherited line read).endpoint
  exact (inherited_endpoint line read).symm ▸ ancestor_paths line (synthesizePaths read.tree found.paths)

/-- Every existing supported slot retains its original exact data. -/
def supported (slots : CodeSlots host site) (known : SupportedSlots slots) : SupportedSlots (append line slots) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases previous : slots.variableAt slot with
      | none => simp [append, previous] at found
      | some read =>
        have same := Option.some.inj (found.symm.trans (retained_at line slots previous))
        subst value
        exact retained_support line read (known.evidence previous)

end
end NatCubical.Glue.Sections.SignatureNativeNamedCodeSlotRetention
