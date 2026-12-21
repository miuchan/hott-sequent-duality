import CubicalSignatureNativeRawCodeFrontend
import CubicalSignatureNativePrefixMemberIdentityTerminal
import CubicalSignatureNativePrefixCheckedEndpointBoundaries
import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload meaning meaning_endpoint evaluatedIdentity)
open SignatureNativePrefixMemberIdentityPathNames (lexicalMotions meaningPaths)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeRawTapeCompiler (Represented)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  {host : Host.{u}} {domain first last : RawTerm}
  (code : Meaning host site domain) (motion : Motions code.endpoint)

/-- A represented member supplies its original native section. The
    check against the actual written domain is performed separately. -/
structure SectionRead (source : RawTerm) where
  value : ValueRead motion host site source
  sectionAt : value.index = Morphism.id site.input

namespace SectionRead

variable {code motion} (checked : SectionRead code motion first)

/-- Ask the ordinary host conversion for the actual selected member.
    The entire observation follows from the previously interpreted section. -/
def select : Option (SelectedMember code motion first) :=
  (host.atMember code.code checked.value.lexical).attach.map fun picked => {
    inferred := checked.value.lexical
    checked := checked.value.checked
    member := picked.val
    selected := picked.property
    value := checked.value.native
    sectionAt := checked.sectionAt
    reads := member_reads_of_payload code motion picked.val checked.value.native checked.sectionAt
      fun X => (checked.value.converted picked.property X).symm }

theorem select_exact : checked.select.isSome ↔ (host.atMember code.code checked.value.lexical).isSome := by
  simp [select]

end SectionRead

variable (left : SelectedMember code motion first) (right : SelectedMember code motion last)

/-- The code of the original identity expression has the literal
    relative path family with both whole selected operands. -/
def read : Read host site (.memberIdentity domain first last) :=
  Read.known (meaning code motion left right)
    ((meaning_endpoint code motion left right).symm ▸ lexicalMotions code motion left right)

def readFrom (leftRead : SectionRead code motion first) (rightRead : SectionRead code motion last) :
    Option (Read host site (.memberIdentity domain first last)) :=
  match leftRead.select, rightRead.select with
  | some a, some b => some (read code motion a b)
  | _, _ => none

variable (naming : Naming code.endpoint motion)
  (support : EndpointSupport P code.endpoint)
  (thin : ThinAlong (code.endpoint.family P.terminal.obj).family.projection (Map.identityMap (site.input.space P.terminal.obj)))
  (boundary : Boundary (meaning code motion left right) (meaningPaths code motion left right naming).1)

/-- The checked identity installs a decoded declaration using the
    operand's own naming, matching and terminal-fibre laws. Its boundary
    is the boundary at the resulting identity family. -/
def represented : Represented host site (.memberIdentity domain first last) where
  tree := .known (meaning code motion left right)
  leaves := (meaningPaths code motion left right naming).1
  boundary := boundary
  declaration := SignatureNativePrefixMemberIdentityTerminal.declaration
    code motion left right naming boundary support thin

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberIdentity
