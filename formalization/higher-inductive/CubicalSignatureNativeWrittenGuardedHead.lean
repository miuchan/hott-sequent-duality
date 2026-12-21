import CubicalSignatureNativeRawGuardedBoundaryFrontend
import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeWrittenGuardedHead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCheckedEndpointBoundaries (Clause Evidence cover)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace FaceResolver Compiled formedTarget boundary boundary_reads)
open SignatureNativeRawTapeCompiler (Represented Resolver Head readHead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {code : RawTerm} (read : Read host site code)

abbrev result := formedTarget read.tree.evaluate
abbrev motion := read.tree.motions read.leaves

variable (requirements : Requirements read.tree read.leaves)
  {written : List (WrittenFace scope.base)}
  (faces : Compiled (motion := motion read) (result read) written)

/-- A successful check of the original written faces determines the
    guarded head supplied to the raw signature compiler. -/
def install : Represented host site code where
  tree := read.tree
  leaves := read.leaves
  boundary := boundary read.tree.evaluate (motion read) faces
  declaration := SignatureNativePrefixDecodedDeclarationCertificates.declaration read.tree read.leaves requirements
    (boundary read.tree.evaluate (motion read) faces)

abbrev prefixAfter := SignatureNativePrefixGuardedEndpointSource.next (install read requirements faces).declaration

variable (X : (prefixAfter read requirements faces).models.Obj)

/-- The actual chosen model value on each original written face is its
    checked native value in the result family of the preceding model. -/
theorem reads_selected (i : Fin faces.checked.length) {d : Nat} (point : (site.input.space X.old).At d)
    (active : (faces.checked.get i).face.Holds ((site.parameter.map X.old).apply point)) :
    X.value.apply point = ((faces.checked.get i).read.native.map X.old).apply ⟨point, active⟩ := by
  let onUnion := ((enter site.parameter (cover faces.checked) i).map X.old).apply ⟨point, active⟩
  have law := congrArg (fun map => map.apply onUnion) X.onBoundary
  have check := congrArg (fun morphism => (morphism.map X.old).apply ⟨point, active⟩)
    (boundary_reads read.tree.evaluate (motion read) faces i)
  exact law.trans check

variable (lookup : FaceResolver (motion := motion read) (result read))
  (corners : ∀ left right : Clause (result read) (motion read), Option (Evidence left right))

/-- The represented-head query can consume the list of written guards
    and member terms directly, with their local readers and corner test. -/
def compileHead (written : List (WrittenFace scope.base)) : Option (Represented host site code) :=
  (SignatureNativeRawGuardedBoundaryFrontend.compile (result read) lookup corners written).map (install read requirements)

/-- A successful guarded query supplies precisely the head selected
    by the ordinary raw signature entry. -/
theorem raw_selects (resolver : Resolver B host) (state : resolver.State site) (chosen : Represented host site code)
    (found : resolver.represented state code = some chosen) :
    readHead resolver state (.decode code) = some (Head.represented chosen) := by
  unfold readHead
  simp only [found]

end
end NatCubical.Glue.Sections.SignatureNativeWrittenGuardedHead
