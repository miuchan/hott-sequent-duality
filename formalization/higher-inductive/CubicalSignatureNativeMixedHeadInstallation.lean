import CubicalSignatureNativeCompiledDecodedProductHead
import CubicalSignatureNativeRetainedWrittenBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeMixedHeadInstallation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph MatchingLine)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixComputedCodeIdentitySource (Action endpoints realized)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativePrefixRestrictions (Restriction ofTelescope ofTelescope_coordinates)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_old boundSite_fresh)
open SignatureNativePrefixProductSpineSections (curryGraph applyGraph apply_curry)
open SignatureNativeCheckedMixedTelescope (lineEnds)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed}

abbrev ancestor (leaf : Leaf host P recipe site) : Restriction P leaf.next :=
  ofTelescope (leaf.prepend (.endAt _))

private def identityGraph {first last : RawTerm} (header : Header host scope first last)
    (lower : Action site header.lower) (upper : Action site header.upper)
    (X : Model (endpoints site header lower upper)) : Graph header.type (site.chart X.old) :=
  let line := realized site header lower upper X
  (⟨line.line, line.line_signed false, line.line_signed true⟩ :
    MatchingLine header.lower header.upper (site.chart X.old)).graph

/-- Read the actual installed terminal value. A universe gives its
    classifier, a decoded declaration its selected member, and a code
    identity its whole family with both designated ends. -/
def terminalGraph (leaf : Leaf host P recipe site) : ∀ X : leaf.next.models.Obj,
    Graph formed (site.chart ((ancestor leaf).functor.obj X)) := by
  cases leaf with
  | «universe» location => exact fun X => universeGraph (site.chart X.old) X.family.classify
  | decoded read chosen => exact SignatureNativeCompiledDecodedProductHead.terminalGraph chosen
  | identity header data => exact identityGraph header data.lower data.upper
  | namedIdentity header data => exact identityGraph header data.lower data.upper

variable (head : Lowered recipe site)

abbrev earlier := SignatureNativeRetainedWrittenBoundaries.site (ancestor head.leaf)
  (ofTelescope_coordinates (head.leaf.prepend (.endAt _))) site

/-- Curry the terminal graph through every opened argument from the
    original head, even when its result is a universe or a code line. -/
def chosenGraph (X : head.next.models.Obj) : Graph formed ((earlier head).chart X) :=
  curryGraph head.opening ((ancestor head.leaf).functor.obj X) (terminalGraph head.leaf X)

def bind : Site head.next.paths (scope.bind formed) := boundSite (earlier head) (chosenGraph head)

theorem bind_reads_earlier (X : head.next.models.Obj) :
    ((bind head).chart X).thenMap (SignatureKaposiKovacsDisplayedTelescope.baseProjection (scope := scope) formed) =
      site.chart ((ancestor head.leaf).functor.obj X) :=
  boundSite_old (earlier head) (chosenGraph head) X

def freshGraph (X : head.next.models.Obj) : Graph formed ((earlier head).chart X) where
  value := ((bind head).chart X).thenMap (Section.fresh (original := scope) formed).term.name
  over := (congrArg (fun map => map.thenMap formed.formed.projection)
    (boundSite_fresh (earlier head) (chosenGraph head) X)).trans (chosenGraph head X).over

/-- Applying the fresh product to its original arguments reads the very
    chosen terminal value, including the whole selected code line. -/
theorem application_reads_terminal (X : head.next.models.Obj) :
    applyGraph head.opening ((ancestor head.leaf).functor.obj X) (freshGraph head X) = terminalGraph head.leaf X :=
  (congrArg (applyGraph head.opening ((ancestor head.leaf).functor.obj X))
    (Graph.ext (boundSite_fresh (earlier head) (chosenGraph head) X))).trans
      (apply_curry head.opening ((ancestor head.leaf).functor.obj X) (terminalGraph head.leaf X))

end
end NatCubical.Glue.Sections.SignatureNativeMixedHeadInstallation
