import CubicalSignatureNativeMixedCodeLineNamedExtension
import CubicalSignatureNativeRetainedWrittenBoundaries

namespace NatCubical.Glue.Sections.SignatureNativePrefixNamedCodeIdentitySource

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices totals)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixCodeIdentitySource (Header bindLine binding_reads reads_old)
open SignatureNativePrefixComputedCodeIdentitySource (Action endpoints realized)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativeMixedCodeLineExtension (Cones)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice withNamed)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths} (ends : Bool → Endpoint S)
  (terminal : TerminalChoice old ends) (motion : ∀ side, Motions (ends side))
  (named : ∀ side, Naming (ends side) (motion side)) (cones : Cones old ends)

/-- The named extension keeps both old native sorts, legs and graph. -/
abbrev restriction := SignatureNativePrefixRestrictions.namedCodeLine (old := old) ends terminal motion named cones

abbrev coordinates := SignatureNativePrefixRestrictions.namedCodeLine_coordinates (old := old) ends terminal motion named cones

variable {old} {host : Host.{u}} {scope : Scope.{u}} {first last : RawTerm}
  (site : Site old.paths scope) (header : Header host scope first last)
  (lower : Action site header.lower) (upper : Action site header.upper)

private abbrev actualEnds := endpoints site header lower upper

variable (choice : TerminalChoice old (actualEnds site header lower upper))
  (moves : ∀ side, Motions (actualEnds site header lower upper side))
  (names : ∀ side, Naming (actualEnds site header lower upper side) (moves side))
  (limits : Cones old (actualEnds site header lower upper))

abbrev earlierSite := SignatureNativeRetainedWrittenBoundaries.site
  (restriction old (actualEnds site header lower upper) choice moves names limits)
  (coordinates old (actualEnds site header lower upper) choice moves names limits) site

/-- Bind the actual checked code identity using the selected whole family
    on each named constrained model. -/
def bind : Site (withNamed old (actualEnds site header lower upper) choice moves names limits).paths (scope.bind header.type) :=
  bindLine (earlierSite site header lower upper choice moves names limits) header (realized site header lower upper)

theorem bind_old (X : Model (actualEnds site header lower upper)) :
    ((bind site header lower upper choice moves names limits).chart X).thenMap (baseProjection (scope := scope) header.type) =
      site.chart X.old :=
  reads_old (earlierSite site header lower upper choice moves names limits) header (realized site header lower upper) X

/-- Reading the freshly bound whole line at its lexical chart gives the
    model's actual line, including both signed classifiers. -/
abbrev bind_reads (X : Model (actualEnds site header lower upper)) :=
  binding_reads (earlierSite site header lower upper choice moves names limits) header (realized site header lower upper) X

end
end NatCubical.Glue.Sections.SignatureNativePrefixNamedCodeIdentitySource
