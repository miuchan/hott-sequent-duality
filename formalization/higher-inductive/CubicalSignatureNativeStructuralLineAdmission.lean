import CubicalSignatureNativeCodeProjectionUniform
import CubicalSignatureNativeHeadRoofAdmission
import CubicalSignatureNativeScopedNamedProduct

namespace NatCubical.Glue.Sections.SignatureNativeStructuralLineAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint freshSite)
open SignatureNativeRawTapeCompiler (Head RepresentedLine)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativeScopedNamedProduct (terminalData)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeCodeProjectionUniform (Certificate Modelwise modelwise sourceUniform)
open SignatureNativeHeadRoofAdmission (Admission namedLineOfUniform representedLineOfUniform)
open SignatureNativeCheckedEndpointMatchingUniform (namedEnds representedEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm}

/-- The same two checked reads supply the absolute and relative tests.
    The corresponding named branch installs its own original prefix. -/
def named (head : Checked host site first last) (start : P.models.Obj)
    (lower : Certificate head.lower.tree) (upper : Certificate head.upper.tree)
    (lowerRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower.tree)
    (upperRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper.tree) :
    Admission start (Head.namedCodeLine head) :=
  namedLineOfUniform head start (fun X side => by
    cases side
    · exact Classical.choice (modelwise head.lower.tree lower X)
    · exact Classical.choice (modelwise head.upper.tree upper X)) lowerRelative upperRelative

def represented (head : RepresentedLine host site first last) (start : P.models.Obj)
    (lower : Certificate head.lower) (upper : Certificate head.upper)
    (lowerRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower)
    (upperRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper) :
    Admission start (Head.codeLine head) :=
  representedLineOfUniform head start (fun X side => by
    cases side
    · exact Classical.choice (modelwise head.lower lower X)
    · exact Classical.choice (modelwise head.upper upper X)) lowerRelative upperRelative

private def uniformOfSingleton {A : Context.{u}} {family : Fibrant.{u+1,u} A}
    (single : SingletonAlong family.family.projection (Map.identityMap A)) :
    UniformFillers (over := family.family.projection) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := family.family.projection
    backDomain := single.sectionMap
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare point := (single.chosen point).property
    domainCancel point := single.thin (family.family.projection.apply point)
      (single.chosen (family.family.projection.apply point)).property rfl
    baseCancel _ := rfl } (UniformFillers.identity A Cofibrations.original)

private def namedTerminal (head : Checked host site first last) (side : Bool) :
    UniformFillers (over := ((head.ends side).family P.terminal.obj).family.projection) Cofibrations.original := by
  cases side
  · exact uniformOfSingleton head.lowerCertificate.terminal
  · exact uniformOfSingleton head.upperCertificate.terminal

private def representedTerminal (head : RepresentedLine host site first last) (side : Bool) :
    UniformFillers (over := ((lineEnds head.lower.evaluate head.upper.evaluate side).family P.terminal.obj).family.projection)
      Cofibrations.original := by
  rw [head.conditions.unitEnds side]
  exact uniformOfSingleton (SignatureNativePrefixExternalPiTerminal.unit _ rfl)

/-- The named checker's chosen terminal endpoints generate all absolute
    projection fills from the relative comparisons along old terminal
    arrows. This calculation does not require those old arrows to be marks. -/
def namedFromTerminalMatching (head : Checked host site first last) (start : P.models.Obj)
    (terminal : ∀ X : P.models.Obj, ∀ side : Bool,
      UniformFillers (over := matchingMap (interpretedArrow (head.ends side) (P.terminal.arrow X))) Cofibrations.original)
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower.tree)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper.tree) :
    Admission start (Head.namedCodeLine head) :=
  .uniform (fun X side => sourceUniform (head.ends side) (P.terminal.arrow X) (namedTerminal head side) (terminal X side))
    (namedEnds head lower upper)

def representedFromTerminalMatching (head : RepresentedLine host site first last) (start : P.models.Obj)
    (terminal : ∀ X : P.models.Obj, ∀ side : Bool, UniformFillers (over := matchingMap
      (interpretedArrow (lineEnds head.lower.evaluate head.upper.evaluate side) (P.terminal.arrow X))) Cofibrations.original)
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper) :
    Admission start (Head.codeLine head) :=
  .uniform (fun X side => sourceUniform (lineEnds head.lower.evaluate head.upper.evaluate side) (P.terminal.arrow X)
    (representedTerminal head side) (terminal X side)) (representedEnds head lower upper)

/-- The ordinary named checker already returns singleton terminal
    fibres. If old arrows to that model are marked, the structural
    relative tests propagate uniformity back to every endpoint model. -/
def namedFromMarkedTerminal (head : Checked host site first last) (start : P.models.Obj)
    (terminalMarked : ∀ X, P.Marked (P.terminal.arrow X))
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower.tree)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper.tree) :
    Admission start (Head.namedCodeLine head) :=
  namedFromTerminalMatching head start (fun X side => Classical.choice
    (namedEnds head lower upper side (P.terminal.arrow X) (terminalMarked X))) lower upper

def representedFromMarkedTerminal (head : RepresentedLine host site first last) (start : P.models.Obj)
    (terminalMarked : ∀ X, P.Marked (P.terminal.arrow X))
    (lower : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower)
    (upper : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper) :
    Admission start (Head.codeLine head) :=
  representedFromTerminalMatching head start (fun X side => Classical.choice
    (representedEnds head lower upper side (P.terminal.arrow X) (terminalMarked X))) lower upper

/-- An unrestricted fresh universe with a reached vertex need not be
    absolutely uniform modelwise. Its family is actually empty at its
    freely adjoined model, where the earlier relative criterion still holds. -/
theorem fresh_not_modelwise (site : Site P.paths scope) (X : P.models.Obj)
    (point : (site.input.space X).At 0) :
    let tree : CodeDerivation (P := P.adjoinUniverse site.input) host (freshSite site) (.variable 0) := .fresh site
    ¬ Modelwise (P := P.adjoinUniverse site.input) tree.evaluate.endpoint := by
  change ¬ Modelwise (P := P.adjoinUniverse site.input)
    (SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint
  rw [freshUniverse_endpoint]
  intro family
  obtain ⟨filled⟩ := family (SignatureNativePrefixUniverseInitiality.freeAt site.input X)
  exact (filled.contractedFibres.centre.apply point).2.elim

section Opened

variable {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}
  {reached : Scope.{u}} {opened : Site P.paths reached} (head : Checked host opened first last)
  (opening : Opening host P recipe site (Recipe.identity head.header.lowerRead head.header.upperRead) opened)

/-- Retain the exact mixed binder opening used by the scoped named
    compiler. Only the existing terminal named read supplies endpoints. -/
abbrev loweredNamedHead : Head host site written :=
  .lowered ⟨formed, recipe, ⟨reached, .codeIdentity first last, head.header.type,
    _, opened, opening, .namedIdentity head.header (terminalData head)⟩⟩

def loweredNamed (start : P.models.Obj)
    (lower : Certificate head.lower.tree) (upper : Certificate head.upper.tree)
    (lowerRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.lower.tree)
    (upperRelative : SignatureNativeCheckedEndpointMatchingUniform.Certificate head.upper.tree) :
    Admission start (loweredNamedHead head opening) :=
  named head start lower upper lowerRelative upperRelative

end Opened

end
end NatCubical.Glue.Sections.SignatureNativeStructuralLineAdmission
