import CubicalSignatureNativePrefixCodeLineCanonicalArrows
import CubicalSignatureNativePrefixCodeLineCanonicalCollapse
import CubicalSignatureNativeCodeLineCanonicalMarking
import CubicalSignatureNativeMixedCodeLineNamedExtension

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixCodeLineLimits (extendedCarrier)
open SignatureNativePrefixCodeLineCanonicalTables (model)
open SignatureNativePrefixCodeLineCanonicalArrows (into into_ext sectionFunctor collapse)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniverseMatchingComposition (composeKan)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths} {ends : Bool → Endpoint S}
  (fills : ∀ side, UniformFillers (over := ((ends side).family old.terminal.obj).family.projection) Cofibrations.original)

abbrev object : Model ends := model old.terminal.obj fills

abbrev arrow (X : Model ends) : Arrow X (object old fills) :=
  into X (old.terminal.arrow X.old) fills

/-- The actual signed line into the assembled terminal family is unique.
    Its underlying two-sort terminal carrier stays the original one. -/
def terminal : Terminal (extendedCarrier ends) where
  obj := object old fills
  arrow := arrow old fills
  unique f := into_ext (fills := fills) (old.terminal.unique f.native.old)
  fibration X := old.terminal.fibration X.old
  sectionMap := old.terminal.sectionMap
  section_over := old.terminal.section_over
  retract := old.terminal.retract

/-- When the original whole matching map of the terminal arrow is Kan,
    this same canonical signed cylinder supplies the installation's
    terminal choice without imposing singleton signed families. -/
def choice (matching : ∀ X : Model ends, Kan Cofibrations.original (matchingMap (arrow old fills X).native)) :
    TerminalChoice old ends where
  terminal := terminal old fills
  fibration X := ⟨old.terminalFib X.old, matching X⟩

theorem choice_old (matching : ∀ X : Model ends, Kan Cofibrations.original (matchingMap (arrow old fills X).native)) :
    (choice old fills matching).terminal.obj.old = old.terminal.obj := rfl

variable (allFills : ∀ X : old.models.Obj, ∀ side,
  UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)

/-- It suffices to check the original relative Kan condition just on
    the canonical section's arrows to the old terminal object. A general
    signed line first collapses over its old identity, a marked map, and
    then takes that canonical section arrow. -/
def ofSectionMatching (matching : ∀ X : old.models.Obj, Kan Cofibrations.original
    (matchingMap ((sectionFunctor allFills).map (old.terminal.arrow X)).native)) : TerminalChoice old ends := by
  refine choice old (allFills old.terminal.obj) ?_
  intro X
  let first := (collapse allFills).component X
  let last := (sectionFunctor allFills).map (old.terminal.arrow X.old)
  have factored : first.thenMap last = arrow old (allFills old.terminal.obj) X :=
    into_ext (fills := allFills old.terminal.obj) (old.models.id_then _)
  have firstKan : Kan Cofibrations.original (matchingMap first.native) :=
    (SignatureNativePrefixCodeLineCanonicalCollapse.matchingUniform X (allFills X.old) first rfl).kan
  exact (congrArg (fun move => Kan Cofibrations.original (matchingMap move.native)) factored) ▸
    composeKan first.native last.native firstKan (matching X.old)

/-- The original relative endpoint fillers along the old terminal arrows
    already give the whole terminal matching Kan operations. The old
    terminal arrows only need their original relative fibrations. -/
def ofEndpointMatching (endpointFills : ∀ (X : old.models.Obj) (side : Bool),
    UniformFillers (over := matching ((ends side).change (old.terminal.arrow X))) Cofibrations.original) :
    TerminalChoice old ends :=
  ofSectionMatching old allFills (fun X => (SignatureNativeCodeLineCanonicalMarking.relativeUniform allFills
    (old.terminal.arrow X) (endpointFills X)).kan)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalTerminal
