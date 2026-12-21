import CubicalSignatureNativeMixedTelescope
import CubicalSignatureNativePrefixCodeLineEndpointReindex
import CubicalSignatureNativePrefixCodeLineEndpointMatching

namespace NatCubical.Glue.Sections.SignatureNativeMixedCodeLineEvaluated

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths ready interpretedArrow)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport Repairs cones)
open SignatureNativeMixedCodeLineExtension (withCones)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePrefixUniverseModels (matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths}

/-- Install a code line with computed endpoints in the same mixed
    telescope as guarded rules and universe declarations. -/
structure Endpoints (ends : Bool → Endpoint S) where
  unitEnds : ∀ side, (ends side).family old.terminal.obj = unitFamily (S.space old.terminal.obj)
  paths : ∀ side, ExactPaths (ends side)
  arity : old.Supported S
  matching : ∀ side, EndpointSupport old (ends side)
  kan : Repairs old ends arity matching

variable {ends : Bool → Endpoint S} (checked : Endpoints old ends)

def adjoin : Prefix B :=
  withCones old ends checked.unitEnds (fun f => ready f checked.paths)
    (cones old ends checked.arity checked.matching checked.kan)

def telescope {Q : Prefix B} (tail : Telescope (adjoin old checked) Q) : Telescope old Q :=
  .repairedCodeLine ends checked.unitEnds (fun f => ready f checked.paths)
    (cones old ends checked.arity checked.matching checked.kan) tail

theorem length {Q : Prefix B} (tail : Telescope (adjoin old checked) Q) :
    (telescope old checked tail).length = tail.length + 1 := rfl

section EarlierUniverse

variable (A : Shape old.paths)

/-- Read the actual earlier universe family, including its original
    payload and arrows, as an endpoint on its evaluated arity. -/
def declared : Endpoint (weaken A A) where
  family X := X.family
  change f := f.value
  map_id _ := rfl
  map_comp _ _ := rfl

theorem declared_paths : ExactPaths (declared old A) where
  family _ := rfl
  lower _ := rfl
  upper _ := rfl
  graph _ := rfl

def declared_matching (arity : old.Supported A) : EndpointSupport (old.adjoinUniverse A) (declared old A) :=
  old.universe_total_supported arity

variable {T : Shape (old.adjoinUniverse A).paths} (site : Morphism T (weaken A A))

abbrev substituted := SignatureNativePrefixCodeLineEndpointSubstitution.reindex (declared old A) site

/-- Substitution into a prior universe preserves its exact endpoint evaluation. -/
theorem substituted_paths : ExactPaths (substituted old A site) :=
  SignatureNativePrefixCodeLineEndpointSubstitution.exactPaths (declared old A) site (declared_paths old A)

def substituted_matching (arity : old.Supported A) (input : (old.adjoinUniverse A).Supported T) :
    EndpointSupport (old.adjoinUniverse A) (substituted old A site) :=
  SignatureNativePrefixCodeLineEndpointReindex.reindexSupport site (declared old A) input
    (old.universe_weaken_supported arity) (declared_matching old A arity)

theorem substituted_unit :
    (substituted old A site).family (old.adjoinUniverse A).terminal.obj =
      unitFamily (T.space (old.adjoinUniverse A).terminal.obj) :=
  unit_reindex (site.map (old.adjoinUniverse A).terminal.obj)

/-- Reading a marked earlier universe at a substituted argument retains
    its uniform relative matching lifts. -/
def substituted_uniform {X Y : (old.adjoinUniverse A).models.Obj} (f : (old.adjoinUniverse A).models.Hom X Y)
    (mark : (old.adjoinUniverse A).Marked f) :
    UniformFillers (over := matchingMap (interpretedArrow (substituted old A site) f)) Cofibrations.original :=
  SignatureNativePrefixCodeLineEndpointMatching.uniform (declared old A) site f (Classical.choice mark.2)

/-- Two separately evaluated sites in the same earlier family give
    checked endpoints of a new line. Only the realigned Kan choices remain data. -/
def checkedSubstitution (sites : Bool → Morphism T (weaken A A))
    (arity : old.Supported A) (input : (old.adjoinUniverse A).Supported T)
    (operations : Repairs (old.adjoinUniverse A) (fun side => substituted old A (sites side)) input
      (fun side => substituted_matching old A (sites side) arity input)) :
    Endpoints (old.adjoinUniverse A) (fun side => substituted old A (sites side)) where
  unitEnds side := substituted_unit old A (sites side)
  paths side := substituted_paths old A (sites side)
  arity := input
  matching side := substituted_matching old A (sites side) arity input
  kan := operations

end EarlierUniverse
end
end NatCubical.Glue.Sections.SignatureNativeMixedCodeLineEvaluated
