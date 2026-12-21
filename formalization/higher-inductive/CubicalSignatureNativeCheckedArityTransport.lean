import CubicalSignatureNativeVaryingEndpointRealization
import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignatureNativePrefixNamedCodeIdentitySource

namespace NatCubical.Glue.Sections.SignatureNativeCheckedArityTransport

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external projection)
open SignatureNativePrefixExternalBindings (externalProjection)
open SignatureNativePrefixArityLimits (pullback)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixGeneratedUniformity (Requirements)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativeVaryingEndpointSemantics (DiagramData)
open SignatureNativeVaryingEndpointRealization (realizedEndpointCone markedEndpointTotal realizeConeInverse)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Positive Opening)
open SignatureSimplicialKanRealization (evaluation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- Uniform preservation for the actual evaluated input, at the original native marks. -/
abbrev UniformArity (S : Shape P.paths) : Prop :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Nonempty (UniformFillers (over := S.change f) Cofibrations.original)

/-- The actual native index supplies the seed of a checked binder spine. -/
theorem indicesUniform : UniformArity (P := P) (indices P.paths) := fun _ mark => (P.coreMarked mark).1

/-- A fixed external seed requires no relative test. -/
theorem fixedUniform (K : Context.{u}) : UniformArity (P := P) (external P.paths K) :=
  fun _ _ => ⟨UniformFillers.identity K Cofibrations.original⟩

variable {scope : Scope.{u}} (site : Site P.paths scope)

/-- The external bind uses the exact right matching isomorphism; its
    generated `compatible` node requires no independently supplied test. -/
def externalRequirements (domain : Fibrant.{u+1,u} scope.base)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (previous : Requirements f site.generated) :
    Requirements f (site.externalBinder domain).generated :=
  .inl ⟨previous, SignatureNativePrefixCompatibleUniformity.externalMatchingUniform domain.family.projection f _⟩

/-- The positive selected member uses precisely the previous native
    relative matching test that is already part of the old mark. -/
def positiveRequirements (code : Term scope.total russellUniverse.{u}) (index : Morphism site.input (indices P.paths))
    (agrees : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap
      (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) (previous : Requirements f site.generated) :
    Requirements f (site.positiveBinder code index agrees).generated :=
  .inl ⟨previous, Classical.choice (P.coreMarked mark).2⟩

/-- Actual external compilation propagates uniformity of the earlier input. -/
theorem externalUniform (domain : Fibrant.{u+1,u} scope.base) (previous : UniformArity (P := P) site.input) :
    UniformArity (P := P) (site.externalBinder domain).input := fun f mark =>
  ⟨SignatureNativePrefixCompatibleUniformity.externalBindUniform f site.parameter domain (Classical.choice (previous f mark))⟩

/-- A checked positive input has either the native matching map or the
    actual two-endpoint comparison of that map. Both are already marked. -/
theorem positiveUniform {host : Host.{u}} {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (selected : Positive host site written code) (previous : UniformArity (P := P) site.input) :
    UniformArity (P := P) selected.opened.input := by
  intro X Y f mark
  cases selected with
  | fibre read =>
    exact ⟨SignatureNativePrefixCompatibleUniformity.decodedUniform f read.index
      (Classical.choice (previous f mark)) (Classical.choice (P.coreMarked mark).2)⟩
  | relative read lower upper =>
    exact ⟨SignatureNativePrefixRelativeInputUniformity.identityUniform (projection P.paths) f read.index
      (SignatureNativePrefixSourceIdentity.ends read lower upper)
      (fun side => Morphism.ext (funext fun X => SignatureNativePrefixSourceIdentity.typed read lower upper X side))
      (Classical.choice (previous f mark)) (Classical.choice (P.coreMarked mark).2)⟩

/-- The actual terminal site of a checked spine inherits the chosen lifts
    from its initial site, with every generated compatibility filled by
    the corresponding literal binder geometry. -/
theorem openingUniform {host : Host.{u}} {written : RawType} {form : TypeForm scope.total}
    {recipe : Recipe host scope written form}
    {scope' : Scope.{u}} {written' : RawType} {form' : TypeForm scope'.total}
    {recipe' : Recipe host scope' written' form'} {last : Site P.paths scope'}
    (opening : Opening host P recipe site recipe' last) (previous : UniformArity (P := P) site.input) :
    UniformArity (P := P) last.input := by
  induction opening with
  | done => exact previous
  | positive _ _ actual _ recurse => exact recurse (positiveUniform _ actual previous)
  | external origin _ _ _ recurse => exact recurse (externalUniform origin _ previous)

/-- A new written universe retains the existing arity and all its lifts,
    along the actual weakening on the old marked arrow. -/
theorem universeUniform (previous : UniformArity (P := P) site.input) :
    UniformArity (P := P.adjoinUniverse site.input) (SignatureNativePrefixUniverseSource.bind site).input :=
  fun f mark => previous f.old mark.1

/-- For a whole code-line bind, the changed arity of the original site
    still reads the exact retained prefix arrow. -/
theorem codeLineUniform {host : Host.{u}} {first last : RawTerm}
    (header : SignatureNativePrefixCodeIdentitySource.Header host scope first last)
    (data : SignatureNativeMixedRecipeCompiler.Identity site header)
    (previous : UniformArity (P := P) site.input) :
    UniformArity (P := SignatureNativeMixedCodeLineEvaluated.adjoin P data.operations) data.bound.input :=
  fun f mark => previous f.native.old mark.1

/-- The named relative code-line bind retains the original chosen uniform
    lifts as well. The actual restricted prefix forgets only the new line. -/
theorem namedCodeLineUniform {host : Host.{u}} {first last : RawTerm}
    (header : SignatureNativePrefixCodeIdentitySource.Header host scope first last)
    (data : SignatureNativeMixedRecipeCompiler.NamedIdentity site header)
    (previous : UniformArity (P := P) site.input) :
    UniformArity (P := data.next)
      (SignatureNativePrefixNamedCodeIdentitySource.bind site header data.lower data.upper
        data.terminal data.motion data.named data.limits).input :=
  fun f mark => previous f.native.old mark.1

section Interpreted

variable {S A : Shape P.paths} (entry : Endpoint S) (motion : Motions entry)
  (index : Morphism A S)

/-- A compatible node that selects an interpreted endpoint needs no further
    matching test once its relative mark has been checked on the actual arrows. -/
theorem interpretedSelectionUniform (source : UniformArity (P := P) A) (marked : Preserves (P := P) entry) :
    UniformArity (P := P) (pullback index (SignatureNativePrefixEndpointTotals.projection entry motion)) :=
  fun f mark => ⟨SignatureNativePrefixCompatibleUniformity.compatibleUniform index
    (SignatureNativePrefixEndpointTotals.projection entry motion) f (Classical.choice (source f mark))
    (Classical.choice (marked f mark))⟩

end Interpreted

section Realization

variable {S : Shape P.paths} {entry : Endpoint S} (data : DiagramData (P := P) entry)
  {L R D : P.models.Obj} (f : P.models.Hom L D) (g : P.models.Hom R D) (mark : P.Marked g)

/-- Pass the checked arity operation directly to the completed endpoint
    diagram, without asking again for its generated compatibility tests. -/
def realizedOfUniform (arity : UniformArity (P := P) S) : Inverse (evaluation.map (realizedEndpointCone data f g mark)) :=
  realizeConeInverse (EndpointSupport.marked P data.totals f g mark)
    (markedEndpointTotal data g mark (Classical.choice (arity g mark)))

end Realization
end
end NatCubical.Glue.Sections.SignatureNativeCheckedArityTransport
