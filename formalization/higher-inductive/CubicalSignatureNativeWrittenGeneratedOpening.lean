import CubicalSignatureNativeWrittenRelativeBinderChart
import CubicalSignatureNativeWrittenOpeningSupport

namespace NatCubical.Glue.Sections.SignatureNativeWrittenGeneratedOpening

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder binder_checks sourceType)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixRawArityMonos (variableArity)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts
  (SiteChart AlignedOpening externalResult externalChart externalChart_old positiveResult positiveSite positiveChart
    positiveChart_old nativeCarrierChart readProfile fixedDomain resultComparison)
open SignatureNativeSliceShapeCharts (rawCompatibleLeft)
open SignatureNativeWrittenRelativeBinderChart (EndpointReads relativeChart priorMove reads_prior)
open SignatureNativeRawAritySmallSupport (Supported Embeds)

universe u

noncomputable section

variable {B : Context.{u}}

abbrev seed {P : Prefix B} (X : P.models.Obj) := rawSeed (entry := (native P.paths).endpoint) X

set_option genSizeOf false in
/-- The original checked opening at a fixed result slice. Relative
positive binders use the actual checked endpoint reads at the reached
raw arity. The other two binder forms use their native chart builders. -/
inductive CoveredOpening (host : Host.{u}) (P : Prefix B) (X : P.models.Obj) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site P.paths lastScope} →
    Opening host P recipe site last reached →
    {start : Morphism site.input (indices P.paths)} → SiteChart site start (seed X) →
    Morphism reached.input (indices P.paths) → Type (u+3) where
  | done {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
      (recipe : Recipe host scope written formed) (site : Site P.paths scope)
      {start : Morphism site.input (indices P.paths)} (before : SiteChart site start (seed X)) :
      CoveredOpening host P X (.done recipe site) before start
  | external {scope : Scope.{u}} {token body domain codomain} (site : Site P.paths scope)
      (read : host.external.type scope.base token = some domain)
      (tail : Recipe host (scope.underExternal domain) body codomain)
      {lastScope terminal lastForm} {last : Recipe host lastScope terminal lastForm}
      {reached : Site P.paths lastScope} {steps : Opening host P tail (site.externalBinder domain) last reached}
      {start : Morphism site.input (indices P.paths)} {finish : Morphism reached.input (indices P.paths)}
      (before : SiteChart site start (seed X)) :
      CoveredOpening host P X steps (externalChart before domain) finish →
      CoveredOpening host P X (.external site read tail steps) before finish
  | fibre {scope : Scope.{u}} {domain body} {site : Site P.paths scope} (read : CodeRead host site domain)
      {codomain : TypeForm (scope.decoded read.code).total}
      (tail : Recipe host (scope.decoded read.code) body codomain)
      {lastScope terminal lastForm} {last : Recipe host lastScope terminal lastForm}
      {reached : Site P.paths lastScope} {steps : Opening host P tail (positiveSite read) last reached}
      {finish : Morphism reached.input (indices P.paths)} (before : SiteChart site read.index (seed X)) :
      CoveredOpening host P X steps (positiveChart read before (nativeCarrierChart (P := P.paths) (X := X))) finish →
      CoveredOpening host P X (.positive read.checked tail (.fibre read) steps) before finish
  | relative {scope : Scope.{u}} {domain left right body} {site : Site P.paths scope}
      (read : CodeRead host site domain) (first : Endpoint read left) (lastPoint : Endpoint read right)
      {codomain : TypeForm (scope.decoded (sourceType read first lastPoint)).total}
      (tail : Recipe host (scope.decoded (sourceType read first lastPoint)) body codomain)
      {lastScope terminal lastForm} {last : Recipe host lastScope terminal lastForm}
      {reached : Site P.paths lastScope} {steps : Opening host P tail (binder read first lastPoint) last reached}
      {finish : Morphism reached.input (indices P.paths)} (before : SiteChart site read.index (seed X))
      (endpoints : EndpointReads read first lastPoint X before) :
      CoveredOpening host P X steps (relativeChart read first lastPoint X before endpoints) finish →
      CoveredOpening host P X (.positive (binder_checks read first lastPoint) tail (.relative read first lastPoint) steps) before finish

namespace CoveredOpening

variable {host : Host.{u}} {P : Prefix B} {X : P.models.Obj}

/-- Compile the real typed opening, keeping the recovered raw arity
and the exact original lexical projection through all three binders. -/
def compile :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site P.paths lastScope} →
    {steps : Opening host P recipe site last reached} →
    {start : Morphism site.input (indices P.paths)} → {before : SiteChart site start (seed X)} →
    {finish : Morphism reached.input (indices P.paths)} →
    CoveredOpening host P X steps before finish → AlignedOpening.Readback steps finish before
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .done _ _ before =>
    ⟨before, .id _, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .external (domain := domain) _ _ _ before inner =>
    let step := rawCompatibleLeft (seed := seed X) (readProfile before.parameter) (fixedDomain domain.family.projection)
    let result := compile inner
    ⟨result.result, result.earlier.thenDo step,
      (congrArg (fun map => map.thenMap step.val) result.reads).trans
        (congrArg (fun edge => (Opening.arityProjection _ |>.map X).thenMap edge) (externalChart_old before domain))⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .fibre read _ before inner =>
    let step := rawCompatibleLeft (seed := seed X) (resultComparison before.arity) (resultComparison (variableArity _))
    let result := compile inner
    ⟨result.result, result.earlier.thenDo step,
      (congrArg (fun map => map.thenMap step.val) result.reads).trans
        (congrArg (fun edge => (Opening.arityProjection _ |>.map X).thenMap edge)
          (positiveChart_old read before (nativeCarrierChart (P := P.paths) (X := X))))⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, .relative read first last _ before endpoints inner =>
    let step := priorMove read first last X before endpoints
    let result := compile inner
    ⟨result.result, result.earlier.thenDo step,
      (congrArg (fun map => map.thenMap step.val) result.reads).trans
        (congrArg (fun edge => (Opening.arityProjection _ |>.map X).thenMap edge) (reads_prior read first last X before endpoints))⟩

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site P.paths scope}
  {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
  {last : Recipe host lastScope terminal lastForm} {reached : Site P.paths lastScope}
  {steps : Opening host P recipe site last reached} {start : Morphism site.input (indices P.paths)}
  {before : SiteChart site start (seed X)} {finish : Morphism reached.input (indices P.paths)}
  (covered : CoveredOpening host P X steps before finish)

/-- A single original support for the two endpoint labels suffices
to retain support across arbitrary interleavings of written relative
binders, ordinary positive binders and external binders. -/
theorem supported {Support : Type u} (sides : Embeds (ULift.{u,0} Bool) Support)
    (initial : Supported Support before.generated) : Supported Support covered.compile.result.generated := by
  induction covered with
  | done _ _ _ => exact initial
  | external _ _ _ _ _ next => exact next ⟨initial, True.intro, True.intro⟩
  | fibre _ _ _ _ next => exact next ⟨initial, True.intro, True.intro⟩
  | relative _ _ _ _ _ _ _ next => exact next ⟨initial, True.intro, ⟨sides, fun _ => True.intro⟩⟩

end CoveredOpening
end
end NatCubical.Glue.Sections.SignatureNativeWrittenGeneratedOpening
