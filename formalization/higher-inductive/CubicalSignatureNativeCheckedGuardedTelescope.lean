import CubicalSignatureNativeCheckedOpeningCartesian
import CubicalSignatureNativeCheckedPositiveTransport
import CubicalSignatureNativeSmallAttachmentPrefix
import CubicalSignatureNativeCompiledBoundaryComparison
import CubicalSignatureNativeGeneratedAritySmallness
import CubicalSignatureNativePrefixGeneratedUniformity

namespace NatCubical.Glue.Sections.SignatureNativeCheckedGuardedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm RawSignature checkSignature SignatureDerives)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixGuardedCellAttachment (oldLeg)
open SignatureNativeCheckedOpeningCartesian (Cartesian Requirements opening openedSmall ofLift)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeGuardedAttachmentCandidates (attachment small localizedInitial)
open SignatureNativeSmallAttachmentPrefix (guarded guardedMotion weaken selectedCell declaredTotal declaredTotal_supported)
open SignatureNativePrefixUniverseMatchingComposition (totalUniform)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u v

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

/-- The earlier localized initial object, independent of the arity and
    external profile that the next declaration chooses. -/
structure Stage where
  old : Prefix B
  center : old.models.Obj
  initial : Initial (D := Localization.category (D := old.models) old.Marked) center

variable {P}

/-- Actual complete checking of one written declaration. The outer
    product recipe, selected terminal code, and guarded clauses are
    all indexed by their original lexical sites. -/
structure CheckedHead (host : Host.{u}) {scope : Scope.{u}} (site : Site P.paths scope)
    (written : RawType) (formed : TypeForm scope.total) where
  recipe : Recipe host scope written formed
  terminalScope : Scope.{u}
  terminalSite : Site P.paths terminalScope
  resultSource : RawTerm
  result : Shape P.paths
  seed : Endpoint result
  motions : Motions seed
  named : Target seed host terminalSite resultSource
  opened : Opening host P recipe site (.decoded named.checked) terminalSite
  originalIndex : Morphism site.input result
  retainedIndex : opened.arityProjection.thenMap originalIndex = named.index
  face : Guard terminalScope.base
  clauses : Type v
  boundary : Presentation (motion := motions) named face clauses

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed)

abbrev rule := head.boundary.rule

include head in
theorem checked : RawType.elaborate host scope written = some formed :=
  head.recipe.source_replay

theorem checked_terminal :
    RawType.elaborate host head.terminalScope (.decode head.resultSource) = some (.decoded head.named.code) :=
  (Recipe.decoded head.named.checked).source_replay

theorem terminal_syntax : Opening.skipBinders head.opened.depth written = .decode head.resultSource :=
  head.opened.terminal_exact

theorem terminal_family (X : P.models.Obj) :
    Russell.decodeFibrant ((head.terminalSite.chart X).thenMap head.named.code.name) =
      (head.seed.family X).reindex ((rule head).result.map X) :=
  head.named.decoded X

/-- Marked relative geometry of the new result arity, at every actual
    model of the currently reached prefix. -/
structure ResultGeometry (result : Shape P.paths) where
  supports : P.Supported result
  small : ∀ X, Small.{u} (result.space X)
  uniform : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := result.change f) Cofibrations.original

/-- A generated actual arity supplies the relative geometry from its
    recursive size and relative matching tests. -/
def ResultGeometry.generated {D : Shape P.paths} (formed : Generated P.paths D)
    (bounded : ∀ X, SignatureNativeGeneratedAritySmallness.Bounds X formed)
    (tests : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      SignatureNativePrefixGeneratedUniformity.Requirements f formed) : ResultGeometry D where
  supports := P.generated_supported formed
  small X := SignatureNativeGeneratedAritySmallness.small X formed (bounded X)
  uniform f marked := SignatureNativePrefixGeneratedUniformity.markedArity f formed
    (tests f marked) (P.coreMarked marked)

/-- Only the base site/result square and actually reached positive
    binder tests are needed for the terminal input square. The existing
    result family supplies its matching lift on the marked arrows. -/
structure Admission where
  result : ResultGeometry head.result
  beforeSmall : ∀ X, Small.{u} (site.input.space X)
  beforeCartesian : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Cartesian f head.originalIndex
  positive : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Requirements f head.opened
  seed : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (head.seed.change f).Lift

/-- A native Cartesian carrier square gives all positive-binder
    comparisons needed by the original checked declaration. -/
def Admission.ofCarrierCartesian (result : ResultGeometry head.result)
    (beforeSmall : ∀ X, Small.{u} (site.input.space X))
    (beforeCartesian : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → Cartesian f head.originalIndex)
    (carrierCartesian : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Cartesian f (SignatureNativePrefixExpressions.projection P.paths))
    (seed : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (head.seed.change f).Lift) :
    Admission head where
  result := result
  beforeSmall := beforeSmall
  beforeCartesian := beforeCartesian
  positive f mark := SignatureNativeCheckedPositiveTransport.requirements f (carrierCartesian f mark) head.opened
  seed := seed

variable (ready : Admission head)

include ready in
theorem inputSmall (X : P.models.Obj) : Small.{u} ((rule head).input.space X) :=
  openedSmall X head.opened (ready.beforeSmall X)

def inputCartesian {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    Cartesian f (rule head).result := by
  change Cartesian f head.named.index
  exact head.retainedIndex ▸ SignatureNativeCheckedOpeningCartesian.thenMap f head.opened.arityProjection
    head.originalIndex (opening f head.opened (ready.positive f marked)) (ready.beforeCartesian f marked)

def seedCartesian {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :
    TotalPullback (head.result.change f) (head.seed.family Y).family.projection
      (head.seed.family X).family.projection (head.seed.change f).value :=
  ofLift (head.seed.change f) (ready.seed f marked)

section RelativeUniform

private def alongPullback {S X Y Z : Context.{u}} {a : Map X Z} {b : Map Y Z} {l : Map S X} {r : Map S Y}
    (pb : TotalPullback a b l r) (uniform : UniformFillers (over := a) Cofibrations.original) :
    UniformFillers (over := r) Cofibrations.original :=
  UniformFillers.retract (larger := a.pullbackProjection b)
    { intoDomain := TotalPullback.pair r l pb.square.symm
      backDomain := ⟨fun point => pb.unpack.apply ⟨(point.val.2, point.val.1), point.property.symm⟩,
        fun point sub => pb.unpack.natural ⟨(point.val.2, point.val.1), point.property.symm⟩ sub⟩
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun map => map.apply ⟨(point.val.2, point.val.1), point.property.symm⟩) pb.unpack_right
      domainCancel := pb.unpack_pair
      baseCancel _ := rfl }
    (uniform.pullback b)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f)

def inputUniform : UniformFillers (over := (rule head).input.change f) Cofibrations.original :=
  alongPullback (inputCartesian head ready f marked) (ready.result.uniform f marked)

def guardUniform : UniformFillers (over := (rule head).guard.change f) Cofibrations.original :=
  alongPullback (SignatureNativeGuardedAttachmentCandidates.guardCartesian (rule head) f (inputCartesian head ready f marked))
    (ready.result.uniform f marked)

end RelativeUniform

private abbrev smallSeed (X : P.models.Obj) : Small.{u} (head.seed.family X).family.total :=
  displayedSmall (head.seed.family X).family (ready.result.small X)

abbrev installed := guarded (rule head)

def install (stage : Stage (B := B)) (atCurrent : stage.old = P) : Stage (B := B) := by
  subst P
  exact {
    old := installed head
    center := candidate ready.result.small (small (rule head) (smallSeed head ready stage.center) (inputSmall head ready stage.center))
    initial := localizedInitial (rule head) ready.result.small (smallSeed head ready) (inputSmall head ready)
      stage.initial (fun f mark => (ready.result.uniform f mark).kan)
      (inputCartesian head ready) (seedCartesian head ready) }

/-- The newly selected actual constructor is retained as a natural
    morphism into the chosen next display with its whole path. -/
abbrev selected := selectedCell (rule head)

/-- At every original checked face, the installed constructor reads
    the actual selected clause through the old seed map of the pushout. -/
theorem selected_face (i : head.clauses) (X : (installed head).models.Obj) :
    (((enter head.terminalSite.parameter head.boundary.cover i).map X.old).thenMap
      ((rule head).includeGuard.map X.old)).thenMap ((selected head).map X) =
      (((head.boundary.clauses i).read.native.map X.old).thenMap (oldLeg (rule head) X.old)).thenMap X.name.value := by
  let entered := (enter head.terminalSite.parameter head.boundary.cover i).map X.old
  have lexical := SignatureNativePrefixCheckedBoundaryCech.reads head.boundary.clauses head.face
    head.boundary.cover head.boundary.recheck head.boundary.corners i
  exact (congrArg entered.thenMap (SignatureNativeSmallAttachmentPrefix.selectedCell_guard (rule head) X)).trans
    (congrArg (fun map => (map.thenMap (oldLeg (rule head) X.old)).thenMap X.name.value)
      (congrArg (fun map => map.map X.old) lexical))

/-- The chosen total of the newly selected display is itself a supported
    small result arity with uniform changes on the actual inherited marks. -/
def installedGeometry :
    ResultGeometry (P := installed head) (declaredTotal (attachment (rule head)) (guardedMotion (rule head))) where
  supports := declaredTotal_supported (attachment (rule head)) (guardedMotion (rule head)) ready.result.supports
  small X := displayedSmall X.family.family (ready.result.small X.old)
  uniform f marked := totalUniform f.display (ready.result.uniform f.old marked.1) (Classical.choice marked.2)

section Telescope

variable (stage : Stage (B := B)) {sourceScope : Scope.{u}} (source : Site stage.old.paths sourceScope)
  {raw : RawType} {form : TypeForm sourceScope.total}
  (current : CheckedHead.{u,v} host source raw form) (admitted : Admission current)

/-- A continuation provides the actual next lexical chart over the new
    display and the original bind of the source type. The previous
    lexical observations are required to be the literal retained ones. -/
structure Continuation where
  site : Site (installed current).paths (sourceScope.bind form)
  arguments : Morphism site.input (weaken (attachment (rule current)) (guardedMotion (rule current)) source.input)
  lexical : ∀ X, (site.chart X).thenMap (baseProjection (scope := sourceScope) form) =
    (arguments.map X).thenMap (source.chart X.old)

end Telescope

set_option genSizeOf false in
/-- A finite sequence may use independently chosen result arities at
    each step. The checked lexical scope advances at the original binder. -/
inductive Tape (host : Host.{u}) :
    {first : Stage (B := B)} → {starting : Scope.{u}} → Site first.old.paths starting →
      RawSignature → Stage (B := B) → Scope.{u} → Type (max (u+3) (v+1)) where
  | finish {first : Stage (B := B)} {starting : Scope.{u}} (site : Site first.old.paths starting) :
    Tape host site [] first starting
  | next {first last : Stage (B := B)} {starting ending : Scope.{u}} {site : Site first.old.paths starting}
      {written : RawType} {rest : RawSignature} {formed : TypeForm starting.total}
      (head : CheckedHead.{u,v} host site written formed) (ready : Admission head)
      (opens : Continuation first site head)
      (tail : Tape host (first := install head ready first rfl) opens.site rest last ending) :
    Tape host site (written :: rest) last ending

namespace Tape

variable {first last : Stage (B := B)} {starting ending : Scope.{u}} {site : Site first.old.paths starting}
  {written : RawSignature} (tape : Tape.{u,v} host site written last ending)

include tape in
theorem checks : checkSignature host starting written = some ending := by
  apply (SignatureKaposiKovacsSyntax.checkSignature_iff host).mpr
  induction tape with
  | finish _ => exact .empty _
  | next h _ _ _ ih => exact .extend h.recipe.derives ih

/-- The final ordinary localized initial model is returned with the
    original unannotated check of the same dependent source sequence. -/
def certified :
    {_initial : Initial (D := Localization.category (D := last.old.models) last.old.Marked) last.center //
      checkSignature host starting written = some ending} :=
  ⟨last.initial, tape.checks⟩

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeCheckedGuardedTelescope
