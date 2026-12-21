import CubicalSignatureNativeSliceShapeCharts
import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativeMixedRecipeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeWrittenBinderCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals projection)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeSliceShapeCharts (SliceShapeChart ComparisonChart compatibleChart compatibleChart_left
  compatibleChart_right rawCompatibleLeft rawCompatibleRight)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison compatible constantArity variableArity)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativePrefixRelativeMapSpaces (Product fst tensor)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {X : C.Obj} {scope : Scope.{u}}

/-- At one resolved prefix model, the recognized source site has its
    own raw recipe and exact result and external-profile reads. -/
structure SiteChart (site : Site P scope) (result : Morphism site.input D)
    (seed : Object (D.space X)) where
  arity : Endofunctor (D.space X)
  generated : Generated arity
  parameter : Parameter arity scope.base
  comparison : SliceShapeChart result seed arity
  profile : comparison.Profile site.parameter parameter

namespace SiteChart

variable {site : Site P scope} {result : Morphism site.input D} {seed : Object (D.space X)}
  (chart : SiteChart site result seed)

theorem profile_backward :
    chart.comparison.cells.backward.thenMap (site.parameter.map X) = chart.parameter.map seed := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (chart.comparison.cells.backward.apply point)) chart.profile).symm.trans
    (congrArg (chart.parameter.map seed).apply (chart.comparison.cells.forward_backward point))

end SiteChart

section RawExternal

variable {A K Q : Context.{u}} {F : Endofunctor A} (parameter : Parameter F K) (q : Map Q K)

def fixedOver (A K : Context.{u}) : Object A :=
  ⟨Product A K, fst A K⟩

/-- Keep the entire old result and external profile through each raw
    slice map, including maps between intermediate nonfibrant carriers. -/
def readProfile : Comparison F (constantArity (fixedOver A K)) where
  value T := ⟨⟨fun point => ((F.obj T).project.apply point, (parameter.map T).apply point),
    fun point sub => Prod.ext ((F.obj T).project.natural point sub) ((parameter.map T).natural point sub)⟩, rfl⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) (F.map f).property).symm
    (congrArg (fun map => map.apply point) (parameter.natural f)).symm)

def fixedDomain : Comparison (constantArity (fixedOver A Q)) (constantArity (fixedOver A K)) where
  value _ := ⟨tensor (Map.identityMap A) q, rfl⟩
  natural _ := rfl

abbrev externalArity : Endofunctor A := compatible (readProfile parameter) (fixedDomain (A := A) q)

def externalParameter : Parameter (externalArity parameter q) Q where
  map _ := ⟨fun point => point.val.2.2, fun _ _ => rfl⟩
  natural _ := rfl

def externalRecipe (prior : Generated F) : Generated (externalArity parameter q) :=
  .compare (readProfile parameter) (fixedDomain q) prior (.fixed _) (.fixed _)

end RawExternal

section External

variable {site : Site P scope} {result : Morphism site.input D} {seed : Object (D.space X)}
  (prior : SiteChart site result seed) (domain : Fibrant.{u+1,u} scope.base)

abbrev externalResult : Morphism (site.externalBinder domain).input D :=
  (oldInput site.parameter domain).thenMap result

private abbrev domainMap := domain.family.projection
private abbrev oldChart := prior.comparison.cells

/-- Open a lexical external binder with the actual domain chosen by the
    host. The extra copy of the result index is forced by the raw pair,
    and the new external parameter is the original chosen slot. -/
def externalChart : SiteChart (site.externalBinder domain) (externalResult (result := result) domain) seed where
  arity := externalArity prior.parameter (domainMap domain)
  generated := externalRecipe prior.parameter (domainMap domain) prior.generated
  parameter := externalParameter prior.parameter (domainMap domain)
  comparison := {
    cells := {
      forward := ⟨fun point =>
        let old := (oldChart prior).forward.apply point.val.1
        ⟨(old, ((prior.arity.obj seed).project.apply old, point.val.2)), Prod.ext rfl
          (point.property.trans (congrArg (fun map => map.apply point.val.1) prior.profile).symm)⟩,
        fun point sub => Subtype.ext (Prod.ext ((oldChart prior).forward.natural point.val.1 sub)
          (Prod.ext (((prior.arity.obj seed).project.natural ((oldChart prior).forward.apply point.val.1) sub).trans
            (congrArg (prior.arity.obj seed).project.apply ((oldChart prior).forward.natural point.val.1 sub))) rfl))⟩
      backward := ⟨fun point =>
        ⟨((oldChart prior).backward.apply point.val.1, point.val.2.2),
          (congrArg Prod.snd point.property).trans
            (congrArg (fun map => map.apply point.val.1) prior.profile_backward).symm⟩,
        fun point sub => Subtype.ext (Prod.ext ((oldChart prior).backward.natural point.val.1 sub) rfl)⟩
      backward_forward point := Subtype.ext (Prod.ext ((oldChart prior).backward_forward point.val.1) rfl)
      forward_backward point :=
        let same := (oldChart prior).forward_backward point.val.1
        Subtype.ext (Prod.ext same
          (Prod.ext ((congrArg (prior.arity.obj seed).project.apply same).trans
            (congrArg Prod.fst point.property).symm) rfl)) }
    result := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.val.1) prior.comparison.result }
  profile := rfl

theorem externalChart_old :
    (externalChart prior domain).comparison.cells.forward.thenMap
        (rawCompatibleLeft (seed := seed) (readProfile prior.parameter) (fixedDomain (domainMap domain))).val =
      ((oldInput site.parameter domain).map X).thenMap prior.comparison.cells.forward :=
  rfl

end External

section Positive

variable {site : Site P scope} {seed : Object ((indices P).space X)}

def resultComparison {A : Context.{u}} (raw : Endofunctor A) :
    Comparison raw (constantArity (⟨A, Map.identityMap A⟩ : Object A)) where
  value T := ⟨(raw.obj T).project, rfl⟩
  natural move := Subtype.ext (raw.map move).property.symm

/-- Read the active native total in the exact small seed representation
    supplied by the prefix itself. -/
def nativeCarrierChart :
    SliceShapeChart (projection P)
      (rawSeed (entry := (SignatureNativePrefixDisplayPresentation.native P).endpoint) X)
      (variableArity ((indices P).space X)) :=
  ⟨((SignatureNativePrefixDisplayPresentation.native P).read X).symm,
    (SignatureNativePrefixDisplayPresentation.native P).backward_over X⟩

variable {host : Host.{u}} {written : RawTerm} (read : CodeRead host site written)
  (prior : SiteChart site read.index seed)
  (active : SliceShapeChart (projection P) seed (variableArity ((indices P).space X)))

abbrev positiveSite := site.positiveBinder read.code read.index read.agrees

abbrev positiveResult : Morphism (positiveSite read).input (indices P) :=
  (site.selectedOld read.index).thenMap read.index

private abbrev positiveRaw := compatible (resultComparison prior.arity) (resultComparison (variableArity _))

private def positiveParameter : Parameter (positiveRaw read prior) scope.base where
  map T := ⟨fun point => (prior.parameter.map T).apply point.val.1,
    fun point sub => (prior.parameter.map T).natural point.val.1 sub⟩
  natural f := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.val.1) (prior.parameter.natural f)

private def indexChart :
    SliceShapeChart (Morphism.id (indices P)) seed
      (constantArity (⟨(indices P).space X, Map.identityMap _⟩ : Object ((indices P).space X))) :=
  ⟨⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩, rfl⟩

/-- A checked positive domain at the selected common result binds the
    actual native member. Its exact decoded projection is the same
    compatible pair used by the raw recursive arity. -/
def positiveChart : SiteChart (positiveSite read) (positiveResult read) seed where
  arity := positiveRaw read prior
  generated := .compare (resultComparison prior.arity) (resultComparison (variableArity _))
    prior.generated .carrier (.fixed _)
  parameter := positiveParameter read prior
  comparison :=
    compatibleChart read.index (projection P) read.index (projection P) (Morphism.id (indices P))
      prior.comparison active indexChart (resultComparison prior.arity) (resultComparison (variableArity _))
      prior.comparison.result active.result
  profile := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.val.1) prior.profile

theorem positiveChart_old :
    (positiveChart read prior active).comparison.cells.forward.thenMap
        (rawCompatibleLeft (seed := seed) (resultComparison prior.arity) (resultComparison (variableArity _))).val =
      ((site.selectedOld read.index).map X).thenMap prior.comparison.cells.forward := rfl

theorem positiveChart_member :
    (positiveChart read prior active).comparison.cells.forward.thenMap
        (rawCompatibleRight (seed := seed) (resultComparison prior.arity) (resultComparison (variableArity _))).val =
      ((site.selectedMember read.index).map X).thenMap active.cells.forward := rfl

end Positive

section CheckedSpine

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)

variable {priorPrefix : Prefix B}

/-- The already checked opening trace is aligned with one recursive
    result slice. A positive fibre uses its actual read index. An
    external opening inherits the previous index through its original
    projection. -/
inductive AlignedOpening (host : Host.{u}) (priorPrefix : Prefix B) :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site priorPrefix.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site priorPrefix.paths lastScope} →
    Opening host priorPrefix recipe site last reached →
    Morphism site.input (indices priorPrefix.paths) → Morphism reached.input (indices priorPrefix.paths) → Type (u+3) where
  | done {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
      (recipe : Recipe host scope written formed) (site : Site priorPrefix.paths scope)
      (index : Morphism site.input (indices priorPrefix.paths)) :
      AlignedOpening host priorPrefix (.done recipe site) index index
  | external {scope : Scope.{u}} {token body domain codomain} (site : Site priorPrefix.paths scope)
      (read : host.external.type scope.base token = some domain)
      (tail : Recipe host (scope.underExternal domain) body codomain)
      {lastScope terminal lastForm} {last : Recipe host lastScope terminal lastForm}
      {reached : Site priorPrefix.paths lastScope}
      {opening : Opening host priorPrefix tail (site.externalBinder domain) last reached}
      (start : Morphism site.input (indices priorPrefix.paths)) {finish : Morphism reached.input (indices priorPrefix.paths)} :
      AlignedOpening host priorPrefix opening (externalResult (site := site) (result := start) domain) finish →
      AlignedOpening host priorPrefix (.external site read tail opening) start finish
  | positive {scope : Scope.{u}} {domain body} {site : Site priorPrefix.paths scope}
      (read : CodeRead host site domain) {codomain : TypeForm (scope.decoded read.code).total}
      (tail : Recipe host (scope.decoded read.code) body codomain)
      {lastScope terminal lastForm} {last : Recipe host lastScope terminal lastForm}
      {reached : Site priorPrefix.paths lastScope} {opening : Opening host priorPrefix tail (positiveSite read) last reached}
      {finish : Morphism reached.input (indices priorPrefix.paths)} :
      AlignedOpening host priorPrefix opening (positiveResult read) finish →
      AlignedOpening host priorPrefix (.positive read.checked tail (.fibre read) opening) read.index finish

namespace AlignedOpening

variable {host : Host.{u}} {model : priorPrefix.models.Obj}
  {seed : Object ((indices priorPrefix.paths).space model)}

/-- The terminal chart projects to the original raw argument. Its
    equation retains the actual arity projection of the written opening. -/
structure Readback {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {site : Site priorPrefix.paths scope}
    {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
    {last : Recipe host lastScope terminal lastForm} {reached : Site priorPrefix.paths lastScope}
    (opening : Opening host priorPrefix recipe site last reached)
    {start : Morphism site.input (indices priorPrefix.paths)} (finish : Morphism reached.input (indices priorPrefix.paths))
    (prior : SiteChart site start seed) where
  result : SiteChart reached finish seed
  earlier : SignatureNativePrefixRecursiveCellTower.Move (result.arity.obj seed) (prior.arity.obj seed)
  reads : result.comparison.cells.forward.thenMap earlier.val =
    (opening.arityProjection.map model).thenMap prior.comparison.cells.forward


/-- Through the actual scoped opening, projecting the terminal raw
    argument reads the original lexical scope on every probe. -/
theorem Readback.lexical {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {site : Site priorPrefix.paths scope}
    {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
    {last : Recipe host lastScope terminal lastForm} {reached : Site priorPrefix.paths lastScope}
    {opening : Opening host priorPrefix recipe site last reached}
    {start : Morphism site.input (indices priorPrefix.paths)} {finish : Morphism reached.input (indices priorPrefix.paths)}
    {prior : SiteChart site start seed} (read : Readback opening finish prior) :
    (read.result.comparison.cells.forward.thenMap read.earlier.val).thenMap
        (prior.comparison.cells.backward.thenMap (site.chart model)) =
      (reached.chart model).thenMap opening.sourceProjection := by
  let priorMap := (prior.comparison.cells.backward).thenMap (site.chart model)
  let arguments := opening.arityProjection.map model
  have removesChart : (arguments.thenMap prior.comparison.cells.forward).thenMap priorMap =
      arguments.thenMap (site.chart model) :=
    Map.equal_of_apply_eq fun point =>
      congrArg (site.chart model).apply (prior.comparison.cells.backward_forward (arguments.apply point))
  exact (congrArg (fun map => map.thenMap priorMap) read.reads).trans
    (removesChart.trans (opening.chart_projects model).symm)

variable (active : SliceShapeChart (projection priorPrefix.paths) seed (variableArity ((indices priorPrefix.paths).space model)))

/-- Compile the raw arity from the actual checked source opening trace.
    No parsing or selection of a different binder is used here. -/
def compile :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site priorPrefix.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site priorPrefix.paths lastScope} →
    {opening : Opening host priorPrefix recipe site last reached} →
    {start : Morphism site.input (indices priorPrefix.paths)} → {finish : Morphism reached.input (indices priorPrefix.paths)} →
    AlignedOpening host priorPrefix opening start finish →
    (prior : SiteChart site start seed) → Readback opening finish prior
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .done _ _ _, prior =>
      ⟨prior, .id _, rfl⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ _ child, prior =>
      let step := rawCompatibleLeft (seed := seed) (readProfile prior.parameter) (fixedDomain domain.family.projection)
      let inner := compile child (externalChart prior domain)
      ⟨inner.result, inner.earlier.thenDo step,
        (congrArg (fun map => map.thenMap step.val) inner.reads).trans
          (congrArg (fun edge => (Opening.arityProjection _ |>.map model).thenMap edge) (externalChart_old prior domain))⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .positive read _ child, prior =>
      let step := rawCompatibleLeft (seed := seed) (resultComparison prior.arity) (resultComparison (variableArity _))
      let inner := compile child (positiveChart read prior active)
      ⟨inner.result, inner.earlier.thenDo step,
        (congrArg (fun map => map.thenMap step.val) inner.reads).trans
          (congrArg (fun edge => (Opening.arityProjection _ |>.map model).thenMap edge) (positiveChart_old read prior active))⟩

end AlignedOpening
end CheckedSpine

end
end NatCubical.Glue.Sections.SignatureNativeWrittenBinderCharts
