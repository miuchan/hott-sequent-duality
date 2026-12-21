import CubicalSignatureNativeWrittenBinderCharts
import CubicalSignatureNativePrefixMixedSource

namespace NatCubical.Glue.Sections.SignatureNativeForwardedBinderChartExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsDeclarativeFormations (CodeView code_read_exact)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativeWrittenBinderCharts (SiteChart AlignedOpening externalResult positiveSite positiveResult nativeCarrierChart)
open SignatureNativeSliceShapeCharts (SliceShapeChart)
open SignatureNativePrefixRawArityMonos (constantArity)
open SignatureNativeCompiledAttachmentTower (rawSeed)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {slot : Nat} (original : CodeRead host site (.variable slot))

private theorem view_erases {A : Context.{u}} {value : Value A} {code : Term A russellUniverse.{u}}
    (view : CodeView value code) : value.eraseCore = some (.code code) := by
  cases view <;> rfl

private theorem erasure {scope : Scope.{u}} {code : Term scope.total russellUniverse.{u}}
    (accepted : RawTerm.code host scope (.variable slot) = some code) :
    ∃ value, scope.locals[slot]? = some value ∧ value.eraseCore = some (.code code) := by
  obtain ⟨actual, found, view⟩ := (code_read_exact host scope).mp accepted
  exact ⟨actual, found, view_erases view⟩

variable (domain : Fibrant.{u+1,u} scope.base)

private theorem under_external :
    ∃ code, RawTerm.code host (scope.underExternal domain) (.variable slot) = some code ∧
      code.name = (domain.reindex scope.parameters).family.projection.thenMap original.code.name := by
  obtain ⟨value, found, view⟩ := erasure original.checked
  exact RawTerm.code_under_external host scope domain slot found view

/-- Opening the actual external slot forwards the original checked
    universe without choosing another result index. -/
def externalRead : CodeRead host (site.externalBinder domain) (.variable slot) where
  code := Classical.choose (under_external original domain)
  checked := (Classical.choose_spec (under_external original domain)).1
  index := externalResult (site := site) (result := original.index) domain
  agrees X := by
    have named := (Classical.choose_spec (under_external original domain)).2
    exact (congrArg ((site.externalBinder domain).chart X).thenMap named).trans
      ((congrArg (fun map => map.thenMap original.code.name) (site.external_chart_old domain X)).trans
        (congrArg ((oldInput site.parameter domain).map X).thenMap (original.agrees X)))

private theorem under_positive :
    let read := externalRead original domain
    ∃ code, RawTerm.code host ((scope.underExternal domain).decoded read.code) (.variable (slot + 1)) = some code ∧
      code.name = (Russell.decodeFibrant read.code.name).family.projection.thenMap read.code.name := by
  dsimp only
  let prior := externalRead original domain
  let forget := (Russell.decodeFibrant prior.code.name).family.projection
  obtain ⟨value, found, view⟩ := erasure prior.checked
  obtain ⟨moved, read, movedName⟩ := Value.eraseCore_weaken_code forget view
  refine ⟨moved, ?_, movedName⟩
  change (((scope.underExternal domain).decoded prior.code).locals[slot+1]?).bind
    SignatureKaposiKovacsSyntax.Host.asCode = _
  have retained : ((scope.underExternal domain).decoded prior.code).locals[slot+1]? =
      some (value.weaken forget) := by
    change ((scope.underExternal domain).locals.map (Value.weaken forget))[slot]? = _
    rw [List.getElem?_map, found]
    rfl
  rw [retained]
  unfold SignatureKaposiKovacsSyntax.Host.asCode
  change ((value.weaken forget).eraseCore.bind _) = _
  rw [read]
  rfl

/-- The shifted result variable in the genuinely written positive
    codomain still names the same recursive fibre. -/
def terminalRead : CodeRead host (positiveSite (externalRead original domain)) (.variable (slot+1)) where
  code := Classical.choose (under_positive original domain)
  checked := (Classical.choose_spec (under_positive original domain)).1
  index := positiveResult (externalRead original domain)
  agrees X := by
    let read := externalRead original domain
    have named := (Classical.choose_spec (under_positive original domain)).2
    exact (congrArg ((positiveSite read).chart X).thenMap named).trans
      ((congrArg (fun map => map.thenMap read.code.name)
        ((site.externalBinder domain).positive_chart_old read.code read.index read.agrees X)).trans
        (congrArg ((((site.externalBinder domain).selectedOld read.index).map X)).thenMap (read.agrees X)))

variable {token : Nat} (accepted : host.external.type scope.base token = some domain)

abbrev written := SignatureNativePrefixMixedSource.written token slot

def recipe : Recipe host scope (written (token := token) (slot := slot))
    (.externalProduct (domain.reindex scope.parameters)
      (.inductiveProduct (externalRead original domain).code (.decoded (terminalRead original domain).code))) :=
  .external accepted (.positive (externalRead original domain).checked (.decoded (terminalRead original domain).checked))

def opening : Opening host P (recipe original domain accepted) site
    (.decoded (terminalRead original domain).checked) (positiveSite (externalRead original domain)) :=
  .external site accepted _ (.positive (externalRead original domain).checked _ (.fibre (externalRead original domain))
    (.done _ _))

def aligned : AlignedOpening host P (opening original domain accepted) original.index (terminalRead original domain).index :=
  .external site accepted _ original.index
    (.positive (externalRead original domain) _ (.done _ _ _))

variable (model : P.models.Obj)

abbrev seed := rawSeed (entry := (SignatureNativePrefixDisplayPresentation.native P.paths).endpoint) model

/-- The initial selected site is fixed at the actual resolved model;
    the positive opening adds the varying recursive carrier. -/
def initialChart : SiteChart site original.index (seed model) where
  arity := constantArity ⟨site.input.space model, original.index.map model⟩
  generated := .fixed _
  parameter := ⟨fun _ => site.parameter.map model, fun _ => rfl⟩
  comparison := SliceShapeChart.fixedChart (X := model) original.index (seed model)
  profile := rfl

/-- The actual external-then-positive written spine has a generated
    raw chart, including the new external slot and recursive value. -/
def checkedChart : AlignedOpening.Readback (opening original domain accepted)
    (terminalRead original domain).index (initialChart original model) :=
  AlignedOpening.compile (nativeCarrierChart (P := P.paths) (X := model))
    (aligned original domain accepted) (initialChart original model)

include accepted in
theorem source_accepts :
    SignatureKaposiKovacsSyntax.RawType.elaborate host scope (written (token := token) (slot := slot)) =
      some (.externalProduct (domain.reindex scope.parameters)
        (.inductiveProduct (externalRead original domain).code (.decoded (terminalRead original domain).code))) :=
  (recipe original domain accepted).source_replay

end
end NatCubical.Glue.Sections.SignatureNativeForwardedBinderChartExample
