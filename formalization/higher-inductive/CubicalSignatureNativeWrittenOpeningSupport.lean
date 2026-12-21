import CubicalSignatureNativeWrittenBinderCharts
import CubicalSignatureNativeRawAritySmallSupport

namespace NatCubical.Glue.Sections.SignatureNativeWrittenOpeningSupport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices projection)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixRawArityMonos (constantArity variableArity)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeSliceShapeCharts (SliceShapeChart)
open SignatureNativeWrittenBinderCharts
  (SiteChart AlignedOpening externalChart positiveChart nativeCarrierChart)
open SignatureNativeRawAritySmallSupport (Supported)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {model : P.models.Obj}
  {seed : Object ((indices P.paths).space model)}

section Support

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site P.paths scope}
  {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
  {last : Recipe host lastScope terminal lastForm} {reached : Site P.paths lastScope}
  {opening : Opening host P recipe site last reached}
  {start : Morphism site.input (indices P.paths)} {finish : Morphism reached.input (indices P.paths)}
  (trace : AlignedOpening host P opening start finish)
  (active : SliceShapeChart (projection P.paths) seed (variableArity ((indices P.paths).space model)))

/-- Follow the actual written opening. An external binder is a
compatible pair with a fixed lexical slot. A positive binder pairs
with the active recursive carrier over the actual selected index.
Neither step introduces a table-support requirement. -/
theorem compile_supported {Support : Type u} (prior : SiteChart site start seed)
    (bounded : Supported Support prior.generated) :
    Supported Support ((AlignedOpening.compile active trace prior).result.generated) := by
  induction trace with
  | done _ _ _ => exact bounded
  | external _ _ _ _ rest read =>
    exact read (externalChart prior _) ⟨bounded, True.intro, True.intro⟩
  | positive domain _ rest read =>
    exact read (positiveChart domain prior active) ⟨bounded, True.intro, True.intro⟩

end Support

/-- The lexical source context is held at its actual probe model.
The varying recursive arguments are precisely the subsequent positive
openings of this chart. -/
def fixedChart {scope : Scope.{u}} (model : P.models.Obj) (site : Site P.paths scope)
    (result : Morphism site.input (indices P.paths)) :
    SiteChart site result (rawSeed (entry := (native P.paths).endpoint) model) where
  arity := constantArity ⟨site.input.space model, result.map model⟩
  generated := .fixed _
  parameter := ⟨fun _ => site.parameter.map model, fun _ => rfl⟩
  comparison := SliceShapeChart.fixedChart (X := model) result _
  profile := rfl

variable {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site P.paths scope}
  {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
  {last : Recipe host lastScope terminal lastForm} {reached : Site P.paths lastScope}
  {opening : Opening host P recipe site last reached}
  {start : Morphism site.input (indices P.paths)} {finish : Morphism reached.input (indices P.paths)}
  (trace : AlignedOpening host P opening start finish) (model : P.models.Obj)

/-- No terminal raw arity chart is required for an actual checked
aligned spine starting from a fixed lexical source context. -/
abbrev compiled := AlignedOpening.compile (nativeCarrierChart (P := P.paths) (X := model)) trace
  (fixedChart model site start)

/-- The same support works at every reached site and for every written
length. The original relative Kan boxes add their own support later. -/
theorem compiled_supported {Support : Type u} : Supported Support (compiled trace model).result.generated :=
  compile_supported trace (nativeCarrierChart (P := P.paths) (X := model)) (fixedChart model site start) True.intro

end
end NatCubical.Glue.Sections.SignatureNativeWrittenOpeningSupport
