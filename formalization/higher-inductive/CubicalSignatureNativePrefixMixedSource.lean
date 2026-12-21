import CubicalSignatureNativePrefixRecipeCompiler
import CubicalSignatureNativeMemberPathTraceMaps

namespace NatCubical.Glue.Sections.SignatureNativePrefixMixedSource

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices projection)
open SignatureNativePrefixRecipeCompiler (Layout Compiled Result)
open SignatureNativeCompiledTelescope (Prefix Declaration Telescope)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativeGuardedCellFilling (inclusion)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (host : Host.{u}) (site : Site P.paths scope)

section ForwardedUniverse

variable (slot : Nat) {value : Value scope.total} {code : Term scope.total russellUniverse.{u}}
  (declared : scope.locals[slot]? = some value) (isCode : value.eraseCore = some (.code code))
  (index : Morphism site.input (indices P.paths))
  (fits : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (P.carrier.obj X)))
  {A : Fibrant.{u+1,u} scope.base} {token : Nat} (hostRead : host.external.type scope.base token = some A)

def written (token slot : Nat) : RawType :=
  .externalProduct token (.positiveProduct (.variable slot) (.decode (.variable (slot+1))))

private abbrev outerRead :=
  RawTerm.code_under_external host scope A slot declared isCode

abbrev externalCode := Classical.choose (outerRead host slot declared isCode (A := A))

private theorem reads_external :
    RawTerm.code host (scope.underExternal A) (.variable slot) = some (externalCode host slot declared isCode (A := A)) :=
  (Classical.choose_spec (outerRead host slot declared isCode (A := A))).1

private theorem external_name :
    (externalCode host slot declared isCode (A := A)).name =
      (A.reindex scope.parameters).family.projection.thenMap code.name :=
  (Classical.choose_spec (outerRead host slot declared isCode (A := A))).2

private abbrev afterExternal := site.externalBinder A

private abbrev selectedIndex : Morphism (afterExternal site (A := A)).input (indices P.paths) :=
  (oldInput site.parameter A).thenMap index

include fits in
private theorem external_agrees (X : P.models.Obj) :
    ((afterExternal site (A := A)).chart X).thenMap (externalCode host slot declared isCode (A := A)).name =
      ((selectedIndex site index (A := A)).map X).thenMap (classify (P.carrier.obj X)) :=
  (congrArg ((afterExternal site (A := A)).chart X).thenMap (external_name host slot declared isCode)).trans
    ((congrArg (fun map => map.thenMap code.name) (site.external_chart_old A X)).trans
      (congrArg ((oldInput site.parameter A).map X).thenMap (fits X)))

private theorem weaken_code_next (prior : Scope.{u}) (domain : Term prior.total russellUniverse.{u})
    {entry : Value prior.total} {old : Term prior.total russellUniverse.{u}}
    (read : prior.locals[slot]? = some entry) (asCode : entry.eraseCore = some (.code old)) :
    ∃ shifted, RawTerm.code host (prior.decoded domain) (.variable (slot+1)) = some shifted ∧
      shifted.name = (Russell.decodeFibrant domain.name).family.projection.thenMap old.name := by
  let forget := (Russell.decodeFibrant domain.name).family.projection
  obtain ⟨shifted, taken, same⟩ := Value.eraseCore_weaken_code forget asCode
  refine ⟨shifted, ?_, same⟩
  change ((prior.decoded domain).locals[slot+1]?).bind SignatureKaposiKovacsSyntax.Host.asCode = some shifted
  have selects : (prior.decoded domain).locals[slot+1]? = some (entry.weaken forget) := by
    change (prior.locals.map (Value.weaken forget))[slot]? = _
    rw [List.getElem?_map, read]
    rfl
  rw [selects]
  change SignatureKaposiKovacsSyntax.Host.asCode (entry.weaken forget) = _
  unfold SignatureKaposiKovacsSyntax.Host.asCode
  rw [taken]
  rfl

private theorem erase_code_view {T : Context.{u}} {entry : Value T}
    {code : Term T russellUniverse.{u}} (read : SignatureKaposiKovacsDeclarativeFormations.CodeView entry code) :
    entry.eraseCore = some (.code code) := by
  cases read <;> rfl

private theorem afterPositive_reads :
    ∃ shifted, RawTerm.code host ((scope.underExternal A).decoded (externalCode host slot declared isCode (A := A)))
      (.variable (slot+1)) = some shifted ∧
      shifted.name = (Russell.decodeFibrant (externalCode host slot declared isCode (A := A)).name).family.projection.thenMap
        (externalCode host slot declared isCode (A := A)).name := by
  let outer : Scope.{u} := scope.underExternal A
  let known := externalCode host slot declared isCode (A := A)
  have checked := reads_external host slot declared isCode (A := A)
  obtain ⟨found, selected, read⟩ := (SignatureKaposiKovacsDeclarativeFormations.code_read_exact host outer).mp checked
  have entry := selected
  change outer.locals[slot]? = some found at entry
  exact weaken_code_next host slot outer known entry (erase_code_view read)

abbrev resultCode := Classical.choose (afterPositive_reads host slot declared isCode (A := A))

private abbrev afterPositive :=
  (afterExternal site (A := A)).positiveBinder (externalCode host slot declared isCode (A := A))
    (selectedIndex site index (A := A)) (external_agrees host site slot declared isCode index fits (A := A))

private abbrev outputIndex : Morphism (afterPositive host site slot declared isCode index fits (A := A)).input (indices P.paths) :=
  ((afterExternal site (A := A)).selectedOld (selectedIndex site index (A := A))).thenMap (selectedIndex site index (A := A))

private theorem result_agrees (X : P.models.Obj) :
    ((afterPositive host site slot declared isCode index fits (A := A)).chart X).thenMap
        (resultCode host slot declared isCode (A := A)).name =
      ((outputIndex host site slot declared isCode index fits (A := A)).map X).thenMap (classify (P.carrier.obj X)) :=
  (congrArg ((afterPositive host site slot declared isCode index fits (A := A)).chart X).thenMap
    (Classical.choose_spec (afterPositive_reads host slot declared isCode (A := A))).2).trans
    ((congrArg (fun map => map.thenMap (externalCode host slot declared isCode (A := A)).name)
      ((afterExternal site (A := A)).positive_chart_old (externalCode host slot declared isCode (A := A))
        (selectedIndex site index (A := A)) (external_agrees host site slot declared isCode index fits (A := A)) X)).trans
          (congrArg (((afterExternal site (A := A)).selectedOld (selectedIndex site index (A := A))).map X).thenMap
            (external_agrees host site slot declared isCode index fits (A := A) X)))

abbrev formation : TypeForm scope.total :=
  .externalProduct (A.reindex scope.parameters) (.inductiveProduct (externalCode host slot declared isCode (A := A))
    (.decoded (resultCode host slot declared isCode (A := A))))

def recipe : Recipe host scope (written token slot) (formation host slot declared isCode (A := A)) :=
  .external hostRead (.positive (reads_external host slot declared isCode)
    (.decoded (Classical.choose_spec (afterPositive_reads host slot declared isCode)).1))

/-- A genuine written external binder followed by a positive binder and a
    forwarded universe variable becomes a generated native arity. -/
def compile : Compiled host scope (written token slot) (formation host slot declared isCode (A := A)) P :=
  SignatureNativePrefixRecipeCompiler.compile (recipe host slot declared isCode hostRead)
    (.external hostRead _ site (.positive (reads_external host slot declared isCode) _ _
      (selectedIndex site index) (external_agrees host site slot declared isCode index fits)
      (.decoded (Classical.choose_spec (afterPositive_reads host slot declared isCode)).1
        (afterPositive host site slot declared isCode index fits) (outputIndex host site slot declared isCode index fits)
        (result_agrees host site slot declared isCode index fits))))

/-- Install the checked mixed source as an actual point rule in the current prefix. -/
def point : Declaration P := (compile host site slot declared isCode index fits hostRead).result.point

/-- A subsequent path declaration reads the original chosen point as both
    endpoints, at its same earlier argument. -/
def pathAfterPoint : Declaration (point host site slot declared isCode index fits hostRead).next :=
  let first := point host site slot declared isCode index fits hostRead
  Declaration.pathInput first.retainedInput
    (first.value.thenMap (projection first.next.paths)) (fun _ => first.value)

def telescope :
    Telescope P (pathAfterPoint host site slot declared isCode index fits hostRead).next :=
  .step (point host site slot declared isCode index fits hostRead)
    (.step (pathAfterPoint host site slot declared isCode index fits hostRead) (.empty _))

theorem telescope_length :
    (telescope host site slot declared isCode index fits hostRead).length = 2 := rfl

end ForwardedUniverse

end
end NatCubical.Glue.Sections.SignatureNativePrefixMixedSource
