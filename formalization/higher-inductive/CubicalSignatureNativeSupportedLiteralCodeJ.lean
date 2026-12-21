import CubicalSignatureNativeSupportedCodeJMethod
import CubicalSignatureKaposiKovacsDeclarativeFormations

namespace NatCubical.Glue.Sections.SignatureNativeSupportedLiteralCodeJ

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Synthesized Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixArityLimits (constantMorphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath opened)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureLexicalReflexivityRecheck (codeReflexivity code_cube)
open ConstructorIdentityIntegration (NamedLine)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativePrefixEndpointTotals (total)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P scope}
  {start motive method endpoint : RawTerm} (code : Body host site start)
  (found : Elimination host scope start motive method endpoint (.codeRefl start))

abbrev codes : Universe P := ⟨site.input, site.supported, fun X => (code.endpoint.family X).classify⟩

def centerAt {term : Term scope.total russellUniverse.{u}} (same : code.code = term) :
    Center site (codes code) term where
  native := Morphism.id _
  observes X := (code.names X).trans (congrArg (site.chart X).thenMap (congrArg Term.name same))

abbrev center := centerAt code (Option.some.inj (code.checked.symm.trans found.startAt))

private def lineOf {A : Context.{u}} : Synthesized A → Option (NamedLine A russellUniverse.{u})
  | .codePath type value => some (SignatureLexical.largeLine type value)
  | _ => none

private theorem reflexive_line :
    found.selected.line = SignatureLexical.largeLine (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first) := by
  have written : RawTerm.elaborate host scope (.codeRefl start) =
      some (.core (.codePath (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first))) :=
    (SignatureKaposiKovacsDeclarativeFormations.codeRefl_exact host scope).mpr ⟨_, found.startAt, rfl⟩
  have checked : (RawTerm.elaborate host scope (.codeRefl start)).bind Value.eraseCore =
      some (.codePath (CodeIdentity.reflexive found.first.name) (codeReflexivity found.first)) := by
    rw [written]
    rfl
  exact Option.some.inj (congrArg (fun value => value.bind lineOf) (found.selected_path_checked.symm.trans checked))

def proofPath : CallPath found (center code found) where
  value := constantMorphism _
  starts := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => restrict_weaken_close _ point false)
  observation X {_} point := by
    let observed := (code.endpoint.family X).classify
    have name : observed.apply point = found.first.name.apply ((site.chart X).apply point) :=
      congrArg (fun map => map.apply point) ((center code found).observes X)
    exact ((observed.natural point CubeSub.weaken).symm.trans
      (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) name)).trans
        ((code_cube found.first ((site.chart X).apply point)).symm.trans
          (congrArg (fun line => line.value ((site.chart X).apply point)) (reflexive_line found).symm))

def endpointBody : Body host (opened (center code found)) (.variable 1) :=
  Body.endpointOf (center code found) code.endpoint code.motion (fun _ => rfl) code.matching

section Method

variable (body : Body host (opened (center code found)) motive)

/-- A supported native method and proof, with the original method
    observed on every actual caller point. The filler exists uniformly. -/
structure Checked where
  native : Prepared found (center code found) body
  path : ∀ X d (point : (site.input.space X).At d), Prepared.PathObserved native X point
  method : ∀ X d (point : (site.input.space X).At d), Prepared.MethodObserved native X point

def prepare (stored : LocalPayload site.input) : Option (Checked code found body) :=
  (SignatureNativeSupportedCodeJMethod.prepare found (center code found) body (proofPath code found) stored).map fun checked =>
    ⟨checked.native, checked.path, checked.method⟩

namespace Checked

variable {code found body} (checked : Checked code found body)

abbrev selection (X : P.models.Obj) := (checked.native.select X).thenMap (checked.native.roof.read.map X)

private abbrev Arrows :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (selection checked X).thenMap ((total checked.native.resultDisplay checked.native.resultMotion).change f) =
      (site.input.change f).thenMap (selection checked Y)

private abbrev Motion :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (selection checked (P.paths f).apex).thenMap ((total checked.native.resultDisplay checked.native.resultMotion).motion f) =
      (site.input.motion f).thenMap (applyPaths (selection checked Y))

theorem observes (X : P.models.Obj) :
    (selection checked X).thenMap (Russell.classifyTotal (checked.native.resultDisplay.family X)).value =
      (site.chart X).thenMap (observeMember (jMember found)) :=
  Map.equal_of_apply_eq fun point =>
    checked.native.selected_observes X point (checked.path X _ point) (checked.method X _ point)

private def sectionAt (arrows : Arrows checked) (motion : Motion checked) : LocalPayload site.input where
  family := checked.native.resultDisplay
  motion := checked.native.resultMotion
  value := ⟨selection checked, arrows, motion⟩
  over := by
    apply Morphism.ext
    funext X
    have projects := congrArg
      (fun (map : Morphism checked.native.resolution.arity site.input) => map.map X) checked.native.roof_over
    exact (congrArg (checked.native.select X).thenMap projects).trans (checked.native.select_over X)

/-- Use the original chosen result as a strict section when its full
    model and path laws hold. The native call retains its uniform resolution. -/
def strict : Option (LocalPayload site.input) := by
  classical
  exact if laws : Arrows checked ∧ Motion checked then some (sectionAt checked laws.1 laws.2) else none

end Checked
end Method
end
end NatCubical.Glue.Sections.SignatureNativeSupportedLiteralCodeJ
