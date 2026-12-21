import CubicalSignatureNativeWrittenGeneratedOpening
import CubicalSignatureNativeRaisedGeneratedGuardedDensity

namespace NatCubical.Glue.Sections.SignatureNativeRaisedWrittenRelativeOpening

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeSliceShapeCharts (SliceShapeChart)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativeWrittenGeneratedOpening (CoveredOpening seed)
open SignatureNativeIndexedWrittenFreeModels (CheckedRule)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeRaisedGeneratedGuardedDensity (completed kan markedRoofs)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse Functor)
open RoofNerves
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u v w r

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- The actual checked written head opens through typed ordinary,
member-identity and external declarations, ending at its original
decoded result. Its last raw arity chart is computed by the trace. -/
structure Declaration (P : Prefix B) (X : P.models.Obj) where
  host : Host.{u}
  scope : Scope.{u}
  site : Site P.paths scope
  written : RawType
  formed : TypeForm scope.total
  recipe : Recipe host scope written formed
  lastScope : Scope.{u}
  reached : Site P.paths lastScope
  resultSource : RawTerm
  resultRead : CodeRead host reached resultSource
  opening : Opening host P recipe site (.decoded resultRead.checked) reached
  start : Morphism site.input (indices P.paths)
  initial : SiteChart site start (seed X)
  covered : CoveredOpening host P X opening initial resultRead.index

namespace Declaration

variable {X : P.models.Obj} (decl : Declaration P X)

theorem checks : RawType.elaborate decl.host decl.scope decl.written = some decl.formed :=
  decl.recipe.source_replay

def target : Target (native P.paths).endpoint decl.host decl.reached decl.resultSource :=
  ⟨decl.resultRead.code, decl.resultRead.checked, decl.resultRead.index, decl.resultRead.agrees⟩

abbrev chart := decl.covered.compile.result

variable {full : Guard decl.lastScope.base} {I : Type v}
  (presentation : Presentation (motion := (native P.paths).motions) decl.target full I)

def arityChart : SignatureNativeGeneratedCompiledTower.ArityChart presentation.rule X decl.chart.parameter :=
  SliceShapeChart.toArityChart presentation.rule decl.chart.parameter decl.chart.comparison decl.chart.profile

/-- The old Generated certificate comes from the exact checked opening.
The only boundary premises are the original individual raw term
readings and their original typed overlap. No raw terminal chart or
higher interpretation is supplied independently. -/
def checkedRule
    (faces : ∀ i, SignatureNativeRawValueReads.Face X presentation decl.chart.parameter (decl.arityChart presentation) i)
    (overlap : Overlap decl.chart.parameter (fun i => (faces i).expression)) :
    CheckedRule.{u,v} (motion := (native P.paths).motions) X :=
  { host := decl.host
    scope := decl.lastScope
    site := decl.reached
    written := decl.resultSource
    target := decl.target
    full := full
    labels := I
    presentation := presentation
    input := decl.chart.arity
    parameter := decl.chart.parameter
    chart := decl.arityChart presentation
    faces := faces
    overlap := overlap
    recipe := decl.chart.generated }

end Declaration

/- A labelled head retains the original written type, its evaluated
relative input, and all of its independently checked face terms. -/
structure Constructor (P : Prefix B) (X : P.models.Obj) where
  declaration : Declaration P X
  full : Guard declaration.lastScope.base
  labels : Type v
  presentation : Presentation (motion := (native P.paths).motions) declaration.target full labels
  faces : ∀ i, SignatureNativeRawValueReads.Face X presentation declaration.chart.parameter
    (declaration.arityChart presentation) i
  overlap : Overlap declaration.chart.parameter (fun i => (faces i).expression)

abbrev Constructor.checked {X : P.models.Obj} (source : Constructor.{u,v} P X) :
    CheckedRule.{u,v} (motion := (native P.paths).motions) X :=
  source.declaration.checkedRule source.presentation source.faces source.overlap

variable {X : P.models.Obj} {Label : Type (u+1)} (constructors : Label → Constructor.{u,v} P X)

abbrev checked := fun i => (constructors i).checked

/-- This is the joint model of the actual checked written declarations,
including those taking entire member-identity arguments. -/
abbrev installed := completed (checked constructors)
def installedKan := kan (checked constructors)
def installedOutgoing := markedRoofs (checked constructors)

section Realize

-- A raised recursive model has object and arrow universes differing
-- by one. Use the actual nerve at their maximum, with no change to
-- its cubes or strict morphisms.
private def mixedNerve (E : SortCategory.{w,r}) : Simplicial.{max w r} :=
  ⟨Nerve.Simplex E, fun a x => Nerve.restrict x a, Nerve.restrict_id, fun a b x => Nerve.restrict_comp x b a⟩

private def mixedMap {E H : SortCategory.{w,r}} (move : Functor E H) : Simplicial.Map (mixedNerve E) (mixedNerve H) :=
  ⟨Nerve.map move, fun a x => Nerve.map_restrict move x a⟩

private def mixedVertex {E : SortCategory.{w,r}} (center : E.Obj) : Simplicial.Map Simplicial.Point (mixedNerve E) :=
  ⟨fun _ => SignatureCocycleNerveInitiality.constant (Nerve.ordinal _) E center, fun _ _ => rfl⟩

private theorem realizedZigzag {E H : SortCategory.{w,r}} {T : SortCategory.{u,v}}
    (eval : Realization.{max w r,u,v} T) {f g : Functor E H} (motion : SimplicialZigzag f g) :
    eval.functor.map (mixedMap f) = eval.functor.map (mixedMap g) := by
  induction motion with
  | refl _ => rfl
  | step moved => exact eval.homotopy ⟨moved.value, moved.atZero, moved.atOne, fun a x t => moved.natural x t a⟩
  | reverse _ equal => exact equal.symm
  | trans _ _ first next => exact first.trans next

/-- A strict outgoing roof nerve with unequal object and morphism
universes becomes contractible under the actual realization. -/
def realizedPoint {E : SortCategory.{w,r}} {T : SortCategory.{u,v}}
    (eval : Realization.{max w r,u,v} T) (contract : Contraction E) :
    Inverse (eval.functor.map (Simplicial.point (mixedNerve E))) where
  inv := eval.functor.map (mixedVertex contract.center)
  forward_inv := (eval.functor.map_comp _ _).symm.trans
    ((realizedZigzag eval contract.homotopy).symm.trans (eval.functor.map_id _))
  inv_forward := (eval.functor.map_comp _ _).symm.trans (eval.functor.map_id _)

/-- The realized marked roof is contractible in the actual native Kan
realization, including its original simplices and all strict
refinements. -/
def installedNativeOutgoing (target :
    SignatureNativeOrdinalStageInitiality.Under
      (SignatureNativeRaisedStructuralRecursiveKan.firstStage
        (SignatureNativeRaisedGeneratedGuardedDensity.rules (checked constructors)) (seed X))) :=
  realizedPoint nativeRealization.{u+3} (installedOutgoing constructors target)

end Realize

end
end NatCubical.Glue.Sections.SignatureNativeRaisedWrittenRelativeOpening
