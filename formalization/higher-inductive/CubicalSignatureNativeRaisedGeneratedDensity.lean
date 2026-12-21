import CubicalSignatureNativeRaisedPresentedCompatibility
import CubicalSignatureNativeRaisedPresentedTable

namespace NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedDensity

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart fixed)
open SignatureNativeRaisedStructuralGuards (ParameterMatch)
open SignatureNativeRaisedGeneratedSupport (Promotion)
open SignatureNativeRaisedPresentedComparison (Presented promote promote_reads promote_unique)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (Comparison)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeWrittenBinderCharts (fixedOver readProfile)

universe u

noncomputable section

variable {A : Context.{u}} {F : Endofunctor A}

/-- Every arity interpretation here computes a promoted generated
functor with support, an exact natural chart, and an old presentation
for each upper cube. -/
structure Interpreted (original : Generated F) where
  lift : Promotion original
  presented : Presented lift.chart

namespace Interpreted

variable {old : Generated F} (source : Interpreted old)

/-- This is valid for any original semantic comparison whose source
has the demonstrated density, not only for a comparison selected
from a hand-written list of higher syntactic constructors. -/
def comparison {H : Endofunctor A} {next : Generated H} (target : Promotion next)
    (before : Comparison F H) : Comparison source.lift.upper target.upper :=
  promote source.lift.chart target.chart source.lift.generated.mono source.presented before

theorem comparison_reads {H : Endofunctor A} {next : Generated H} (target : Promotion next)
    (before : Comparison F H) :
    SignatureNativeRaisedStructuralGuards.ComparisonMatch source.lift.chart target.chart before (source.comparison target before) :=
  promote_reads source.lift.chart target.chart source.lift.generated.mono source.presented before

theorem comparison_unique {H : Endofunctor A} {next : Generated H} (target : Promotion next)
    (before : Comparison F H) (candidate : Comparison source.lift.upper target.upper)
    (reads : SignatureNativeRaisedStructuralGuards.ComparisonMatch source.lift.chart target.chart before candidate) :
    candidate = source.comparison target before :=
  promote_unique source.lift.chart target.chart source.lift.generated.mono source.presented before candidate reads

section Parameter

variable {K : Context.{u}} (oldParameter : Parameter F K)

private abbrev constantProfile := Promotion.fixed (fixedOver A K)
private abbrev observed := source.comparison (constantProfile (A := A) (K := K)) (readProfile oldParameter)

private abbrev readCoordinate : Map (raiseObject (fixedOver A K)).total (raised K) :=
  ⟨fun point => ⟨point.down.2⟩, fun _ _ => rfl⟩

/-- Promote the actual old external parameter by its old comparison
into the fixed result/profile pair. No higher parameter is supplied. -/
def parameter : Parameter source.lift.upper (raised K) where
  map X := ((observed source oldParameter).value X).val.thenMap readCoordinate
  natural move := congrArg (fun named => named.val.thenMap (readCoordinate (A := A) (K := K)))
    ((observed source oldParameter).natural move).symm

theorem parameter_reads : ParameterMatch source.lift.chart oldParameter (source.parameter oldParameter) := by
  intro X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun route => (readCoordinate (A := A) (K := K)).apply (route.val.apply point))
    (source.comparison_reads (constantProfile (A := A) (K := K)) (readProfile oldParameter) X)

end Parameter

section Nodes

def carrier (A : Context.{u}) : Interpreted (.carrier (A := A)) :=
  ⟨Promotion.carrier A, SignatureNativeRaisedPresentedStructural.carrier A⟩

def fixed (value : Object A) : Interpreted (.fixed value) :=
  ⟨Promotion.fixed value, SignatureNativeRaisedPresentedStructural.fixed value⟩

def path (A : Context.{u}) : Interpreted (.path (A := A)) :=
  ⟨Promotion.path A, SignatureNativeRaisedPresentedStructural.path A⟩

def substitute {H : Endofunctor A} {later : Generated H} (outer : Interpreted later) :
    Interpreted (.substitute old later) :=
  ⟨source.lift.substitute outer.lift,
    SignatureNativeRaisedPresentedFactor.compose source.lift.chart outer.lift.chart source.lift.generated.mono
      source.presented outer.presented⟩

def external (K : Context.{u}) : Interpreted (.parameter old K) :=
  ⟨source.lift.external K, SignatureNativeRaisedPresentedStructural.external source.lift.chart source.presented K⟩

def product {I : Type u} {parts : I → Endofunctor A} {arity : ∀ i, Generated (parts i)}
    (children : ∀ i, Interpreted (arity i)) : Interpreted (.product parts arity) :=
  ⟨Promotion.product (fun i => (children i).lift),
    SignatureNativeRaisedPresentedStructural.product (fun i => (children i).lift.chart) (fun i => (children i).presented)⟩

def restrict {K : Context.{u}} (before : Parameter F K) (face : CofibrantParameterFace Cofibrations.original K) :
    Interpreted (.restrict old before face) :=
  ⟨source.lift.restrict before (source.parameter before) (source.parameter_reads before) face,
    SignatureNativeRaisedPresentedStructural.guarded source.lift.chart source.presented
      before (source.parameter before) (source.parameter_reads before) face⟩

def compare {H I : Endofunctor A} {b : Generated H} {c : Generated I}
    (right : Interpreted b) (common : Interpreted c) (before : Comparison F I) (after : Comparison H I) :
    Interpreted (.compare before after old b c) :=
  ⟨source.lift.compare right.lift common.lift before after (source.comparison common.lift before)
      (right.comparison common.lift after) (source.comparison_reads common.lift before)
      (right.comparison_reads common.lift after),
    SignatureNativeRaisedPresentedCompatibility.compatible source.lift.chart right.lift.chart common.lift.chart
      (source.comparison_reads common.lift before) (right.comparison_reads common.lift after)
      common.lift.generated.mono source.presented right.presented⟩

def tabulate {K Q : Context.{u}} (q : Map Q K) (before : Parameter F Q) : Interpreted (.tabulate q before old) :=
  ⟨source.lift.tabulate q before (source.parameter before) (source.parameter_reads before),
    SignatureNativeRaisedPresentedTable.tabulate source.lift.chart q before (source.parameter before)
      (source.parameter_reads before) source.lift.generated.mono source.presented⟩

end Nodes
end Interpreted

/-- Interpret the entire original generated grammar one universe
higher. Compatibility and parameter nodes derive their higher
semantics by density, rather than requesting a higher witness. -/
def interpret : {F : Endofunctor A} → (recipe : Generated F) → Interpreted recipe
  | _, .carrier => .carrier A
  | _, .fixed value => .fixed value
  | _, .path => .path A
  | _, .substitute inside outside => (interpret inside).substitute (interpret outside)
  | _, .parameter body profile => (interpret body).external profile
  | _, .product _ children => .product (fun i => interpret (children i))
  | _, .compare left right before after common => (interpret before).compare (interpret after) (interpret common) left right
  | _, .tabulate q before body => (interpret body).tabulate q before
  | _, .restrict body before face => (interpret body).restrict before face

end
end NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedDensity
