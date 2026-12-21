import CubicalSignatureNativeRaisedDependentTableCharts

namespace NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedSupport

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativeRaisedTableSupport (raiseObject Support probes_in_support relations_in_support)
open SignatureNativeRaisedStructuralCharts (Chart parameterChart composeChart productChart RaisedIndex)
open SignatureNativeRaisedStructuralGuards (ParameterMatch guardChart faceUp parameter_product_matches ComparisonMatch comparisonChart result_matches)
open SignatureNativeRaisedDependentTableCharts (tableChart)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (variableArity constantArity vertical compose parameterArity parameter productArity table compatible Comparison)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixGuardedRawTableRule (slots)
open SignatureNativeWrittenBinderCharts (resultComparison)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeIndexedSupportedCompletion (widen)

universe u

noncomputable section

variable {A : Context.{u}}

/-- A generated expression in the original universe has a concrete
interpretation one universe higher, exact readback on original
carriers, and a support containing all of its actual requests. -/
structure Promotion {F : Endofunctor A} (original : Generated F) where
  upper : Endofunctor (raised A)
  generated : Generated upper
  chart : Chart F upper
  support : Type (u+1)
  supported : Supported support generated

namespace Promotion

def carrier (A : Context.{u}) : Promotion (.carrier (A := A)) :=
  ⟨variableArity (raised A), .carrier, SignatureNativeRaisedStructuralCharts.carrier A, PUnit.{u+2}, True.intro⟩

def fixed (value : Object A) : Promotion (.fixed value) :=
  ⟨constantArity (raiseObject value), .fixed (raiseObject value), SignatureNativeRaisedStructuralCharts.fixed value,
    PUnit.{u+2}, True.intro⟩

def path (A : Context.{u}) : Promotion (.path (A := A)) :=
  ⟨vertical, .path, SignatureNativeRaisedStructuralCharts.path A, PUnit.{u+2}, True.intro⟩

def substitute {F H : Endofunctor A} {inside : Generated F} {outside : Generated H}
    (first : Promotion inside) (next : Promotion outside) : Promotion (.substitute inside outside) where
  upper := compose first.upper next.upper
  generated := .substitute first.generated next.generated
  chart := composeChart first.chart next.chart
  support := first.support ⊕ next.support
  supported := ⟨widen _ ⟨Sum.inl, fun _ _ same => Sum.inl.inj same⟩ first.supported,
    widen _ ⟨Sum.inr, fun _ _ same => Sum.inr.inj same⟩ next.supported⟩

def external {F : Endofunctor A} {original : Generated F} (body : Promotion original) (K : Context.{u}) :
    Promotion (.parameter original K) :=
  ⟨parameterArity body.upper (raised K), .parameter body.generated (raised K),
    parameterChart body.chart K, body.support, body.supported⟩

def product {I : Type u} {parts : I → Endofunctor A} {original : ∀ i, Generated (parts i)}
    (children : ∀ i, Promotion (original i)) : Promotion (.product parts original) where
  upper := productArity (fun i : RaisedIndex I => (children i.down).upper)
  generated := .product _ (fun i => (children i.down).generated)
  chart := productChart (fun i => (children i).chart)
  support := RaisedIndex I ⊕ (Σ i : RaisedIndex I, (children i.down).support)
  supported := ⟨⟨Sum.inl, fun _ _ same => Sum.inl.inj same⟩,
    fun i => widen _ ⟨fun part => .inr ⟨i, part⟩, fun _ _ same =>
      eq_of_heq (Sigma.mk.inj (Sum.inr.inj same)).2⟩ (children i.down).supported⟩

/-- A guard over an interpreted higher parameter uses the literal
pullback of the written face. No extra support belongs to that guard. -/
def restrict {F : Endofunctor A} {K : Context.{u}} {original : Generated F}
    (body : Promotion original) (old : Parameter F K) (upper : Parameter body.upper (raised K))
    (agreement : ParameterMatch body.chart old upper) (face : CofibrantParameterFace Cofibrations.original K) :
    Promotion (.restrict original old face) :=
  ⟨guard body.upper upper (faceUp face), .restrict body.generated upper (faceUp face),
    guardChart body.chart old upper agreement face, body.support, body.supported⟩

/-- No higher parameter interpretation must be supplied when the
written parameter is the projection of the original external slot. -/
def externalGuard {F : Endofunctor A} {original : Generated F} (body : Promotion original)
    {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K) :
    Promotion (.restrict (.parameter original K) (parameter F K) face) :=
  (body.external K).restrict (parameter F K) (parameter body.upper (raised K))
    (parameter_product_matches body.chart K) face

/-- Support for a genuine semantic compatibility node is the union
of actual supports of its two inputs and its comparison target. -/
def compare {F H I : Endofunctor A} {a : Generated F} {b : Generated H} {c : Generated I}
    (left : Promotion a) (right : Promotion b) (common : Promotion c)
    (before : Comparison F I) (after : Comparison H I)
    (beforeUp : Comparison left.upper common.upper) (afterUp : Comparison right.upper common.upper)
    (beforeMatch : ComparisonMatch left.chart common.chart before beforeUp)
    (afterMatch : ComparisonMatch right.chart common.chart after afterUp) :
    Promotion (.compare before after a b c) where
  upper := compatible beforeUp afterUp
  generated := .compare beforeUp afterUp left.generated right.generated common.generated
  chart := comparisonChart left.chart common.chart right.chart before after beforeUp afterUp beforeMatch afterMatch
  support := left.support ⊕ (right.support ⊕ common.support)
  supported := ⟨widen _ ⟨Sum.inl, fun _ _ same => Sum.inl.inj same⟩ left.supported,
    widen _ ⟨Sum.inr ∘ Sum.inl, fun _ _ same => Sum.inl.inj (Sum.inr.inj same)⟩ right.supported,
    widen _ ⟨Sum.inr ∘ Sum.inr, fun _ _ same => Sum.inr.inj (Sum.inr.inj same)⟩ common.supported⟩

/-- Compatibility over the actual result projections is interpreted
without any supplied semantic comparison at the upper universe. -/
def atResult {F H : Endofunctor A} {a : Generated F} {b : Generated H} (left : Promotion a) (right : Promotion b) :
    Promotion (.compare (resultComparison F) (resultComparison H) a b (.fixed ⟨A, Map.identityMap A⟩)) :=
  left.compare right (fixed ⟨A, Map.identityMap A⟩) (resultComparison F) (resultComparison H)
    (resultComparison left.upper) (resultComparison right.upper) (result_matches left.chart) (result_matches right.chart)

/-- A general table over an interpreted upper slot map computes its
actual carrier chart from the exact original slot equation. All
original probes and relations fit in the upper support. -/
def tabulate {F : Endofunctor A} {Q K : Context.{u}} {original : Generated F} (body : Promotion original)
    (q : Map Q K) (old : Parameter F Q) (upper : Parameter body.upper (raised Q))
    (agreement : ParameterMatch body.chart old upper) : Promotion (.tabulate q old original) where
  upper := table (raisedMap q) body.upper upper
  generated := .tabulate (raisedMap q) upper body.generated
  chart := tableChart body.chart q old upper agreement
  support := Support q ⊕ body.support
  supported := ⟨fun parameter => by
    obtain ⟨probe, probeInj⟩ := probes_in_support q parameter
    obtain ⟨relation, relationInj⟩ := relations_in_support q parameter
    exact ⟨⟨Sum.inl ∘ probe, fun _ _ same => probeInj (Sum.inl.inj same)⟩,
      ⟨Sum.inl ∘ relation, fun _ _ same => relationInj (Sum.inl.inj same)⟩⟩,
    widen _ ⟨Sum.inr, fun _ _ same => Sum.inr.inj same⟩ body.supported⟩

/-- Tables over the original external slot projection require no
supplied upper map, even when the body contains further nested tables. -/
def externalTable {F : Endofunctor A} {Q K : Context.{u}} {original : Generated F} (body : Promotion original)
    (q : Map Q K) : Promotion (.tabulate q (parameter F Q) (.parameter original Q)) :=
  (body.external Q).tabulate q (parameter F Q) (parameter body.upper (raised Q))
    (parameter_product_matches body.chart Q)

/-- An original recursive table of carrier elements admits the
previous promotion without any additional semantic table chart. -/
def memberTable {Q K : Context.{u}} (q : Map Q K) (A : Context.{u}) :
    Promotion (.tabulate q (slots (A := A)) (.parameter .carrier Q)) :=
  (carrier A).externalTable q

end Promotion

/-- A structural fragment of the original generated grammar.
Compatibility at the result, external guards and the recursive table
are actual original semantic nodes with canonical higher readings. -/
inductive Structural (A : Context.{u}) : {F : Endofunctor A} → Generated F → Type (u+2) where
  | carrier : Structural A .carrier
  | fixed (value : Object A) : Structural A (.fixed value)
  | path : Structural A .path
  | substitute {F H : Endofunctor A} {first : Generated F} {next : Generated H} :
      Structural A first → Structural A next → Structural A (.substitute first next)
  | parameter {F : Endofunctor A} {body : Generated F} (K : Context.{u}) :
      Structural A body → Structural A (.parameter body K)
  | product {I : Type u} {F : I → Endofunctor A} {parts : ∀ i, Generated (F i)} :
      (∀ i, Structural A (parts i)) → Structural A (.product F parts)
  | guarded {F : Endofunctor A} {body : Generated F} {K : Context.{u}}
      (face : CofibrantParameterFace Cofibrations.original K) :
      Structural A body → Structural A (.restrict (.parameter body K) (parameter F K) face)
  | atResult {F H : Endofunctor A} {first : Generated F} {next : Generated H} :
      Structural A first → Structural A next →
      Structural A (.compare (resultComparison F) (resultComparison H) first next (.fixed ⟨A, Map.identityMap A⟩))
  | tabulate {F : Endofunctor A} {body : Generated F} {Q K : Context.{u}} (q : Map Q K) :
      Structural A body → Structural A (.tabulate q (parameter F Q) (.parameter body Q))

/-- Compute the interpreted structural arity, its exact natural chart
and its support by recursion on the original generated derivation. -/
def Structural.promote : {F : Endofunctor A} → {original : Generated F} → Structural A original → Promotion original
  | _, _, .carrier => .carrier A
  | _, _, .fixed value => .fixed value
  | _, _, .path => .path A
  | _, _, .substitute first next => first.promote.substitute next.promote
  | _, _, .parameter K body => body.promote.external K
  | _, _, .product children => .product (fun i => (children i).promote)
  | _, _, .guarded face body => body.promote.externalGuard face
  | _, _, .atResult first next => first.promote.atResult next.promote
  | _, _, .tabulate q body => body.promote.externalTable q

end
end NatCubical.Glue.Sections.SignatureNativeRaisedGeneratedSupport
