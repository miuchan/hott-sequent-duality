import CubicalSignatureNativePrefixTestEndpointCorner
import CubicalSignatureNativePrefixPathConnections
import CubicalSignatureNativeMixedRecipeTestArity

namespace NatCubical.Glue.Sections.SignatureNativePrefixStructuralTestRules

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixTestArities (Tests Rules Derived OldTests Homotopical DisplayFibration double)
open SignatureNativePrefixSliceTestHomotopies (Laws Inverse overMap inverse_weak shape_table_weak shape_guard_weak)
open SignatureNativePrefixCompatibleTestArity (RightProper shape_compatible_weak)
open SignatureNativePrefixTestEndpointCorner (TestLifting shape_pairProjection shape_endpointCorner)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection external)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism product)
open SignatureNativePrefixPathConnections (connection connection_false connection_true)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint constant constant_endpoint applyPaths)

universe u x y

noncomputable section

private def pointProjection (S : Context.{u}) : Map S onePoint.{u+1} :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- The two outer model properties used for products are honest weak
    product with a fixed object, and test fibrancy over the terminal. -/
structure ProductTests (test : Tests.{u}) where
  fixed : ∀ {A D : Context.{u}} (f : Map A D) (K : Context.{u}),
    test.weak f → test.weak (tensor f (Map.identityMap K))
  terminalFib : ∀ (S : Context.{u}), test.fibrant S → test.relative (pointProjection S)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {test : Tests.{u}} (homotopy : Laws test) (proper : RightProper test) (products : ProductTests test)

include homotopy in
private theorem isoWeak {A D : Context.{u}} (iso : Iso A D) : test.weak iso.forward := by
  have left : iso.forward.thenMap iso.backward = Map.identityMap A := Map.equal_of_apply_eq iso.backward_forward
  have right : iso.backward.thenMap iso.forward = Map.identityMap D := Map.equal_of_apply_eq iso.forward_backward
  exact homotopy.inverseWeak iso.forward iso.backward (left.symm ▸ homotopy.identity A) (right.symm ▸ homotopy.identity D)

include homotopy proper in
private theorem chartWeak {A D A' D' : Context.{u}} (first : Map A D) (next : Map A' D')
    (source : Iso A A') (target : Iso D D')
    (agrees : first.thenMap target.forward = source.forward.thenMap next)
    (weak : test.weak next) : test.weak first :=
  proper.cancelRight first target.forward (isoWeak homotopy target)
    (agrees.symm ▸ proper.compose source.forward next (isoWeak homotopy source) weak)

section Paths

variable (S : Shape P) (X : C.Obj)

private def contractPaths :
    RelativeMapHomotopy (pointProjection (paths (S.space X))) (pointProjection (paths (S.space X))) where
  line := ((connection S).map X).apply
  lineAt _ := rfl
  natural := ((connection S).map X).natural

include homotopy in
theorem lower_weak : test.weak (endpoint (S.space X) false) := by
  let lower := endpoint (S.space X) false
  let preserve := constant (S.space X)
  have atLower : ((contractPaths S X).atEnd false).value = lower.thenMap preserve :=
    congrArg (fun m => m.map X) (connection_false S)
  have atUpper : ((contractPaths S X).atEnd true).value = Map.identityMap (paths (S.space X)) :=
    congrArg (fun m => m.map X) (connection_true S)
  have collapse := (homotopy.sameCylinder (contractPaths S X)).mpr
    (atUpper.symm ▸ homotopy.identity (paths (S.space X)))
  exact homotopy.inverseWeak lower preserve (atLower ▸ collapse)
    ((constant_endpoint (S.space X) false).symm ▸ homotopy.identity (S.space X))

include homotopy proper in
/-- Weak equivalence of the original map implies weak equivalence of
    the whole path map, using the actual endpoint deformation. -/
theorem shape_paths {X Y : C.Obj} (f : C.Hom X Y) (weak : test.weak (S.change f)) :
    test.weak ((pathShape S).change f) :=
  proper.cancelRight _ (endpoint (S.space Y) false) (lower_weak homotopy S Y)
    (((endpointMorphism S false).natural f) ▸
      proper.compose _ (S.change f) (lower_weak homotopy S X) weak)

end Paths

section Pair

variable (S : Shape P) (X : C.Obj)

private def pairChart : Iso ((double S).space X) (Product (S.space X) (S.space X)) where
  forward := ⟨fun name => (name ⟨false⟩, name ⟨true⟩), fun _ _ => rfl⟩
  backward := ⟨fun pair name => if name.down then pair.2 else pair.1, fun point sub => funext fun slot => by
    rcases slot with ⟨side⟩
    cases side <;> rfl⟩
  backward_forward point := funext fun slot => by
    rcases slot with ⟨side⟩
    cases side <;> rfl
  forward_backward _ := rfl

private def swap (A D : Context.{u}) : Iso (Product A D) (Product D A) :=
  ⟨⟨fun point => (point.2, point.1), fun _ _ => rfl⟩,
   ⟨fun point => (point.2, point.1), fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

include homotopy proper products in
theorem pair_weak {X Y : C.Obj} (f : C.Hom X Y) (weak : test.weak (S.change f)) :
    test.weak ((double S).change f) := by
  let A := S.space X
  let D := S.space Y
  let move := S.change f
  have first := products.fixed move A weak
  have second : test.weak (tensor (Map.identityMap D) move) :=
    chartWeak homotopy proper _ _ (swap D A) (swap D D) (Map.equal_of_apply_eq fun _ => rfl)
      (products.fixed move D weak)
  have both : test.weak (tensor move move) :=
    (show (tensor move (Map.identityMap A)).thenMap (tensor (Map.identityMap D) move) = tensor move move by
      exact Map.equal_of_apply_eq fun _ => rfl) ▸ proper.compose _ _ first second
  exact chartWeak homotopy proper _ _ (pairChart S X) (pairChart S Y)
    (Map.equal_of_apply_eq fun _ => rfl) both

end Pair

section Family

variable {J : Type u} (part : J → Shape P) {X Y : C.Obj} (f : C.Hom X Y)

include homotopy products in
/-- Arbitrary products of weak equivalences between test-fibrant
    objects follow by constructing all inverse maps and homotopies at
    once. The actual product is the written tuple of its coordinates. -/
theorem product_weak (before : ∀ j, test.fibrant ((part j).space X))
    (after : ∀ j, test.fibrant ((part j).space Y))
    (weak : ∀ j, test.weak ((part j).change f)) :
    test.weak ((product part).change f) := by
  let pX := pointProjection ((product part).space X)
  let pY := pointProjection ((product part).space Y)
  let entry (j : J) : overMap (pointProjection ((part j).space X)) (pointProjection ((part j).space Y)) :=
    ⟨(part j).change f, rfl⟩
  let witness (j : J) :=
    Classical.choice (homotopy.sliceWhitehead _ _ (entry j)
      (products.terminalFib _ (before j)) (products.terminalFib _ (after j)) (weak j))
  let productEntry : overMap pX pY := ⟨(product part).change f, rfl⟩
  let back : overMap pY pX := ⟨
    ⟨fun value j => (witness j).back.val.apply (value j),
      fun value sub => funext fun j => (witness j).back.val.natural (value j) sub⟩, rfl⟩
  let source : RelativeMapHomotopy pX pX := {
    line := fun point j => (witness j).source.line (point j)
    lineAt _ := rfl
    natural point sub := funext fun j => (witness j).source.natural (point j) sub }
  let target : RelativeMapHomotopy pY pY := {
    line := fun point j => (witness j).target.line (point j)
    lineAt _ := rfl
    natural point sub := funext fun j => (witness j).target.natural (point j) sub }
  apply inverse_weak homotopy (move := productEntry)
  refine ⟨back, source, target, ?_, ?_, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point => funext fun j => congrArg (fun map => map.apply (point j)) (witness j).source_lower
  · exact Map.equal_of_apply_eq fun point => funext fun j => congrArg (fun map => map.apply (point j)) (witness j).source_upper
  · exact Map.equal_of_apply_eq fun point => funext fun j => congrArg (fun map => map.apply (point j)) (witness j).target_lower
  · exact Map.equal_of_apply_eq fun point => funext fun j => congrArg (fun map => map.apply (point j)) (witness j).target_upper

end Family

section Transport

variable {S T : Shape P} (a : Morphism S T) (b : Morphism T S)
  (undo : a.thenMap b = Morphism.id S) (redo : b.thenMap a = Morphism.id T)

include undo redo in
private def shapeChart (X : C.Obj) : Iso (S.space X) (T.space X) where
  forward := a.map X
  backward := b.map X
  backward_forward point := congrArg (fun (move : Morphism S S) => (move.map X).apply point) undo
  forward_backward point := congrArg (fun (move : Morphism T T) => (move.map X).apply point) redo

include homotopy proper undo redo in
private theorem transport_weak {X Y : C.Obj} (f : C.Hom X Y) (weak : test.weak (T.change f)) :
    test.weak (S.change f) :=
  chartWeak homotopy proper _ _ (shapeChart a b undo redo X) (shapeChart a b undo redo Y) (a.natural f).symm weak

end Transport

include homotopy proper products in
/-- Obtain the complete existing syntax recursion from independent
    ambient model laws and the already verified actual cubical maps. -/
theorem rules (lifting : TestLifting test) : Rules test P where
  fixed {_ _} _ K := homotopy.identity K
  paths {_ _} f S weak := shape_paths homotopy proper S f weak
  pair {_ _} f S weak := pair_weak homotopy proper products S f weak
  products {_ _} f {_} part before after weak := product_weak homotopy products part f before after weak
  compatible {_ _} f {_ _ _} left right leg weakL weakR weakD :=
    shape_compatible_weak homotopy proper f left right leg weakL weakR weakD
  table {_ _} f {_ _ _} q coordinate relative weak :=
    shape_table_weak homotopy f q coordinate relative weak
  guard {_ _} f {_ _} coordinate face relative weak :=
    shape_guard_weak homotopy f coordinate face relative weak
  transport {_ _} f {_ _} a b undo redo weak := transport_weak homotopy proper a b undo redo f weak
  pairProjection {_ _} over display := shape_pairProjection lifting over display
  endpointCorner {_ _} over display := shape_endpointCorner lifting over display

section Checked

open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Checked)
open SignatureNativeMixedRecipeTestArity (computed_arity)
open SignatureNativePrefixRuleCompilation (guardShape)

variable {old : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site old.paths scope}
  {weakOld : OldTests (C := old.models)} (lifting : TestLifting test)

include homotopy proper products lifting in
/-- The original compiler's reached input and its actual fixed guard
    are homotopical. Every relative fibration is at a reached, typed
    projection. Neither premise uses chosen original-face marks. -/
theorem checked_arity_guard {written : RawType} (compiled : Checked (host := host) site written)
    (index : Homotopical test weakOld (indices old.paths))
    (total : Homotopical test weakOld (totals old.paths))
    (display : DisplayFibration test (projection old.paths))
    (source : Derived test old.paths weakOld site.input)
    (external : SignatureNativeMixedRecipeTestArity.Opening.ExternalTests test compiled.result.opening)
    (face : CofibrantParameterFace Cofibrations.original compiled.result.lastScope.base)
    (faceDisplay : DisplayFibration test compiled.result.atLast.parameter) :
    Homotopical test weakOld compiled.result.atLast.input ∧
      Homotopical test weakOld (guardShape compiled.result.atLast.input compiled.result.atLast.parameter face) := by
  have native : Homotopical test weakOld compiled.result.atLast.input :=
    computed_arity (rules (P := old.paths) homotopy proper products lifting) display index total compiled source external
  refine ⟨native, ?_⟩
  intro X Y f weak
  exact shape_guard_weak homotopy f compiled.result.atLast.parameter face faceDisplay (@native X Y f weak)

end Checked

section Mixed

open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Positive Decoded Leaf Lowered Queries Checked Index compile lower compile_replays)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint sourceType binder_checks)
open SignatureNativePrefixRuleCompilation (guardShape)

variable {old : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site old.paths scope}

/-- One mixed original source head with an ordinary positive argument,
    a complete relative identity argument, an external argument and
    a decoded result. The data are the exact checks at those scopes. -/
structure Mixed (host : Host.{u}) (site : Site old.paths scope) where
  firstSource : RawTerm
  first : CodeRead host site firstSource
  identityType : RawTerm
  identityRead : CodeRead host (Positive.fibre first).opened identityType
  leftSource : RawTerm
  rightSource : RawTerm
  left : Endpoint identityRead leftSource
  right : Endpoint identityRead rightSource
  token : Nat
  domain : Fibrant.{u+1,u} (scope.decoded first.code |>.decoded (sourceType identityRead left right)).base
  lookup : host.external.type (scope.decoded first.code |>.decoded (sourceType identityRead left right)).base token = some domain
  lastSource : RawTerm
  last : CodeRead host (((Positive.relative identityRead left right).opened).externalBinder domain) lastSource
  guard : Decoded last

variable (mixed : Mixed host site)

private abbrev firstStop := Positive.fibre mixed.first
private abbrev relativeStop := Positive.relative mixed.identityRead mixed.left mixed.right

private abbrev checkedRelative := binder_checks mixed.identityRead mixed.left mixed.right

private abbrev terminalRecipe := Recipe.decoded mixed.last.checked
private abbrev externalRecipe := Recipe.external mixed.lookup (terminalRecipe mixed)
private abbrev relativeRecipe := Recipe.positive (checkedRelative mixed) (externalRecipe mixed)
private abbrev rootRecipe := Recipe.positive mixed.first.checked (relativeRecipe mixed)

private abbrev terminalLowered := Lowered.finish (Leaf.decoded mixed.last mixed.guard)
private abbrev externalLowered := Lowered.underExternal mixed.lookup (terminalRecipe mixed) (terminalLowered mixed)
private abbrev relativeLowered := Lowered.underPositive (checkedRelative mixed) (externalRecipe mixed) (relativeStop mixed) (externalLowered mixed)

abbrev Mixed.written : RawType :=
  .positiveProduct mixed.firstSource (.positiveProduct (.memberIdentity mixed.identityType mixed.leftSource mixed.rightSource)
    (.externalProduct mixed.token (.decode mixed.lastSource)))

/-- The exact expected output of the original mixed compiler, including
    the actual fully opened decoded boundary. -/
def Mixed.compiled : Checked (host := host) site mixed.written where
  formed := _
  recipe := rootRecipe mixed
  result := Lowered.underPositive mixed.first.checked (relativeRecipe mixed) (firstStop mixed) (relativeLowered mixed)

def Mixed.decodedIndex : Index ((relativeStop mixed).opened.externalBinder mixed.domain) mixed.last.code :=
  ⟨mixed.last.index, mixed.last.agrees⟩

variable (queries : Queries host old)
  (readFirst : queries.positive site mixed.first.checked = some (firstStop mixed))
  (readRelative : queries.positive (firstStop mixed).opened (checkedRelative mixed) = some (relativeStop mixed))
  (readTerminal : queries.decoded ((relativeStop mixed).opened.externalBinder mixed.domain) mixed.last.checked =
    some ⟨mixed.decodedIndex, mixed.guard⟩)

include readFirst readRelative readTerminal in
/-- Run the actual compiler with its three supplied reached query
    equations. There is no additional success assumption on an arity. -/
theorem Mixed.compile_replay : compile queries site mixed.written = some mixed.compiled := by
  apply compile_replays
  simp only [lower, readFirst, readRelative, readTerminal, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rfl

theorem Mixed.depth : mixed.compiled.result.opening.depth = 3 := rfl

variable {weakOld : OldTests (C := old.models)} (lifting : TestLifting test)

include homotopy proper products lifting in
/-- The literal fixed guard and arity of the positive/relative/external
    example satisfy the test weak conditions at their checked charts. -/
theorem Mixed.tests
    (index : Homotopical test weakOld (indices old.paths))
    (total : Homotopical test weakOld (totals old.paths))
    (carrierDisplay : DisplayFibration test (projection old.paths))
    (source : Derived test old.paths weakOld site.input)
    (externalDisplay : test.relative mixed.domain.family.projection)
    (faceDisplay : DisplayFibration test mixed.compiled.result.atLast.parameter) :
    Homotopical test weakOld mixed.compiled.result.atLast.input ∧
      Homotopical test weakOld
        (guardShape mixed.compiled.result.atLast.input mixed.compiled.result.atLast.parameter mixed.guard.face) :=
  checked_arity_guard homotopy proper products lifting mixed.compiled index total carrierDisplay source
    ⟨externalDisplay, trivial⟩ mixed.guard.face faceDisplay

end Mixed

end
end NatCubical.Glue.Sections.SignatureNativePrefixStructuralTestRules
