import CubicalSignatureNativePathInputExactness
import CubicalSignatureNativePrefixGuardUniformity
import CubicalSignatureNativePrefixLoopPairLifting
import CubicalSignatureNativePrefixTestArities

namespace NatCubical.Glue.Sections.SignatureNativeVerticalPathTests

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativePathInputRule (input rule Clock clockGuard)
open SignatureNativePathInputExactness
  (Vertical verticalIndex verticalEndpoint verticalEndpoint_over_at verticalConstant verticalConstant_endpoint
    verticalContraction verticalContraction_lower verticalContraction_upper verticalMap
    VerticalPaths readArity nameArity arityIso moveVertical readArity_move)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixGuardUniformity (pullback)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixTestArities (Tests)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Vertical

variable {E A E' A' : Context.{u}} {p : Map E A} {q : Map E' A'}
  (total : Map E E') (index : Map A A') (square : total.thenMap q = p.thenMap index)

theorem endpoint_natural (side : Bool) :
    (verticalMap p q total index square).thenMap (verticalEndpoint q side) =
      (verticalEndpoint p side).thenMap total :=
  Map.equal_of_apply_eq fun point => total.natural point.val.2 (CubeSub.close side)

/-- The entire path already determines its constant index. Thus a mono on
    totals induces a mono on vertical paths, with no injectivity test on indices. -/
theorem vertical_mono (mono : Mono total) : Mono (verticalMap p q total index square) := by
  intro d first next agrees
  have whole := mono (d+1) (congrArg (fun (point : (Vertical q).At d) => point.val.2) agrees)
  exact Subtype.ext (Prod.ext
    ((verticalEndpoint_over_at p first false).symm.trans
      ((congrArg (fun line => p.apply (E.restrict line (CubeSub.close false))) whole).trans
        (verticalEndpoint_over_at p next false))) whole)

/-- The connection deformation on the whole path commutes with the actual
    map on both varying index and total presheaves. -/
theorem contraction_natural {d : Nat} (point : (Vertical p).At d) :
    (verticalMap p q total index square).apply ((verticalContraction p).line point) =
      (verticalContraction q).line ((verticalMap p q total index square).apply point) :=
  Subtype.ext (Prod.ext (index.natural point.val.1 CubeSub.weaken).symm
    (total.natural point.val.2 (Connection.diagonal d)).symm)

end Vertical

/-- These ambient test rules concern only the usual deformation retract,
    two-out-of-three, fixed products and change of literal chart. -/
structure Laws (test : Tests.{u}) where
  deformation : ∀ {E A : Context.{u}} (projection : Map E A)
    (lower : Map (Vertical projection) E) (sectionMap : Map E (Vertical projection)),
    sectionMap.thenMap lower = Map.identityMap E →
    ∀ (hom : RelativeMapHomotopy (verticalIndex projection) (verticalIndex projection)),
      (hom.atEnd false).value = lower.thenMap sectionMap →
      (hom.atEnd true).value = Map.identityMap (Vertical projection) → test.weak lower
  comp : ∀ {A B C : Context.{u}} (first : Map A B) (next : Map B C),
    test.weak first → test.weak next → test.weak (first.thenMap next)
  cancelRight : ∀ {A B C : Context.{u}} (first : Map A B) (next : Map B C),
    test.weak next → test.weak (first.thenMap next) → test.weak first
  fixedProduct : ∀ {A B : Context.{u}} (change : Map A B) (K : Context.{u}),
    test.weak change → test.weak (tensor change (Map.identityMap K))
  charts : ∀ {A B A' B' : Context.{u}} (first : Map A B) (next : Map A' B') (source : Iso A A') (target : Iso B B'),
    first.thenMap target.forward = source.forward.thenMap next → test.weak next → test.weak first

section Weak

variable {test : Tests.{u}} (laws : Laws test)
  {E A E' A' : Context.{u}} {p : Map E A} {q : Map E' A'}
  (total : Map E E') (index : Map A A') (square : total.thenMap q = p.thenMap index)

include laws in
/-- Weak equivalence of the actual total map suffices, also on the raw
    vertical path functor before any test-fibrancy restrictions. -/
theorem vertical_weak (weak : test.weak total) : test.weak (verticalMap p q total index square) := by
  have retract := laws.deformation p _ _ (verticalConstant_endpoint p false) (verticalContraction p)
    (verticalContraction_lower p) (verticalContraction_upper p)
  have nextRetract := laws.deformation q _ _ (verticalConstant_endpoint q false) (verticalContraction q)
    (verticalContraction_lower q) (verticalContraction_upper q)
  exact laws.cancelRight _ _ nextRetract ((endpoint_natural total index square false).symm ▸ laws.comp _ _ retract weak)

end Weak

section Rule

variable {B : Context.{u}} (X : Model B)

abbrev Arity := (input B).space X
abbrev Guard := faceContext ((rule B).arity.face X)

/-- The clock is retained in its literal small external presheaf. -/
def arityChart : Iso (Arity X) (Product (VerticalPaths X) Clock) where
  forward := ⟨fun point => (((readArity X).apply point).1, point .clock),
    fun point sub => Prod.ext (congrArg (fun value : (SignatureAlgebraMapCubes.Parameters (VerticalPaths X) 1).At _ => value.1)
      ((readArity X).natural point sub)) rfl⟩
  backward := ⟨fun point => (nameArity X).apply (point.1, point.2.down),
    fun point sub => (nameArity X).natural (point.1, point.2.down) sub⟩
  backward_forward := (arityIso X).backward_forward
  forward_backward point := Prod.ext
    (congrArg (fun value : (SignatureAlgebraMapCubes.Parameters (VerticalPaths X) 1).At _ => value.1)
      ((arityIso X).forward_backward (point.1, point.2.down))) rfl

abbrev Signs : Context.{u} := faceContext clockGuard.{u}

/-- Restrict the clock chart to the actual declared face. Both signs stay
    in the original clock presheaf with their full substitution action. -/
def guardChart : Iso (Guard X) (Product (VerticalPaths X) Signs.{u}) where
  forward := ⟨fun point => (((arityChart X).forward.apply point.val).1, ⟨point.val .clock, point.property⟩),
    fun point sub => Prod.ext (congrArg (fun value : (Product (VerticalPaths X) Clock).At _ => value.1)
      ((arityChart X).forward.natural point.val sub)) (Subtype.ext rfl)⟩
  backward := ⟨fun point => ⟨(arityChart X).backward.apply (point.1, point.2.val), point.2.property⟩,
    fun point sub => Subtype.ext ((arityChart X).backward.natural (point.1, point.2.val) sub)⟩
  backward_forward point := Subtype.ext ((arityChart X).backward_forward point.val)
  forward_backward point := Prod.ext
    (congrArg (fun value : (Product (VerticalPaths X) Clock).At _ => value.1)
      ((arityChart X).forward_backward (point.1, point.2.val))) (Subtype.ext rfl)

theorem guard_mono : Mono (inclusion ((rule B).arity.face X)) := fun _ _ _ same => Subtype.ext same

variable {X} {Y : Model B} (f : Arrow X Y)

theorem arityChart_move : ((rule B).arity.change f).thenMap (arityChart Y).forward =
    (arityChart X).forward.thenMap (tensor (moveVertical f) (Map.identityMap Clock)) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => (map.apply point).1) (readArity_move f)) rfl

theorem guardChart_move : ((rule B).arity.guardMap f).thenMap (guardChart Y).forward =
    (guardChart X).forward.thenMap (tensor (moveVertical f) (Map.identityMap Signs)) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => (map.apply point.val).1) (arityChart_move f)) (Subtype.ext rfl)

/-- Restriction of the guard is Cartesian along every actual earlier map. -/
def guard_cartesian : TotalPullback (inclusion ((rule B).arity.face Y)) ((rule B).arity.change f)
    ((rule B).arity.guardMap f) (inclusion ((rule B).arity.face X)) := pullback (rule B).arity f

private theorem inputs_mono (mono : Mono f.total.value) : Mono (moveVertical f) :=
  vertical_mono f.total.value f.index.value _ mono

/-- A mono of actual totals stays monic after adjoining the original clock. -/
theorem arity_mono (mono : Mono f.total.value) : Mono ((rule B).arity.change f) := by
  intro d before after same
  have names := (congrArg (fun map => map.apply before) (arityChart_move f)).symm.trans
    ((congrArg (arityChart Y).forward.apply same).trans (congrArg (fun map => map.apply after) (arityChart_move f)))
  have clock : (before SignatureNativePathInputRule.ArgumentPart.clock) = after .clock := congrArg Prod.snd names
  exact ((arityChart X).backward_forward before).symm.trans
    ((congrArg (arityChart X).backward.apply
      (Prod.ext (inputs_mono f mono d (congrArg Prod.fst names)) clock)).trans
      ((arityChart X).backward_forward after))

theorem guard_change_mono (mono : Mono f.total.value) : Mono ((rule B).arity.guardMap f) :=
  fun d _ _ same => Subtype.ext (arity_mono f mono d (congrArg Subtype.val same))

variable {test : Tests.{u}} (laws : Laws test)

include laws in
private theorem paths_weak (weak : test.weak f.total.value) : test.weak (moveVertical f) :=
  vertical_weak laws f.total.value f.index.value _ weak

include laws in
theorem arity_weak (weak : test.weak f.total.value) : test.weak ((rule B).arity.change f) :=
  laws.charts _ _ (arityChart X) (arityChart Y) (arityChart_move f)
    (laws.fixedProduct _ Clock (paths_weak f laws weak))

include laws in
theorem guard_weak (weak : test.weak f.total.value) : test.weak ((rule B).arity.guardMap f) :=
  laws.charts _ _ (guardChart X) (guardChart Y) (guardChart_move f)
    (laws.fixedProduct _ Signs (paths_weak f laws weak))

include laws in
/-- In the test model with degreewise monos as cofibrations these are
    precisely the two trivial-cofibration tests used in recursive attachment. -/
theorem trivial_cof_preserved (mono : Mono f.total.value) (weak : test.weak f.total.value) :
    (Mono ((rule B).arity.change f) ∧ test.weak ((rule B).arity.change f)) ∧
      (Mono ((rule B).arity.guardMap f) ∧ test.weak ((rule B).arity.guardMap f)) :=
  ⟨⟨arity_mono f mono, arity_weak f laws weak⟩, ⟨guard_change_mono f mono, guard_weak f laws weak⟩⟩

end Rule
end
end NatCubical.Glue.Sections.SignatureNativeVerticalPathTests
