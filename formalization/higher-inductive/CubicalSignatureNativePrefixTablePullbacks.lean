import CubicalSignatureNativePrefixTables
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixTablePullbacks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open DependentProduct (Section)

universe u x y

section Tables

variable {K Q A L R D : Presheaf.{u}} (q : Map Q K)
  {a : Map L D} {b : Map R D} {l : Map A L} {r : Map A R}
  {coord : Map A Q} {leftCoord : Map L Q} {rightCoord : Map R Q} {commonCoord : Map D Q}
  (aOver : a.thenMap commonCoord = leftCoord) (bOver : b.thenMap commonCoord = rightCoord)
  (lOver : l.thenMap leftCoord = coord) (rOver : r.thenMap rightCoord = coord)

private abbrev firstTableMap := mapTables q a aOver
private abbrev nextTableMap := mapTables q b bOver
private abbrev leftTableMap := mapTables q l lOver
private abbrev rightTableMap := mapTables q r rOver
private abbrev Matching := (nextTableMap q bOver).pullback (firstTableMap q aOver)

variable (pb : TotalPullback a b l r)

include pb in
private theorem table_square :
    (leftTableMap q lOver).thenMap (firstTableMap q aOver) =
      (rightTableMap q rOver).thenMap (nextTableMap q bOver) :=
  Map.equal_of_apply_eq fun t => Sigma.ext rfl (heq_of_eq (Section.ext fun probe slot named =>
    congrArg (fun map => map.apply (t.2.apply probe slot named)) pb.square))

private theorem right_parameter {d : Nat} (point : (Matching q aOver bOver).At d) :
    point.val.1.1 = point.val.2.1 :=
  congrArg Sigma.fst point.property.symm

private theorem right_named {d e : Nat} (point : (Matching q aOver bOver).At d) (probe : CubeSub d e)
    (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe) :
    q.apply slot = K.restrict point.val.2.1 probe :=
  named.trans (congrArg (fun value => K.restrict value probe) (right_parameter q aOver bOver point))

private theorem table_read_eq {d e : Nat} {first next : (Tables q commonCoord).At d} (same : first = next)
    (probe : CubeSub d e) (slot : Q.At e)
    (before : q.apply slot = K.restrict first.1 probe) (after : q.apply slot = K.restrict next.1 probe) :
    first.2.apply probe slot before = next.2.apply probe slot after := by
  subst next
  rfl

private def pairValues {d e : Nat} (point : (Matching q aOver bOver).At d)
    (probe : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe) :
    (b.pullback a).At e :=
  let rightAt := right_named q aOver bOver point probe slot named
  ⟨(point.val.1.2.apply probe slot named, point.val.2.2.apply probe slot rightAt),
    table_read_eq q point.property probe slot rightAt named⟩

private theorem pairValues_natural {d e f : Nat} (point : (Matching q aOver bOver).At d)
    (probe : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe) (next : CubeSub e f)
    (after : q.apply (Q.restrict slot next) = K.restrict point.val.1.1 (probe.thenDo next)) :
    (b.pullback a).restrict (pairValues q aOver bOver point probe slot named) next =
      pairValues q aOver bOver point (probe.thenDo next) (Q.restrict slot next) after :=
  Subtype.ext (Prod.ext (point.val.1.2.natural probe slot named next after)
    (point.val.2.2.natural probe slot (right_named q aOver bOver point probe slot named) next
      (right_named q aOver bOver point (probe.thenDo next) (Q.restrict slot next) after)))

private theorem pairValues_congruent {d e : Nat} (point : (Matching q aOver bOver).At d)
    {probe next : CubeSub d e} (same : CubeEquivalent probe next)
    (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe)
    (after : q.apply slot = K.restrict point.val.1.1 next) :
    pairValues q aOver bOver point probe slot named = pairValues q aOver bOver point next slot after :=
  Subtype.ext (Prod.ext (point.val.1.2.congruent same slot named after)
    (point.val.2.2.congruent same slot
      (right_named q aOver bOver point probe slot named) (right_named q aOver bOver point next slot after)))

private theorem unpack_value_left {d : Nat} (point : (b.pullback a).At d) :
    l.apply (pb.unpack.apply point) = point.val.1 :=
  congrArg (fun map => map.apply point) pb.unpack_left

private theorem unpack_value_right {d : Nat} (point : (b.pullback a).At d) :
    r.apply (pb.unpack.apply point) = point.val.2 :=
  congrArg (fun map => map.apply point) pb.unpack_right

private def merge {d : Nat} (point : (Matching q aOver bOver).At d) :
    Section q coord point.val.1.1 where
  apply probe slot named := pb.unpack.apply (pairValues q aOver bOver point probe slot named)
  atArgument probe slot named := by
    let pair := pairValues q aOver bOver point probe slot named
    exact (congrArg (fun map => map.apply (pb.unpack.apply pair)) lOver).symm.trans
      ((congrArg leftCoord.apply (unpack_value_left pb pair)).trans (point.val.1.2.atArgument probe slot named))
  natural probe slot named next after :=
    (pb.unpack.natural (pairValues q aOver bOver point probe slot named) next).trans
      (congrArg pb.unpack.apply (pairValues_natural q aOver bOver point probe slot named next after))
  congruent same slot named after :=
    congrArg pb.unpack.apply (pairValues_congruent q aOver bOver point same slot named after)

private def unpack : Map (Matching q aOver bOver) (Tables q coord) where
  apply point := ⟨point.val.1.1, merge q aOver bOver lOver pb point⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

/-- Fixed external dependent tabulation preserves the chosen actual
    pullback. Its inverse pairs the original two generalized operands
    using the chosen inverse of the carrier pairing. -/
def tablePullback : TotalPullback (firstTableMap q aOver) (nextTableMap q bOver)
    (leftTableMap q lOver) (rightTableMap q rOver) where
  square := table_square q aOver bOver lOver rOver pb
  unpack := unpack q aOver bOver lOver pb
  unpack_left := Map.equal_of_apply_eq fun point => Sigma.ext rfl
    (heq_of_eq (Section.ext fun probe slot named =>
      unpack_value_left pb (pairValues q aOver bOver point probe slot named)))
  unpack_right := Map.equal_of_apply_eq fun point =>
    Sigma.ext (right_parameter q aOver bOver point)
      (Section.dependent_ext (right_parameter q aOver bOver point) fun probe slot named _ =>
        unpack_value_right pb (pairValues q aOver bOver point probe slot named))
  unpack_pair point := Sigma.ext rfl (heq_of_eq (Section.ext fun probe slot named =>
    pb.unpack_pair (point.2.apply probe slot named)))

/-- The common table's generalized operand reads its original left operand
    under the specified left projection. -/
theorem tablePullback_left_operand {d e : Nat} (point : (Matching q aOver bOver).At d)
    (probe : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe) :
    l.apply (((tablePullback q aOver bOver lOver rOver pb).unpack.apply point).2.apply probe slot named) =
      point.val.1.2.apply probe slot named :=
  unpack_value_left pb (pairValues q aOver bOver point probe slot named)

theorem tablePullback_right_operand {d e : Nat} (point : (Matching q aOver bOver).At d)
    (probe : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict point.val.1.1 probe)
    (after : q.apply slot = K.restrict point.val.2.1 probe) :
    r.apply (((tablePullback q aOver bOver lOver rOver pb).unpack.apply point).2.apply probe slot named) =
      point.val.2.2.apply probe slot after :=
  unpack_value_right pb (pairValues q aOver bOver point probe slot named)

end Tables


section Prefix

open PrincipalMatching (SortCategory)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixTables (tabulate)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (q : Map Q K) {S : Shape P} (coordinate : Morphism S (external P Q))

private theorem over {X Y : C.Obj} (f : C.Hom X Y) :
    (S.change f).thenMap (coordinate.map Y) = coordinate.map X :=
  (coordinate.natural f).symm

/-- An actual pullback preserved by a shape is still preserved after
    dependent tabulation over the fixed external profile. -/
def tabulate_preserves {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (chosen : Pullback a b)
    (selected : TotalPullback (S.change a) (S.change b) (S.change chosen.left) (S.change chosen.right)) :
    TotalPullback ((tabulate q coordinate).change a) ((tabulate q coordinate).change b)
      ((tabulate q coordinate).change chosen.left) ((tabulate q coordinate).change chosen.right) :=
  tablePullback q (over coordinate a) (over coordinate b) (over coordinate chosen.left)
    (over coordinate chosen.right) selected

end Prefix

end NatCubical.Glue.Sections.SignatureNativePrefixTablePullbacks
