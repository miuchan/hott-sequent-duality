import CubicalSignatureNativePrefixRuleCompilation

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardPullbacks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

universe u x y

section Guards

variable {K : Presheaf.{u}} (face : CofibrantParameterFace Cofibrations.original K)

private abbrev Guard {U : Presheaf.{u}} (parameter : Map U K) :=
  faceContext (pullFace face parameter)

variable {A L R D : Presheaf.{u}}
  {a : Map L D} {b : Map R D} {l : Map A L} {r : Map A R}
  {atApex : Map A K} {atLeft : Map L K} {atRight : Map R K} {atCommon : Map D K}

/-- Restrict a map over the unchanged external parameter to the actual original face. -/
def restrict {V W : Presheaf.{u}} {before : Map V K} {after : Map W K}
    (map : Map V W) (over : map.thenMap after = before) :
    Map (Guard face before) (Guard face after) where
  apply point := ⟨map.apply point.val, by
    change face.Holds (after.apply (map.apply point.val))
    have same : after.apply (map.apply point.val) = before.apply point.val :=
      congrArg (fun value => value.apply point.val) over
    exact (congrArg face.Holds same).mpr point.property⟩
  natural point sub := Subtype.ext (map.natural point.val sub)

theorem restrict_inclusion {V W : Presheaf.{u}} {before : Map V K} {after : Map W K}
    (map : Map V W) (over : map.thenMap after = before) :
    (restrict face map over).thenMap (inclusion (pullFace face after)) =
      (inclusion (pullFace face before)).thenMap map :=
  Map.equal_of_apply_eq fun _ => rfl

variable (aOver : a.thenMap atCommon = atLeft) (bOver : b.thenMap atCommon = atRight)
  (lOver : l.thenMap atLeft = atApex) (rOver : r.thenMap atRight = atApex)

private abbrev guardA := restrict face a aOver
private abbrev guardB := restrict face b bOver
private abbrev guardLeft := restrict face l lOver
private abbrev guardRight := restrict face r rOver
private abbrev GuardPair := (guardB face bOver).pullback (guardA face aOver)

private def forgetPair : Map (GuardPair face aOver bOver) (b.pullback a) where
  apply point := ⟨(point.val.1.val, point.val.2.val), congrArg Subtype.val point.property⟩
  natural _ _ := rfl

variable (pb : TotalPullback a b l r)

include pb in
private theorem guard_square :
    (guardLeft face lOver).thenMap (guardA face aOver) =
      (guardRight face rOver).thenMap (guardB face bOver) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) pb.square)

include lOver in
private theorem original_parameter_left {d : Nat} (point : (GuardPair face aOver bOver).At d) :
    atApex.apply (pb.unpack.apply ((forgetPair face aOver bOver).apply point)) =
      atLeft.apply point.val.1.val :=
  (congrArg (fun map => map.apply (pb.unpack.apply ((forgetPair face aOver bOver).apply point))) lOver).symm.trans
    (congrArg atLeft.apply (congrArg (fun map => map.apply ((forgetPair face aOver bOver).apply point)) pb.unpack_left))

private def unpack : Map (GuardPair face aOver bOver) (Guard face atApex) where
  apply point := ⟨pb.unpack.apply ((forgetPair face aOver bOver).apply point), by
    change face.Holds (atApex.apply (pb.unpack.apply ((forgetPair face aOver bOver).apply point)))
    exact (congrArg face.Holds (original_parameter_left face aOver bOver lOver pb point)).mpr point.val.1.property⟩
  natural point sub := Subtype.ext
    ((pb.unpack.natural ((forgetPair face aOver bOver).apply point) sub).trans
      (congrArg pb.unpack.apply ((forgetPair face aOver bOver).natural point sub)))

/-- Restrict the chosen actual pullback to one fixed external original
    face. The inverse uses the same underlying chosen pairing. -/
def guardPullback : TotalPullback (guardA face aOver) (guardB face bOver)
    (guardLeft face lOver) (guardRight face rOver) where
  square := guard_square face aOver bOver lOver rOver pb
  unpack := unpack face aOver bOver lOver pb
  unpack_left := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply ((forgetPair face aOver bOver).apply point)) pb.unpack_left)
  unpack_right := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply ((forgetPair face aOver bOver).apply point)) pb.unpack_right)
  unpack_pair point := Subtype.ext (pb.unpack_pair point.val)

/-- The restricted pairing has exactly the original external parameter
    of either of its supplied guarded cubes. -/
theorem unpack_parameter_left {d : Nat} (point : (GuardPair face aOver bOver).At d) :
    atApex.apply ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val =
      atLeft.apply point.val.1.val :=
  original_parameter_left face aOver bOver lOver pb point

theorem unpack_parameter_right {d : Nat} (point : (GuardPair face aOver bOver).At d) :
    atApex.apply ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val =
      atRight.apply point.val.2.val :=
  (congrArg (fun map => map.apply (pb.unpack.apply ((forgetPair face aOver bOver).apply point))) rOver).symm.trans
    (congrArg atRight.apply (congrArg (fun map => map.apply ((forgetPair face aOver bOver).apply point)) pb.unpack_right))

theorem unpack_extent_left {d : Nat} (point : (GuardPair face aOver bOver).At d) :
    (pullFace face atApex).extent ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val =
      (pullFace face atLeft).extent point.val.1.val :=
  congrArg face.extent (unpack_parameter_left face aOver bOver lOver rOver pb point)

theorem unpack_extent_right {d : Nat} (point : (GuardPair face aOver bOver).At d) :
    (pullFace face atApex).extent ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val =
      (pullFace face atRight).extent point.val.2.val :=
  congrArg face.extent (unpack_parameter_right face aOver bOver lOver rOver pb point)

/-- This compares the original guard after every mixed or signed substitution. -/
theorem unpack_holds_left {d e : Nat} (point : (GuardPair face aOver bOver).At d) (sub : CubeSub d e) :
    ((pullFace face atApex).extent ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val).holds sub ↔
      ((pullFace face atLeft).extent point.val.1.val).holds sub :=
  Iff.of_eq (congrArg (fun extent => extent.holds sub) (unpack_extent_left face aOver bOver lOver rOver pb point))

theorem unpack_holds_right {d e : Nat} (point : (GuardPair face aOver bOver).At d) (sub : CubeSub d e) :
    ((pullFace face atApex).extent ((guardPullback face aOver bOver lOver rOver pb).unpack.apply point).val).holds sub ↔
      ((pullFace face atRight).extent point.val.2.val).holds sub :=
  Iff.of_eq (congrArg (fun extent => extent.holds sub) (unpack_extent_right face aOver bOver lOver rOver pb point))

end Guards

section Prefix

open PrincipalMatching (SortCategory)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (input : Shape P) (parameter : Morphism input (external P K))
  (face : CofibrantParameterFace Cofibrations.original K)

private theorem parameter_over {X Y : C.Obj} (f : C.Hom X Y) :
    (input.change f).thenMap (parameter.map Y) = parameter.map X :=
  (parameter.natural f).symm

/-- The compiler's actual fixed external guard preserves every chosen
    pullback preserved by the input shape. -/
def guard_preserves {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (chosen : Pullback a b)
    (selected : TotalPullback (input.change a) (input.change b) (input.change chosen.left) (input.change chosen.right)) :
    TotalPullback ((guardShape input parameter face).change a) ((guardShape input parameter face).change b)
      ((guardShape input parameter face).change chosen.left) ((guardShape input parameter face).change chosen.right) :=
  guardPullback face (parameter_over input parameter a) (parameter_over input parameter b)
    (parameter_over input parameter chosen.left) (parameter_over input parameter chosen.right) selected

end Prefix

end NatCubical.Glue.Sections.SignatureNativePrefixGuardPullbacks
