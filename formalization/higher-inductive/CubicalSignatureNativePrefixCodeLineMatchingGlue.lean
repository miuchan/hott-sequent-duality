import CubicalSignatureNativePrefixCodeLinePairMarkedPullback
import CubicalSignatureNativeMixedCodeLineExtension

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineMatchingGlue

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone)
open SignatureNativePrefixCodeLinePairPullback (Operations pullback totalCone leftKan leftUniform)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeMixedCodeLineExtension (Incoming Marked Cones)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

universe u x y v

noncomputable section

section ChangeOfCone

variable {C : SortCategory.{x,y}} {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}
  {space : C.Obj → Presheaf.{v}} (change : ∀ {U V}, C.Hom U V → Map (space U) (space V))
  (changeId : ∀ U, change (C.id U) = Map.identityMap (space U))
  (changeComp : ∀ {U V W} (f : C.Hom U V) (g : C.Hom V W),
    change (C.thenDo f g) = (change f).thenMap (change g))
  (first next : Pullback a b)

private theorem coneInverse :
    C.thenDo (first.lift next.left next.right next.square) (next.lift first.left first.right first.square) =
      C.id next.apex := by
  let back := first.lift next.left next.right next.square
  let forth := next.lift first.left first.right first.square
  have left : C.thenDo (C.thenDo back forth) next.left = next.left :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo back) (next.lift_left _ _ _)).trans (first.lift_left _ _ _))
  have right : C.thenDo (C.thenDo back forth) next.right = next.right :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo back) (next.lift_right _ _ _)).trans (first.lift_right _ _ _))
  exact (next.unique next.left next.right next.square _ left right).trans
    (next.unique next.left next.right next.square (C.id next.apex) (C.id_then _) (C.id_then _)).symm

/-- A strict presheaf diagram that sends one pullback to a presheaf
    pullback sends every choice of cone for the same arrows to one. -/
def changeCone
    (preserved : TotalPullback (change a) (change b) (change first.left) (change first.right)) :
    TotalPullback (change a) (change b) (change next.left) (change next.right) := by
  let forth := next.lift first.left first.right first.square
  let back := first.lift next.left next.right next.square
  have square := (changeComp next.left a).symm.trans
    ((congrArg (fun move => change move) next.square).trans (changeComp next.right b))
  have readForthLeft := (changeComp forth next.left).symm.trans
    (congrArg (fun move => change move) (next.lift_left first.left first.right first.square))
  have readForthRight := (changeComp forth next.right).symm.trans
    (congrArg (fun move => change move) (next.lift_right first.left first.right first.square))
  have readBackLeft := (changeComp back first.left).symm.trans
    (congrArg (fun move => change move) (first.lift_left next.left next.right next.square))
  have readBackRight := (changeComp back first.right).symm.trans
    (congrArg (fun move => change move) (first.lift_right next.left next.right next.square))
  have inverse := (changeComp back forth).symm.trans
    ((congrArg (fun move => change move) (coneInverse first next)).trans (changeId next.apex))
  refine ⟨square, preserved.unpack.thenMap (change forth), ?_, ?_, ?_⟩
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.apply (preserved.unpack.apply point)) readForthLeft).trans
        (congrArg (fun map => map.apply point) preserved.unpack_left)
  · exact Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.apply (preserved.unpack.apply point)) readForthRight).trans
        (congrArg (fun map => map.apply point) preserved.unpack_right)
  · intro d point
    let original := (change back).apply point
    have left : (change next.left).apply point = (change first.left).apply original :=
      (congrArg (fun map => map.apply point) readBackLeft).symm
    have right : (change next.right).apply point = (change first.right).apply original :=
      (congrArg (fun map => map.apply point) readBackRight).symm
    exact (congrArg (fun pair => (change forth).apply (preserved.unpack.apply pair))
      (Subtype.ext (Prod.ext left right))).trans
      ((congrArg (change forth).apply (preserved.unpack_pair original)).trans
        (congrArg (fun map => map.apply point) inverse))

end ChangeOfCone

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths}

/-- A strict chosen endpoint diagram preserves the actual earlier regular
    pullbacks. The witness retains both original legs on all probes. -/
def EndpointSupport (entry : Endpoint S) :=
  ∀ {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (fib : old.Fibration b),
    TotalPullback (entry.change a).value (entry.change b).value
      (entry.change (old.pullback a b fib).1.cone.left).value
      (entry.change (old.pullback a b fib).1.cone.right).value

/-- The same endpoint witness applies to the actual marked pullback,
    whose chosen apex may differ from the regular one. -/
def EndpointSupport.marked {entry : Endpoint S} (support : EndpointSupport old entry)
    {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (mark : old.Marked b) :
    TotalPullback (entry.change a).value (entry.change b).value
      (entry.change (old.markedPullback a b mark).val.cone.left).value
      (entry.change (old.markedPullback a b mark).val.cone.right).value :=
  changeCone (fun f => (entry.change f).value) entry.map_id entry.map_comp _ _
    (support a b (old.markedFib mark))

variable (ends : Bool → Endpoint S) (supported : old.Supported S)
  (endpoints : ∀ side, EndpointSupport old (ends side))

variable {ends} in
abbrev matchingCone {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (fib : Incoming old ends b) :=
  (old.pullback a.native.old b.native.old fib.1).1.cone

variable {ends} in
abbrev markedCone {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (mark : Marked old ends b) :=
  (old.markedPullback a.native.old b.native.old mark.1).val.cone

variable {ends} in
def matchingEndpoints {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (fib : Incoming old ends b) :
    ∀ side, EndpointCone a b (matchingCone old a b fib) side :=
  fun side => endpoints side a.native.old b.native.old fib.1

variable {ends} in
def markedEndpoints {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (mark : Marked old ends b) :
    ∀ side, EndpointCone a b (markedCone old a b mark) side :=
  fun side => EndpointSupport.marked old (endpoints side) a.native.old b.native.old mark.1

/-- Only compatibility of the chosen Kan operations on the realigned
    family remains to be supplied. Both endpoint cones are constructed. -/
structure Repairs where
  matching : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (fib : Incoming old ends b),
    Operations a b (matchingCone old a b fib) fib.2 (supported a.native.old b.native.old fib.1)
      (matchingEndpoints old endpoints a b fib)
  marked : ∀ {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (mark : Marked old ends b),
    Operations a b (markedCone old a b mark) (Classical.choice mark.2).kan
      (markedSupport old S supported a.native.old b.native.old mark.1) (markedEndpoints old endpoints a b mark)

/-- Assemble ordinary and marked matching from the same two strict
    endpoint diagrams, preserving the actual earlier matching choices. -/
def cones (repairs : Repairs old ends supported endpoints) : Cones old ends where
  matching a b fib :=
    let prior := old.pullback a.native.old b.native.old fib.1
    let arity := supported a.native.old b.native.old fib.1
    let signed := matchingEndpoints old endpoints a b fib
    let ops := repairs.matching a b fib
    let result := pullback a b prior.1.cone fib.2 arity signed ops
    ⟨⟨result, prior.1.atIndex, prior.1.atTotal⟩,
      ⟨⟨prior.2, leftKan a b prior.1.cone fib.2 arity signed ops⟩,
        totalCone a b prior.1.cone fib.2 arity signed ops⟩⟩
  uniform a b mark :=
    let prior := old.markedPullback a.native.old b.native.old mark.1
    let arity := markedSupport old S supported a.native.old b.native.old mark.1
    let signed := markedEndpoints old endpoints a b mark
    let uniform := Classical.choice mark.2
    let ops := repairs.marked a b mark
    let result := pullback a b prior.val.cone uniform.kan arity signed ops
    ⟨⟨result, prior.val.atIndex, prior.val.atTotal⟩,
      ⟨prior.property, ⟨leftUniform a b prior.val.cone uniform.kan arity signed ops uniform⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineMatchingGlue
