import CubicalSignatureNativeRecursiveAlgebraMapSpaces
import CubicalSignatureNativePrefixRawTableHomotopies
import CubicalSignatureNativeRawCubicalBoundaryActions

namespace NatCubical.Glue.Sections.SignatureNativeRawCubicalProductTableActions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (productArity table tableParameter)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction constantCube composeCube)
open SignatureNativeArityMotionTables (Tables mapTables)
open DependentProduct (Section)

universe u

noncomputable section

section Products

variable {A : Context.{u}} {J : Type u} (part : J → Endofunctor A) (actions : ∀ j, ArityAction (part j))
  {X Y : Object A}

private abbrev productObject (X : Object A) := (productArity part).obj X

/-- Evaluate the original whole exterior cube on every generalized
    product coordinate, keeping its independent declared result. -/
def productCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (productObject part X).project (productObject part Y).project).At d where
  val := {
    apply point :=
      ⟨(point.1.val.1, fun j => ((actions j).apply.apply cube).val.apply (point.1.val.2 j, point.2)),
        fun j => (congrArg (fun map => map.apply (point.1.val.2 j, point.2))
          ((actions j).apply.apply cube).property).trans (point.1.property j)⟩
    natural point sub := Subtype.ext (Prod.ext rfl (funext fun j =>
      ((actions j).apply.apply cube).val.natural (point.1.val.2 j, point.2) sub)) }
  property := rfl

theorem productCube_coordinate {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (productObject part X).total d).At e) (j : J) :
    ((productCube part actions cube).val.apply point).val.2 j =
      ((actions j).apply.apply cube).val.apply (point.1.val.2 j, point.2) := rfl

/-- Products of any small family of raw arity actions act at all
    exterior ranks. Continuity bounds play no role in this action. -/
def productAction : ArityAction (productArity part) where
  apply := ⟨productCube part actions, fun cube sub => by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro d point
    exact Subtype.ext (Prod.ext rfl (funext fun j =>
      congrArg (fun moved => moved.val.apply (point.1.val.2 j, point.2)) ((actions j).apply.natural cube sub)))⟩
  constant d move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact Subtype.ext (Prod.ext rfl (funext fun j =>
      congrArg (fun moved => moved.val.apply (point.1.val.2 j, point.2)) ((actions j).constant d move)))
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact Subtype.ext (Prod.ext rfl (funext fun j =>
      congrArg (fun moved => moved.val.apply (point.1.val.2 j, point.2)) ((actions j).compose first next)))


theorem productCoordinate_respects (j : J) :
    SignatureNativeRawCubicalBoundaryActions.Respects (SignatureNativeRawBoundaryExpressions.coordinate part j)
      (productAction part actions) (actions j) := by
  intro X Y d cube e point clock
  rfl

end Products

section Sections

variable {K Q S T V : Context.{u}} (q : Map Q K) {a : Map S Q} {b : Map T Q} {c : Map V Q}

private def mapSectionAt {d rank : Nat} (cube : (Space a b).At rank)
    (clock : (representable rank).At d) {name : K.At d} (table : Section q a name) : Section q b name where
  apply probe slot named :=
    cube.val.apply (table.apply probe slot named, (representable rank).restrict clock probe)
  atArgument probe slot named :=
    (congrArg (fun map => map.apply (table.apply probe slot named, (representable rank).restrict clock probe)) cube.property).trans
      (table.atArgument probe slot named)
  natural probe slot named next after :=
    (cube.val.natural (table.apply probe slot named, (representable rank).restrict clock probe) next).trans
      (congrArg cube.val.apply (Prod.ext (table.natural probe slot named next after)
        ((representable rank).compose clock probe next)))
  congruent same slot named after :=
    congrArg cube.val.apply (Prod.ext (table.congruent same slot named after)
      ((representable rank).congruent clock same))

/-- Tabulate an entire slot-preserving cube. A generalized slot sees
    the original exterior parameter restricted along that slot's
    actual probe. The dependent product retains its original parameter. -/
def liftTableCube {rank : Nat} (cube : (Space a b).At rank) :
    (Space (SignatureNativeArityMotionTables.parameter (a := a) q)
      (SignatureNativeArityMotionTables.parameter (a := b) q)).At rank where
  val := {
    apply point := ⟨point.1.1, mapSectionAt q cube point.2 point.1.2⟩
    natural point sub := by
      refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
      intro e probe slot named
      exact congrArg cube.val.apply (Prod.ext rfl ((representable rank).compose point.2 sub probe).symm) }
  property := rfl

theorem liftTableCube_at {rank d e : Nat} (cube : (Space a b).At rank)
    (point : (Parameters (Tables q a) rank).At d) (probe : CubeSub d e)
    (slot : Q.At e) (named : q.apply slot = K.restrict point.1.1 probe) :
    ((liftTableCube q cube).val.apply point).2.apply probe slot named =
      cube.val.apply (point.1.2.apply probe slot named, (representable rank).restrict point.2 probe) :=
  rfl

/-- The dependent table operator respects exterior substitution on
    entire cubes, including the actual substitution at every slot. -/
theorem liftTableCube_restrict {rank degree : Nat} (cube : (Space a b).At rank) (sub : CubeSub rank degree) :
    (Space (SignatureNativeArityMotionTables.parameter (a := a) q)
      (SignatureNativeArityMotionTables.parameter (a := b) q)).restrict (liftTableCube q cube) sub =
      liftTableCube q ((Space a b).restrict cube sub) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e probe slot named
  exact congrArg cube.val.apply (Prod.ext rfl ((cubeMap sub).natural point.2 probe))

theorem liftTableCube_constant (rank : Nat) (map : Map S T) (over : map.thenMap b = a) :
    (liftTableCube q (⟨(forget S rank).thenMap map, congrArg (forget S rank).thenMap over⟩ :
      (Space a b).At rank)).val = (forget (Tables q a) rank).thenMap (mapTables q map over) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

theorem liftTableCube_compose {rank : Nat} (first : (Space a b).At rank) (next : (Space b c).At rank) :
    liftTableCube q (composeCube (X := ⟨S, a⟩) (Y := ⟨T, b⟩) (Z := ⟨V, c⟩) first next) =
      composeCube (X := ⟨Tables q a, SignatureNativeArityMotionTables.parameter q⟩)
        (Y := ⟨Tables q b, SignatureNativeArityMotionTables.parameter q⟩)
        (Z := ⟨Tables q c, SignatureNativeArityMotionTables.parameter q⟩)
        (liftTableCube q first) (liftTableCube q next) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

end Sections

section RawTables

open SignatureNativePrefixRawTableHomotopies (coordinate bodyMove along along_raw)
open SignatureNativeRawCubicalBoundaryActions (Stable)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativePrefixRawArityMonos (parameter parameterArity)

variable {A K Q : Context.{u}} (q : Map Q K) (F : Endofunctor A) (slots : Parameter F Q)
  {X Y Z : Object A}

private abbrev profileObject (X : Object A) : Object (Product A Q) :=
  ⟨(F.obj X).total, coordinate F slots X⟩

private abbrev tableObject (X : Object A) := (table q F slots).obj X

private def slotsCube {d : Nat}
    (cube : (Space (profileObject F slots X).project (profileObject F slots Y).project).At d) :
    (Space (slots.map X) (slots.map Y)).At d :=
  ⟨cube.val, congrArg (fun map => map.thenMap (snd A Q)) cube.property⟩

private abbrev observed (X : Object A) :
    Map (Tables q (slots.map X)) (Tables q (snd A Q)) :=
  mapTables q (coordinate F slots X) rfl

private theorem observes_lifted {rank d : Nat}
    (cube : (Space (profileObject F slots X).project (profileObject F slots Y).project).At rank)
    (point : (Parameters (Tables q (slots.map X)) rank).At d) :
    (observed q F slots Y).apply ((liftTableCube q (slotsCube F slots cube)).val.apply point) =
      (observed q F slots X).apply point.1 := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e probe slot named
  exact congrArg (fun map => map.apply (point.1.2.apply probe slot named, (representable rank).restrict point.2 probe))
    cube.property

/-- Read a cube on the actual prescribed-profile pullback, retaining
    the common result and external parameter literally. -/
def rawTableCube {rank : Nat}
    (cube : (Space (profileObject F slots X).project (profileObject F slots Y).project).At rank) :
    (Space (tableObject q F slots X).project (tableObject q F slots Y).project).At rank where
  val := {
    apply point :=
      ⟨(point.1.val.1, (liftTableCube q (slotsCube F slots cube)).val.apply (point.1.val.2, point.2)),
        (observes_lifted q F slots cube (point.1.val.2, point.2)).trans point.1.property⟩
    natural point sub := Subtype.ext (Prod.ext rfl
      ((liftTableCube q (slotsCube F slots cube)).val.natural (point.1.val.2, point.2) sub)) }
  property := rfl

theorem rawTableCube_restrict {rank degree : Nat}
    (cube : (Space (profileObject F slots X).project (profileObject F slots Y).project).At rank)
    (sub : CubeSub rank degree) :
    (Space (tableObject q F slots X).project (tableObject q F slots Y).project).restrict
        (rawTableCube q F slots cube) sub =
      rawTableCube q F slots ((Space (profileObject F slots X).project (profileObject F slots Y).project).restrict cube sub) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e point
  have reads := liftTableCube_restrict q (slotsCube F slots cube) sub
  exact Subtype.ext (Prod.ext rfl (congrArg (fun cube => cube.val.apply (point.1.val.2, point.2)) reads))

theorem rawTableCube_constant (rank : Nat) (move : Move (profileObject F slots X) (profileObject F slots Y)) :
    (rawTableCube q F slots (constantCube rank move)).val =
      (forget (tableObject q F slots X).total rank).thenMap (along q F slots move).val := by
  apply Map.equal_of_apply_eq
  intro d point
  have slotMap : move.val.thenMap (slots.map Y) = slots.map X :=
    congrArg (fun map => map.thenMap (snd A Q)) move.property
  have reads := liftTableCube_constant q rank move.val slotMap
  exact Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply (point.1.val.2, point.2)) reads))

theorem rawTableCube_compose {rank : Nat}
    (first : (Space (profileObject F slots X).project (profileObject F slots Y).project).At rank)
    (next : (Space (profileObject F slots Y).project (profileObject F slots Z).project).At rank) :
    rawTableCube q F slots (composeCube (X := profileObject F slots X) (Y := profileObject F slots Y)
      (Z := profileObject F slots Z) first next) =
      composeCube (X := tableObject q F slots X) (Y := tableObject q F slots Y) (Z := tableObject q F slots Z)
        (rawTableCube q F slots first) (rawTableCube q F slots next) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have reads := liftTableCube_compose q (slotsCube F slots first) (slotsCube F slots next)
  exact Subtype.ext (Prod.ext rfl (congrArg (fun cube => cube.val.apply (point.1.val.2, point.2)) reads))

variable (action : ArityAction F) (stable : Stable slots action)

/-- A fixed-slot action on the body preserves both result and slot in
    their single actual observation map. -/
def bodyCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (profileObject F slots X).project (profileObject F slots Y).project).At d :=
  ⟨(action.apply.apply cube).val, Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) (action.apply.apply cube).property)
    (stable cube point.1 point.2)⟩

private theorem bodyCube_restrict {rank degree : Nat} (cube : (Space X.project Y.project).At rank) (sub : CubeSub rank degree) :
    (Space (profileObject F slots X).project (profileObject F slots Y).project).restrict (bodyCube F slots action stable cube) sub =
      bodyCube F slots action stable ((Space X.project Y.project).restrict cube sub) := by
  have exactVal := congrArg Subtype.val (action.apply.natural cube sub)
  exact Subtype.ext exactVal

private theorem bodyCube_constant (rank : Nat) (move : Move X Y) :
    bodyCube F slots action stable (constantCube rank move) = constantCube rank (bodyMove F slots move) := by
  have exactVal := congrArg Subtype.val (action.constant rank move)
  exact Subtype.ext exactVal

private theorem bodyCube_compose {rank : Nat} (first : (Space X.project Y.project).At rank) {Z : Object A}
    (next : (Space Y.project Z.project).At rank) :
    bodyCube F slots action stable (composeCube first next) =
      composeCube (X := profileObject F slots X) (Y := profileObject F slots Y) (Z := profileObject F slots Z)
        (bodyCube F slots action stable first) (bodyCube F slots action stable next) := by
  have exactVal := congrArg Subtype.val (action.compose first next)
  exact Subtype.ext exactVal

/-- The raw dependent table inherits its cubical action from the
    slot-preserving body action. Its only clock transformation is the
    actual probe restriction used by `liftTableCube`. -/
def tableAction : ArityAction (table q F slots) where
  apply := ⟨fun cube => rawTableCube q F slots (bodyCube F slots action stable cube), fun cube sub =>
    (rawTableCube_restrict q F slots (bodyCube F slots action stable cube) sub).trans
      (congrArg (rawTableCube q F slots) (bodyCube_restrict F slots action stable cube sub))⟩
  constant rank move :=
    (congrArg (rawTableCube q F slots) (bodyCube_constant F slots action stable rank move)).trans
      (Subtype.ext ((rawTableCube_constant q F slots rank (bodyMove F slots move)).trans
        (congrArg (forget (tableObject q F slots _).total rank).thenMap (along_raw q F slots move))))
  compose first next :=
    (congrArg (rawTableCube q F slots) (bodyCube_compose F slots action stable first next)).trans
      (rawTableCube_compose q F slots (bodyCube F slots action stable first) (bodyCube F slots action stable next))

theorem tableParameter_stable : Stable (tableParameter q F slots) (tableAction q F slots action stable) :=
  by intro X Y d cube e point clock; rfl

/-- An independent external parameter remains literally fixed under
    the ordinary parameter action. -/
theorem parameter_stable (Q : Context.{u}) :
    Stable (parameter F Q) (SignatureNativeRecursiveAlgebraMapSpaces.parameterAction action Q) :=
  by intro X Y d cube e point clock; rfl


theorem withoutParameter_respects (Q : Context.{u}) :
    SignatureNativeRawCubicalBoundaryActions.Respects (SignatureNativeRawBoundaryExpressions.withoutParameter F Q)
      (SignatureNativeRecursiveAlgebraMapSpaces.parameterAction action Q) action := by
  intro X Y d cube e point clock
  rfl

open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeRawCubicalBoundaryActions (Respects guardAction)
open SignatureNativeRawBoundaryExpressions (readSlot)

/-- The original guarded slot read commutes with the whole table
    action. Evaluating the chosen slot uses the identity probe and
    consequently retains the very same exterior clock. -/
theorem readSlot_respects
    (face : CofibrantParameterFace Cofibrations.original K)
    (select : Map (faceContext face) Q) (selected : select.thenMap q = inclusion face) :
    Respects (readSlot q F slots face select selected)
      (guardAction (tableAction q F slots action stable) (tableParameter q F slots)
        (tableParameter_stable q F slots action stable) face) action := by
  intro X Y d cube e point time
  let namedSlot := select.apply ⟨point.val.val.1.2, point.property⟩
  have atTable : q.apply namedSlot = point.val.val.2.1 :=
    (congrArg (fun map => map.apply ⟨point.val.val.1.2, point.property⟩) selected).trans
      (congrArg Sigma.fst point.val.property).symm
  let original := DependentProduct.evaluate point.val.val.2 namedSlot atTable
  change (action.apply.apply cube).val.apply (original, (representable d).restrict time CubeSub.identity) =
    (action.apply.apply cube).val.apply (original, time)
  exact congrArg (action.apply.apply cube).val.apply (Prod.ext rfl ((representable d).identity time))

end RawTables

section SelectedTable

open SignatureNativeRawCubicalBoundaryActions (Stable guardAction respects_composite)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeRawBoundaryExpressions (carrierSlot_replays)
open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativePrefixRawArityMonos (variableArity parameter parameterArity)
open SignatureNativeRecursiveAlgebraMapSpaces (variableAction parameterAction)

variable {A Q K : Context.{u}} (q : Map Q K) (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selected : select.thenMap q = inclusion face)

private abbrev carrierBody := parameterArity (variableArity A) Q
private abbrev carrierSlots := parameter (variableArity A) Q
private abbrev carrierAction := parameterAction (variableAction (A := A)) Q
private theorem carrierStable : Stable (carrierSlots (A := A) (Q := Q)) carrierAction :=
  parameter_stable (variableArity A) variableAction Q
private abbrev actualAction := tableAction q (carrierBody (A := A) (Q := Q)) carrierSlots carrierAction carrierStable
private theorem actualStable : Stable (tableParameter q (carrierBody (A := A) (Q := Q)) carrierSlots) (actualAction q) :=
  tableParameter_stable q carrierBody carrierSlots carrierAction carrierStable

/-- The original guarded raw table chooses a written slot. Its actual
    arity and guard carry their canonical action in every cubical rank,
    for any external map and its original checked guard section. -/
def carrierTableGuardedAction : SignatureNativeGuardRelativeAlgebraMaps.GuardedAction (rawSignature (A := A) q face select selected) where
  input := actualAction q
  guard := guardAction (actualAction q) (tableParameter q carrierBody carrierSlots) (actualStable q) face
  include_natural _ := rfl
  boundary_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have read := respects_composite (readSlot_respects q carrierBody carrierSlots carrierAction carrierStable face select selected)
      (withoutParameter_respects (variableArity A) variableAction Q) cube point.1 point.2
    rw [carrierSlot_replays q face select selected Y, carrierSlot_replays q face select selected X] at read
    exact read

end SelectedTable

end
end NatCubical.Glue.Sections.SignatureNativeRawCubicalProductTableActions
