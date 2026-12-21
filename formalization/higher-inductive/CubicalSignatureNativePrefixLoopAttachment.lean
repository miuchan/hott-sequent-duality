import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureNativeClockEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachment

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine readLine nameLine_endpoint name_readLine)
open SignatureNativeClockEndpoints (endPosition_restrict)
open RelativeMapHomotopy (endPosition)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

/-- The quotient imposes exactly the identification of the two endpoints
    of the original cubical clock. -/
inductive Identify {d : Nat} : (representable 1).At d → (representable 1).At d → Prop where
  | endpoints (first next : Bool) : Identify (endPosition first) (endPosition next)

private def Identified {d e : Nat} (clock : Quot (@Identify d)) (sub : CubeSub d e) : Quot (@Identify e) :=
  Quot.lift (fun tick => Quot.mk _ ((representable 1).restrict tick sub)) (fun _ _ same => by
    cases same with
    | endpoints first next =>
      rw [endPosition_restrict, endPosition_restrict]
      exact Quot.sound (Identify.endpoints first next)) clock

/-- Attach a loop at every original parameter by identifying its two
    signed endpoints. This construction is in presheaves. -/
def attachment (A : Context.{u}) : Context.{u} where
  At d := A.At d × Quot (@Identify d)
  restrict point sub := (A.restrict point.1 sub, Identified point.2 sub)
  identity point := Prod.ext (A.identity point.1) (by
    rcases point with ⟨parameter, clock⟩
    induction clock using Quot.ind with
    | mk tick => exact congrArg (Quot.mk _) ((representable 1).identity tick))
  compose point first next := Prod.ext (A.compose point.1 first next) (by
    rcases point with ⟨parameter, clock⟩
    induction clock using Quot.ind with
    | mk tick => exact congrArg (Quot.mk _) ((representable 1).compose tick first next))
  congruent := fun {_ _} point {_ _} same => Prod.ext (A.congruent point.1 same) (by
    rcases point with ⟨parameter, clock⟩
    induction clock using Quot.ind with
    | mk tick => exact congrArg (Quot.mk _) ((representable 1).congruent tick same))

def projection (A : Context.{u}) : Map (attachment A) A := ⟨Prod.fst, fun _ _ => rfl⟩

def names (A : Context.{u}) : Map (Cylinder A) (attachment A) :=
  ⟨fun point => (point.1, Quot.mk _ point.2), fun _ _ => rfl⟩

def vertex (A : Context.{u}) : Map A (attachment A) := (endpointMap A false).thenMap (names A)

theorem signed (A : Context.{u}) (side : Bool) : (endpointMap A side).thenMap (names A) = vertex A :=
  Map.equal_of_apply_eq fun _ => Prod.ext rfl (Quot.sound (Identify.endpoints side false))

section Substitution

variable {A D : Context.{u}} (change : Map A D)

/-- Reindex original parameters while keeping the same attached clock. -/
def mapAlong : FamilyMap (projection A) (projection D) change where
  value := ⟨fun point => (change.apply point.1, point.2),
    fun point sub => Prod.ext (change.natural point.1 sub) rfl⟩
  over _ := rfl

def mapAlongLift : (mapAlong change).Lift where
  lift parameter value _ := (parameter, value.2)
  lift_parameter _ _ _ := rfl
  lift_value _ _ over := Prod.ext over.symm rfl
  ext {d} {_ _} parameters values := Prod.ext parameters
    (congrArg (fun point : (attachment D).At d => point.2) values)

theorem mapAlong_point : (vertex A).thenMap (mapAlong change).value = change.thenMap (vertex D) := rfl

theorem mapAlong_line : (names A).thenMap (mapAlong change).value =
    (SignatureNativeCodeLineGeometry.cylinderMap change).thenMap (names D) := rfl

end Substitution

/-- Both signed endpoints are exactly the original section, and the
    complete loop lies over the same original parameter. -/
structure Loop {A E : Context.{u}} (over : Map E A) where
  point : Map A E
  pointOver : point.thenMap over = Map.identityMap A
  line : Map (Cylinder A) E
  lineOver : line.thenMap over = forget A 1
  ends : ∀ side, (endpointMap A side).thenMap line = point

namespace Loop

variable {A E : Context.{u}} {over : Map E A}

theorem ext {first next : Loop over} (point : first.point = next.point) (line : first.line = next.line) : first = next := by
  cases first
  cases next
  cases point
  cases line
  rfl

def read (map : FamilyMap (projection A) over (Map.identityMap A)) : Loop over where
  point := (vertex A).thenMap map.value
  pointOver := Map.equal_of_apply_eq fun point => map.over ((vertex A).apply point)
  line := (names A).thenMap map.value
  lineOver := Map.equal_of_apply_eq fun point => map.over ((names A).apply point)
  ends side := congrArg (fun move => move.thenMap map.value) (signed A side)

variable (loop : Loop over)

private def value : Map (attachment A) E where
  apply {d} point := Quot.lift (fun tick => loop.line.apply (point.1, tick))
    (fun (left right : (representable 1).At d) (same : Identify left right) => by
      cases same with
      | endpoints first next =>
        exact (congrArg (fun move => move.apply point.1) (loop.ends first)).trans
          (congrArg (fun move => move.apply point.1) (loop.ends next)).symm) point.2
  natural point sub := by
    rcases point with ⟨parameter, clock⟩
    induction clock using Quot.ind with
    | mk tick => exact loop.line.natural (parameter, tick) sub

/-- Extend the specified original point and loop along the actual
    boundary attachment, without choosing any operations in its target. -/
def name : FamilyMap (projection A) over (Map.identityMap A) where
  value := value loop
  over point := by
    rcases point with ⟨parameter, clock⟩
    induction clock using Quot.ind with
    | mk tick => exact congrArg (fun move => move.apply (parameter, tick)) loop.lineOver

theorem name_line : (names A).thenMap loop.name.value = loop.line := rfl

theorem name_point : (vertex A).thenMap loop.name.value = loop.point := loop.ends false

theorem read_name : read loop.name = loop := ext (name_point loop) (name_line loop)

theorem name_read (map : FamilyMap (projection A) over (Map.identityMap A)) : (read map).name = map := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨parameter, clock⟩
  induction clock using Quot.ind <;> rfl

/-- The line represented by the original loop is the complete relative
    homotopy, including both signed edges and all restrictions. -/
def asRelative : RelativeMapHomotopy (Map.identityMap A) over where
  line := (readLine loop.line).value
  lineAt {d} point := congrArg (fun move => move.apply (A.restrict point CubeSub.weaken,
    Quot.mk _ (fun _ : Fin 1 => .literal 0 true : CubeSub 1 (d+1)))) loop.lineOver
  natural point sub := (readLine loop.line).natural point sub

theorem relative_end (side : Bool) : (loop.asRelative.atEnd side).value = loop.point := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((readLine loop.line).end_at point side).trans (congrArg (fun move => move.apply point) (loop.ends side))

variable (relative : RelativeMapHomotopy (Map.identityMap A) over) (point : Map A E)
  (pointOver : point.thenMap over = Map.identityMap A) (ends : ∀ side, (relative.atEnd side).value = point)

private def namedRelative : NamedLine A E where
  value := relative.line
  natural := relative.natural
  endpoint _ := point
  end_at probe side := congrArg (fun move => move.apply probe) (ends side)

/-- A checked full relative loop with its actual two endpoints supplies
    the exact cylindrical boundary data for the attachment. -/
def ofRelative : Loop over where
  point := point
  pointOver := pointOver
  line := nameLine (namedRelative relative point ends)
  lineOver := by
    apply Map.equal_of_apply_eq
    rintro d ⟨parameter, phase⟩
    induction phase using Quot.ind with
    | mk tick =>
      change over.apply (E.restrict (relative.line parameter) (substituteNewest (tick 0))) = parameter
      exact ((over.natural (relative.line parameter) (substituteNewest (tick 0))).symm.trans
        (congrArg (fun probe => A.restrict probe (substituteNewest (tick 0))) (relative.lineAt parameter))).trans
        ((A.compose parameter CubeSub.weaken (substituteNewest (tick 0))).trans
          ((congrArg (A.restrict parameter) (funext fun _ => rfl)).trans (A.identity parameter)))
  ends side := nameLine_endpoint (namedRelative relative point ends) side

theorem asRelative_ofRelative : (ofRelative relative point pointOver ends).asRelative = relative := by
  have exact : @(readLine (nameLine (namedRelative relative point ends))).value = @relative.line :=
    congrArg (fun (line : NamedLine A E) => @line.value)
      (SignatureNativeCodeLineGeometry.read_nameLine (namedRelative relative point ends))
  have agrees {first next : RelativeMapHomotopy (Map.identityMap A) over} (same : @first.line = @next.line) :
      first = next := by
    cases first
    cases next
    cases same
    rfl
  exact agrees exact

theorem ofRelative_asRelative : ofRelative loop.asRelative loop.point loop.pointOver loop.relative_end = loop := by
  refine ext (first := ofRelative loop.asRelative loop.point loop.pointOver loop.relative_end) (next := loop) rfl ?_
  calc
    _ = nameLine (readLine loop.line) := Map.equal_of_apply_eq fun _ => rfl
    _ = loop.line := name_readLine loop.line

end Loop

end
end NatCubical.Glue.Sections.SignatureNativePrefixLoopAttachment
