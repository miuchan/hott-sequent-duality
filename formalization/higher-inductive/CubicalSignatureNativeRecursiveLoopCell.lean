import CubicalSignatureNativeDependentSortInitiality
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureNativePointedCubeCurrying
import CubicalSignatureNativeGuardedCellModels

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveLoopCell

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace)
open SignatureNativePointedCubeCurrying (nameLine readLine nameLine_end readLine_end name_readLine read_nameLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Model B}

abbrev Total (X : Model B) := X.total.family.total
abbrev Index (X : Model B) := X.index.family.total
abbrev arity (X : Model B) := Parameters (Total X) 1

def ends : Extent 1 := (Extent.newest 0 false).union (Extent.newest 0 true)

theorem ends_allowed : Cofibrations.original.allows ends :=
  Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)

def clock (X : Model B) : Map (arity X) (representable 1) := ⟨Prod.snd, fun _ _ => rfl⟩

/-- The boundary is the union of both original interval faces in the actual varying arity. -/
def guard (X : Model B) : CofibrantParameterFace Cofibrations.original (arity X) :=
  CofibrantParameterFace.ofExtent ends ends_allowed (clock X)

def computedIndex (X : Model B) : Map (arity X) (Index X) := (forget (Total X) 1).thenMap X.projection.value

def boundary (X : Model B) : Map (faceContext (guard X)) (Total X) := (inclusion (guard X)).thenMap (forget (Total X) 1)

theorem boundary_over (X : Model B) : (boundary X).thenMap X.projection.value = (inclusion (guard X)).thenMap (computedIndex X) := rfl

def arityMap (move : Arrow X Y) : Map (arity X) (arity Y) where
  apply point := (move.total.value.apply point.1, point.2)
  natural point sub := Prod.ext (move.total.value.natural point.1 sub) rfl

theorem arity_identity (X : Model B) : arityMap (Arrow.id X) = Map.identityMap (arity X) := rfl

theorem arity_then (first : Arrow X Y) (next : Arrow Y Z) :
    arityMap (first.thenMap next) = (arityMap first).thenMap (arityMap next) := rfl

theorem guard_natural (move : Arrow X Y) : pullFace (guard Y) (arityMap move) = guard X := rfl

def guardMap (move : Arrow X Y) : Map (faceContext (guard X)) (faceContext (guard Y)) where
  apply point := ⟨(arityMap move).apply point.val, point.property⟩
  natural point sub := Subtype.ext ((arityMap move).natural point.val sub)

theorem guardMap_over (move : Arrow X Y) : (guardMap move).thenMap (inclusion (guard Y)) =
    (inclusion (guard X)).thenMap (arityMap move) := rfl

theorem index_natural (move : Arrow X Y) : (computedIndex X).thenMap move.index.value =
    (arityMap move).thenMap (computedIndex Y) :=
  Map.equal_of_apply_eq fun point => move.commutes_at point.1

theorem boundary_natural (move : Arrow X Y) : (boundary X).thenMap move.total.value = (guardMap move).thenMap (boundary Y) := rfl

private def emptyClock (d : Nat) : CubeSub 0 d := fun axis => axis.elim0

private def endpointName (side : Bool) (d : Nat) : CubeSub 1 d :=
  (CubeSub.close side : CubeSub 1 0).thenDo (emptyClock d)

private theorem endpointName_reads (side : Bool) (d : Nat) :
    (Quot.mk CubeEquivalent (endpointName side d) : (representable 1).At d) = RelativeMapHomotopy.endPosition side := by
  apply congrArg (Quot.mk _)
  funext axis
  have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  subst axis
  cases side <;> rfl

private theorem on_end {d : Nat} (side : Bool) (sub : CubeSub 1 d) (active : (Extent.newest 0 side).holds sub) :
    (Quot.mk CubeEquivalent sub : (representable 1).At d) = RelativeMapHomotopy.endPosition side := by
  refine (Quot.sound ?_).trans (endpointName_reads side d)
  intro axis valuation
  have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  subst axis
  cases side
  · exact Extent.newest_evaluates false sub active valuation
  · exact Extent.newest_evaluates true sub active valuation

theorem endpoint_guard (X : Model B) {d : Nat} (point : (Total X).At d) (side : Bool) :
    (guard X).Holds (point, RelativeMapHomotopy.endPosition side) := by
  have visible := (Extent.newest 0 side).stable (Extent.newest_close_active 0 side) (emptyClock d)
  apply (CofibrantParameterFace.ofExtent_holds_name ends ends_allowed (clock X)
    (point, RelativeMapHomotopy.endPosition side) (endpointName side d) (endpointName_reads side d).symm).mpr
  cases side
  · exact Or.inl visible
  · exact Or.inr visible

/-- On a generalized probe the guard is true exactly at a literal signed endpoint name,
    including representatives that name an endpoint through connections or reversals. -/
theorem guard_iff {d : Nat} (probe : (arity X).At d) :
    (guard X).Holds probe ↔ ∃ side : Bool, probe.2 = RelativeMapHomotopy.endPosition side := by
  constructor
  · rcases probe with ⟨point, tick⟩
    induction tick using Quot.ind with
    | mk raw =>
      intro supported
      have first := (CofibrantParameterFace.ofExtent_holds_name ends ends_allowed (clock X)
        (point, Quot.mk _ raw) raw rfl).mp supported
      rcases first with lower | upper
      · exact ⟨false, on_end false raw lower⟩
      · exact ⟨true, on_end true raw upper⟩
  · rintro ⟨side, named⟩
    have exact : probe = (probe.1, RelativeMapHomotopy.endPosition side) := Prod.ext rfl named
    rw [exact]
    exact endpoint_guard X probe.1 side

section Rule

open SignatureNativeGuardedCellModels (Arity Rule)
open SignatureNativeDependentSorts (category)

def carrier (B : Context.{u}) : Functor (category B) (category B) where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def cellArity (B : Context.{u}) : Arity (category B) where
  space := arity
  change f := arityMap f
  change_id := arity_identity
  change_comp := arity_then
  face := guard
  face_change := by
    intro X Y move d point
    rfl

/-- The guarded constructor adds a vertical loop at every element of the actual old total sort. -/
def rule (B : Context.{u}) : Rule (carrier B) where
  arity := cellArity B
  index := computedIndex
  index_natural f := index_natural f
  boundary := boundary
  boundary_over := boundary_over
  boundary_natural f := boundary_natural f

abbrev Cell (B : Context.{u}) := SignatureNativeGuardedCellModels.Model (rule B)

end Rule

/-- A section of the relative loop family over exactly the old total sort. -/
structure Loop (X : Model B) where
  path : RelativeMapHomotopy X.projection.value X.projection.value
  ends : ∀ side, (path.atEnd side).value = Map.identityMap (Total X)

namespace Loop

theorem ext {first next : Loop X} (same : first.path = next.path) : first = next := by
  cases first
  cases next
  cases same
  rfl

def reflexive (X : Model B) : Loop X where
  path := RelativeMapHomotopy.stationary (FamilyMap.identityFamily X.projection.value)
  ends side := congrArg FamilyMap.value (RelativeMapHomotopy.stationary_end (FamilyMap.identityFamily X.projection.value) side)

private def familyMap (value : Cell B) : SignatureNativePointedCubeCurrying.LineMap value.old.projection.value value.old.projection.value :=
  ⟨value.value, fun point => congrArg (fun map => map.apply point) value.over⟩

private theorem cell_end (value : Cell B) {d : Nat} (point : (Total value.old).At d) (side : Bool) :
    value.value.apply (point, RelativeMapHomotopy.endPosition side) = point :=
  congrArg (fun map => map.apply ⟨(point, RelativeMapHomotopy.endPosition side), endpoint_guard value.old point side⟩) value.onBoundary

def read (value : Cell B) : Loop value.old where
  path := readLine (familyMap value)
  ends side := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.value.apply point) (readLine_end (familyMap value) side)).trans (cell_end value point side)

def write (value : Loop X) : Cell B where
  old := X
  value := (nameLine value.path).value
  over := Map.equal_of_apply_eq (nameLine value.path).over
  onBoundary := by
    apply Map.equal_of_apply_eq
    intro d probe
    obtain ⟨side, exact⟩ := guard_iff probe.val |>.mp probe.property
    change (nameLine value.path).value.apply probe.val = probe.val.1
    have named : probe.val = (probe.val.1, RelativeMapHomotopy.endPosition side) := Prod.ext rfl exact
    exact (congrArg (nameLine value.path).value.apply named).trans
      ((congrArg (fun map => map.value.apply probe.val.1) (nameLine_end value.path side)).trans
        (congrArg (fun map => map.apply probe.val.1) (value.ends side)))

theorem read_write (value : Loop X) : read (write value) = value := ext (read_nameLine value.path)

private theorem cells_ext {first next : Cell B} (old : first.old = next.old) (value : HEq first.value next.value) : first = next := by
  cases first
  cases next
  cases old
  cases value
  rfl

theorem write_read (value : Cell B) : write (read value) = value := by
  have names : (nameLine (read value).path).value = value.value := congrArg FamilyMap.value (name_readLine (familyMap value))
  exact cells_ext rfl (heq_of_eq names)

def Preserves (first : Loop X) (next : Loop Y) (move : Arrow X Y) : Prop :=
  ∀ {d} (point : (Total X).At d), move.total.value.apply (first.path.line point) = next.path.line (move.total.value.apply point)

/-- The actual guarded arrow equation is precisely preservation of the full loop at
    every generalized element of the old total sort. -/
theorem preserves_iff (first next : Cell B) (move : Arrow first.old next.old) :
    first.value.thenMap move.total.value = (arityMap move).thenMap next.value ↔ Preserves (read first) (read next) move := by
  constructor
  · intro natural d point
    let time : (representable 1).At (d+1) := Quot.mk _ (fun _ => .literal 0 true)
    let probe : (arity first.old).At (d+1) := ((Total first.old).restrict point CubeSub.weaken, time)
    have names : (arityMap move).apply probe = ((Total next.old).restrict (move.total.value.apply point) CubeSub.weaken, time) :=
      Prod.ext (move.total.value.natural point CubeSub.weaken).symm rfl
    exact (congrArg (fun map => map.apply probe) natural).trans (congrArg next.value.apply names)
  · intro exact
    have before : (nameLine (read first).path).value = first.value := congrArg FamilyMap.value (name_readLine (familyMap first))
    have after : (nameLine (read next).path).value = next.value := congrArg FamilyMap.value (name_readLine (familyMap next))
    rw [← before, ← after]
    apply Map.equal_of_apply_eq
    rintro d ⟨point, time⟩
    induction time using Quot.ind with
    | mk clock =>
      change move.total.value.apply ((Total first.old).restrict ((read first).path.line point) (substituteNewest (clock 0))) =
        (Total next.old).restrict ((read next).path.line (move.total.value.apply point)) (substituteNewest (clock 0))
      exact (move.total.value.natural ((read first).path.line point) (substituteNewest (clock 0))).symm.trans
        (congrArg (fun value => (Total next.old).restrict value (substituteNewest (clock 0))) (exact point))

structure StrictArrow (first : Loop X) (next : Loop Y) where
  old : Arrow X Y
  preserves : Preserves first next old

def readArrow {first next : Cell B} (arrow : SignatureNativeGuardedCellModels.Arrow first next) :
    StrictArrow (read first) (read next) :=
  ⟨arrow.old, (preserves_iff first next arrow.old).mp arrow.preserves⟩

def writeArrow {first next : Cell B} (arrow : StrictArrow (read first) (read next)) :
    SignatureNativeGuardedCellModels.Arrow first next :=
  ⟨arrow.old, (preserves_iff first next arrow.old).mpr arrow.preserves⟩

theorem read_writeArrow {first next : Cell B} (arrow : StrictArrow (read first) (read next)) : readArrow (writeArrow arrow) = arrow := by
  cases arrow
  rfl

theorem write_readArrow {first next : Cell B} (arrow : SignatureNativeGuardedCellModels.Arrow first next) :
    writeArrow (readArrow arrow) = arrow :=
  SignatureNativeGuardedCellModels.Arrow.ext rfl

end Loop

section Empty

open SignatureNativeDependentSortInitiality (emptyInitial emptyOver)
open SignatureNativeCodeLineInitiality (emptyFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)

def emptyCell (B : Context.{u}) : Cell B := Loop.write (Loop.reflexive (emptyOver (emptyFamily B)))

/-- The empty-index, empty-total model is strictly initial for the actual recursive rule. -/
def strictInitial (B : Context.{u}) :
    Initial (D := SignatureNativeGuardedCellModels.category (rule B)) (emptyCell B) where
  arrow next := ⟨(emptyInitial B).arrow next.old, Map.equal_of_apply_eq fun point => point.1.2.elim⟩
  unique next other := SignatureNativeGuardedCellModels.Arrow.ext ((emptyInitial B).unique next.old other.old)

end Empty

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveLoopCell
