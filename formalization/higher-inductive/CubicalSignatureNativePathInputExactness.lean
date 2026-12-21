import CubicalSignatureNativePathInputRule
import CubicalSignatureNativePointedCubeCurrying

namespace NatCubical.Glue.Sections.SignatureNativePathInputExactness

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePathInputRule
  (input rule PathInput pairIndex pairEnd readInput nameInput read_namedInput guard_side boundary_endpoint
    evaluateCube evaluateCube_endpoint evaluateCube_map newestClock)
open SignatureNativeArityRelativeIdentities (read write read_write write_read)
open SignatureNativePointedCubeCurrying (LineMap readLine nameLine readLine_end nameLine_end read_nameLine name_readLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u v

noncomputable section

section Vertical

variable {E A : Presheaf.{v}} (projection : Map E A)

/-- A whole path in the total presheaf whose entire index is constant. -/
abbrev Vertical := (applyPaths projection).pullback (constant A)

abbrev verticalIndex : Map (Vertical projection) A :=
  (applyPaths projection).pullbackProjection (constant A)

abbrev verticalLine : Map (Vertical projection) (paths E) :=
  (applyPaths projection).pullbackForget (constant A)

def verticalEndpoint (side : Bool) : Map (Vertical projection) E :=
  (verticalLine projection).thenMap (endpoint E side)

theorem verticalEndpoint_over_at {d : Nat} (point : (Vertical projection).At d) (side : Bool) :
    projection.apply ((verticalEndpoint projection side).apply point) = point.val.1 :=
  (projection.natural point.val.2 (CubeSub.close side)).symm.trans
    ((congrArg (fun index => A.restrict index (CubeSub.close side)) point.property).trans
      (restrict_weaken_close A point.val.1 side))

theorem verticalEndpoint_over (side : Bool) :
    (verticalEndpoint projection side).thenMap projection = verticalIndex projection :=
  Map.equal_of_apply_eq fun point => verticalEndpoint_over_at projection point side

def verticalConstant : Map E (Vertical projection) where
  apply point := ⟨(projection.apply point, E.restrict point CubeSub.weaken), (projection.natural point CubeSub.weaken).symm⟩
  natural point sub := Subtype.ext (Prod.ext (projection.natural point sub) (restrict_weaken_lift E point sub))

theorem verticalConstant_endpoint (side : Bool) :
    (verticalConstant projection).thenMap (verticalEndpoint projection side) = Map.identityMap E :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close E point side

private theorem diagonal_time_zero (d : Nat) :
    CubeEquivalent ((Connection.diagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      ((CubeSub.close false : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && false) = false
  exact Bool.and_false _

/-- Precompose the entire path with the connection deformation, over its
    constant index. This works before adding any chosen Kan operations. -/
def verticalContraction : RelativeMapHomotopy (verticalIndex projection) (verticalIndex projection) where
  line {d} point := ⟨(A.restrict point.val.1 CubeSub.weaken, E.restrict point.val.2 (Connection.diagonal d)), by
    change projection.apply (E.restrict point.val.2 (Connection.diagonal d)) =
      A.restrict (A.restrict point.val.1 CubeSub.weaken) CubeSub.weaken
    have projected : projection.apply point.val.2 = A.restrict point.val.1 CubeSub.weaken := point.property
    exact (projection.natural point.val.2 (Connection.diagonal d)).symm.trans
      ((congrArg (fun index => A.restrict index (Connection.diagonal d)) projected).trans
        ((A.compose point.val.1 CubeSub.weaken (Connection.diagonal d)).trans
          (A.compose point.val.1 CubeSub.weaken CubeSub.weaken).symm))⟩
  lineAt _ := rfl
  natural {d e} point sub := Subtype.ext (Prod.ext (restrict_weaken_lift A point.val.1 sub) (by
    change E.restrict (E.restrict point.val.2 (Connection.diagonal d)) sub.lift.lift =
      E.restrict (E.restrict point.val.2 sub.lift) (Connection.diagonal e)
    exact (E.compose point.val.2 (Connection.diagonal d) sub.lift.lift).trans
      ((congrArg (E.restrict point.val.2) (Connection.diagonal_lift sub)).trans
        (E.compose point.val.2 sub.lift (Connection.diagonal e)).symm)))

theorem verticalContraction_lower : ((verticalContraction projection).atEnd false).value =
    (verticalEndpoint projection false).thenMap (verticalConstant projection) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext ((restrict_weaken_close A point.val.1 false).trans
    (verticalEndpoint_over_at projection point false).symm) ?_
  change E.restrict (E.restrict point.val.2 (Connection.diagonal d)) (CubeSub.close false).lift =
    E.restrict (E.restrict point.val.2 (CubeSub.close false)) CubeSub.weaken
  exact (E.compose point.val.2 (Connection.diagonal d) (CubeSub.close false).lift).trans
    ((E.congruent point.val.2 (diagonal_time_zero d)).trans
      (E.compose point.val.2 (CubeSub.close false) CubeSub.weaken).symm)

theorem verticalContraction_upper : ((verticalContraction projection).atEnd true).value =
    Map.identityMap (Vertical projection) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext (restrict_weaken_close A point.val.1 true) ?_
  change E.restrict (E.restrict point.val.2 (Connection.diagonal d)) (CubeSub.close true).lift = point.val.2
  exact (E.compose point.val.2 (Connection.diagonal d) (CubeSub.close true).lift).trans
    ((E.congruent point.val.2 Connection.diagonal_close_lift_upper).trans (E.identity point.val.2))

variable {E' A' : Presheaf.{v}} (target : Map E' A') (totals : Map E E') (indices : Map A A')
  (square : totals.thenMap target = projection.thenMap indices)

/-- The actual coordinatewise map on vertical paths, permitting the index to vary. -/
def verticalMap : Map (Vertical projection) (Vertical target) where
  apply point := ⟨(indices.apply point.val.1, totals.apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) square).trans
      ((congrArg indices.apply point.property).trans (indices.natural point.val.1 CubeSub.weaken).symm)⟩
  natural point sub := Subtype.ext (Prod.ext (indices.natural point.val.1 sub) (totals.natural point.val.2 sub.lift))

end Vertical

section StrictOperations

variable {E A : Presheaf.{v}} {projection : Map E A}

/-- A strict path operation replaces each complete path by another path
    with exactly the same two named endpoints. -/
structure Operator (projection : Map E A) where
  value : Map (Vertical projection) (Vertical projection)
  ends : ∀ side, value.thenMap (verticalEndpoint projection side) = verticalEndpoint projection side

theorem Operator.ext {first next : Operator projection} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem Operator.index_at (operator : Operator projection) {d : Nat} (point : (Vertical projection).At d) :
    (operator.value.apply point).val.1 = point.val.1 :=
  (verticalEndpoint_over_at projection (operator.value.apply point) false).symm.trans
    ((congrArg projection.apply (congrArg (fun map => map.apply point) (operator.ends false))).trans
      (verticalEndpoint_over_at projection point false))

end StrictOperations

section ActualArity

variable {B : Context.{u}} (X : Model B)

abbrev VerticalPaths := Vertical X.projection.value

private theorem pathInput_ext {d : Nat} {first next : PathInput X d}
    (parameter : first.parameter = next.parameter) (line : first.line = next.line) : first = next := by
  cases first
  cases next
  cases parameter
  cases line
  rfl

def readVertical {d : Nat} (data : PathInput X d) : (VerticalPaths X).At d :=
  ⟨(((pairIndex B).map X).apply data.parameter, data.line), data.projects⟩

/-- Recover both stored endpoints by their two exact signed restrictions. -/
def nameVertical {d : Nat} (point : (VerticalPaths X).At d) : PathInput X d where
  parameter := ⟨((verticalEndpoint X.projection.value false).apply point,
    (verticalEndpoint X.projection.value true).apply point),
    (verticalEndpoint_over_at X.projection.value point true).trans
      (verticalEndpoint_over_at X.projection.value point false).symm⟩
  line := point.val.2
  endpoint side := by cases side <;> rfl
  projects := point.property.trans (congrArg (fun index => X.index.family.total.restrict index CubeSub.weaken)
    (verticalEndpoint_over_at X.projection.value point false).symm)

theorem read_nameVertical {d : Nat} (point : (VerticalPaths X).At d) :
    readVertical X (nameVertical X point) = point :=
  Subtype.ext (Prod.ext (verticalEndpoint_over_at X.projection.value point false) rfl)

theorem name_readVertical {d : Nat} (data : PathInput X d) :
    nameVertical X (readVertical X data) = data :=
  pathInput_ext X (Subtype.ext (Prod.ext (data.endpoint false) (data.endpoint true))) rfl

private abbrev writtenArity := (input B).space X
private abbrev normalized := Parameters (VerticalPaths X) 1

def readArity : Map (writtenArity X) (normalized X) where
  apply point := (readVertical X (readInput point), (point .clock).down)
  natural point sub := Prod.ext (Subtype.ext (Prod.ext
    (X.projection.value.natural (readInput point).parameter.val.1 sub) rfl)) rfl

def nameArity : Map (normalized X) (writtenArity X) where
  apply point := nameInput (nameVertical X point.1) point.2
  natural point sub := by
    funext part
    cases part
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact Prod.ext (Box.end_restrict (context := X.total.family.total) point.1.val.2 sub false)
          (Box.end_restrict (context := X.total.family.total) point.1.val.2 sub true)
      · rfl
    · rfl

/-- The written arity is the vertical path presheaf times the actual interval.
    Exact endpoints remain readable from the whole vertical path. -/
def arityIso : Iso (writtenArity X) (normalized X) where
  forward := readArity X
  backward := nameArity X
  backward_forward point := by
    funext part
    cases part
    · exact (congrArg (write _ _ _) (name_readVertical X (readInput point))).trans (write_read _ _ _ (point .identity))
    · rfl
  forward_backward point :=
    Prod.ext ((congrArg (readVertical X) (read_namedInput (nameVertical X point.1) point.2)).trans
      (read_nameVertical X point.1)) rfl

theorem nameArity_index :
    (nameArity X).thenMap ((rule B).index X) = (forget (VerticalPaths X) 1).thenMap (verticalIndex X.projection.value) :=
  Map.equal_of_apply_eq fun point => verticalEndpoint_over_at X.projection.value point.1 false

theorem readArity_index :
    (readArity X).thenMap ((forget (VerticalPaths X) 1).thenMap (verticalIndex X.projection.value)) = (rule B).index X := rfl

private def endpointsAt (side : Bool) : Map (VerticalPaths X) (normalized X) :=
  RelativeMapHomotopy.intervalEnd (VerticalPaths X) side

theorem nameArity_guard {d : Nat} (point : (normalized X).At d) :
    ((rule B).arity.face X).Holds ((nameArity X).apply point) ↔ ∃ side, point.2 = RelativeMapHomotopy.endPosition side :=
  guard_side ((nameArity X).apply point)

theorem nameArity_boundary {d : Nat} (path : (VerticalPaths X).At d) (side : Bool) :
    ((rule B).boundary X).apply ⟨((endpointsAt X side).thenMap (nameArity X)).apply path,
      (nameArity_guard X ((endpointsAt X side).apply path)).mpr ⟨side, rfl⟩⟩ =
      (verticalEndpoint X.projection.value side).apply path := by
  exact (boundary_endpoint (nameVertical X path) side).trans (by cases side <;> rfl)

end ActualArity

section Moves

variable {B : Context.{u}} {X Y : Model B} (f : Arrow X Y)

def moveVertical : Map (VerticalPaths X) (VerticalPaths Y) :=
  verticalMap X.projection.value Y.projection.value f.total.value f.index.value
    (congrArg FamilyMap.value f.commutes).symm

def moveArity : Map (normalized X) (normalized Y) :=
  ⟨fun point => ((moveVertical f).apply point.1, point.2), fun point sub =>
    Prod.ext ((moveVertical f).natural point.1 sub) rfl⟩

theorem readArity_move : ((input B).change f).thenMap (readArity Y) = (readArity X).thenMap (moveArity f) :=
  Map.equal_of_apply_eq fun point => Prod.ext
    (Subtype.ext (Prod.ext (f.commutes_at (readInput point).parameter.val.1).symm rfl)) rfl

theorem nameArity_move : (nameArity X).thenMap ((input B).change f) = (moveArity f).thenMap (nameArity Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let restored := ((input B).change f).apply ((nameArity X).apply point)
  have read := congrArg (fun map => map.apply ((nameArity X).apply point)) (readArity_move f)
  exact ((arityIso Y).backward_forward restored).symm.trans
    (congrArg (nameArity Y).apply (read.trans (congrArg (moveArity f).apply ((arityIso X).forward_backward point))))

end Moves

section Curry

variable {B : Context.{u}}

abbrev Guarded := SignatureNativeGuardedCellModels.Model (rule B)

private def normalizedValue (guarded : Guarded (B := B)) : LineMap (verticalIndex guarded.old.projection.value) guarded.old.projection.value where
  value := (nameArity guarded.old).thenMap guarded.value
  over point := (congrArg (fun map => map.apply ((nameArity guarded.old).apply point)) guarded.over).trans
    (congrArg (fun map => map.apply point) (nameArity_index guarded.old))

private abbrev originalLine (guarded : Guarded (B := B)) := readLine (normalizedValue guarded)

private theorem normalizedValue_end (guarded : Guarded (B := B))
    {d : Nat} (point : (VerticalPaths guarded.old).At d) (side : Bool) :
    (normalizedValue guarded).value.apply ((endpointsAt guarded.old side).apply point) =
      (verticalEndpoint guarded.old.projection.value side).apply point := by
  let named := ((endpointsAt guarded.old side).thenMap (nameArity guarded.old)).apply point
  have onGuard : ((rule B).arity.face guarded.old).Holds named :=
    (nameArity_guard guarded.old ((endpointsAt guarded.old side).apply point)).mpr ⟨side, rfl⟩
  exact (congrArg (fun map => map.apply ⟨named, onGuard⟩) guarded.onBoundary).trans
    (nameArity_boundary guarded.old point side)

private theorem originalLine_end (guarded : Guarded (B := B)) (side : Bool) :
    ((originalLine guarded).atEnd side).value = verticalEndpoint guarded.old.projection.value side :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.value.apply point) (readLine_end (normalizedValue guarded) side)).trans
      (normalizedValue_end guarded point side)

/-- Read an actual guarded constructor as an endomorphism on vertical paths. -/
def readOperator (guarded : Guarded (B := B)) : Operator guarded.old.projection.value where
  value := ⟨fun point => ⟨(point.val.1, (originalLine guarded).line point), (originalLine guarded).lineAt point⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((originalLine guarded).natural point sub))⟩
  ends := originalLine_end guarded

variable (X : Model B) (operator : Operator X.projection.value)

private def selectedLine : RelativeMapHomotopy (verticalIndex X.projection.value) X.projection.value where
  line point := (operator.value.apply point).val.2
  lineAt point := (operator.value.apply point).property.trans
    (congrArg (fun index => X.index.family.total.restrict index CubeSub.weaken) (operator.index_at point))
  natural point sub := congrArg (fun path => path.val.2) (operator.value.natural point sub)

private abbrev chosenValue := (nameLine (selectedLine X operator)).value

private theorem chosenValue_end {d : Nat} (point : (VerticalPaths X).At d) (side : Bool) :
    (chosenValue X operator).apply ((endpointsAt X side).apply point) = (verticalEndpoint X.projection.value side).apply point :=
  (congrArg (fun map => map.value.apply point) (nameLine_end (selectedLine X operator) side)).trans
    (congrArg (fun map => map.apply point) (operator.ends side))

/-- Uncurry an end-fixing operator to an actual guarded constructor over the identical old model. -/
def writeOperator : Guarded (B := B) where
  old := X
  value := (readArity X).thenMap (chosenValue X operator)
  over := Map.equal_of_apply_eq fun point => (nameLine (selectedLine X operator)).over ((readArity X).apply point)
  onBoundary := by
    apply Map.equal_of_apply_eq
    intro d point
    let actual := (readArity X).apply point.val
    obtain ⟨side, atEnd⟩ := (guard_side point.val).mp point.property
    change (chosenValue X operator).apply actual =
      evaluateCube X.total.family.total (readInput point.val).line actual.2
    have named : actual = (endpointsAt X side).apply actual.1 := Prod.ext rfl atEnd
    exact (congrArg (chosenValue X operator).apply named).trans
      ((chosenValue_end X operator actual.1 side).trans
        (((congrArg (evaluateCube X.total.family.total (readInput point.val).line) atEnd).trans
          (evaluateCube_endpoint X.total.family.total (readInput point.val).line side)).symm))

theorem write_read_value (guarded : Guarded (B := B)) :
    (writeOperator guarded.old (readOperator guarded)).value = guarded.value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.value.apply ((readArity guarded.old).apply point)) (name_readLine (normalizedValue guarded))).trans
      (congrArg guarded.value.apply ((arityIso guarded.old).backward_forward point))

private theorem guarded_ext {first next : Guarded (B := B)} (old : first.old = next.old)
    (same : HEq first.value next.value) : first = next := by
  cases first
  cases next
  cases old
  cases same
  rfl

theorem write_readOperator (guarded : Guarded (B := B)) : writeOperator guarded.old (readOperator guarded) = guarded :=
  guarded_ext rfl (heq_of_eq (write_read_value guarded))

theorem read_writeOperator : readOperator (writeOperator X operator) = operator := by
  have forms : normalizedValue (writeOperator X operator) = nameLine (selectedLine X operator) :=
    FamilyMap.equal_of_value_eq fun point => congrArg (chosenValue X operator).apply ((arityIso X).forward_backward point)
  have full := (congrArg readLine forms).trans (read_nameLine (selectedLine X operator))
  apply Operator.ext
  exact Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (operator.index_at point).symm
    (congrArg (fun path => path.line point) full))

end Curry

section Compatibility

variable {B : Context.{u}} {source target : Guarded (B := B)} (f : Arrow source.old target.old)

private theorem normalized_read (guarded : Guarded (B := B)) {d : Nat} (point : (normalized guarded.old).At d) :
    (normalizedValue guarded).value.apply point =
      evaluateCube guarded.old.total.family.total ((readOperator guarded).value.apply point.1).val.2 point.2 :=
  (congrArg (fun map => map.value.apply point) (name_readLine (normalizedValue guarded))).symm

private theorem original_read (guarded : Guarded (B := B)) {d : Nat} (point : (writtenArity guarded.old).At d) :
    guarded.value.apply point =
      evaluateCube guarded.old.total.family.total
        ((readOperator guarded).value.apply ((readArity guarded.old).apply point).1).val.2 ((readArity guarded.old).apply point).2 :=
  (congrArg guarded.value.apply ((arityIso guarded.old).backward_forward point)).symm.trans
    (normalized_read guarded ((readArity guarded.old).apply point))

/-- The exact strict preservation test for the declared cell is the same
    as commuting with the end-fixing operator on the complete paths. -/
theorem preserves_iff :
    source.value.thenMap f.total.value = ((input B).change f).thenMap target.value ↔
      (readOperator source).value.thenMap (moveVertical f) = (moveVertical f).thenMap (readOperator target).value := by
  constructor
  · intro preserves
    have normalized : (normalizedValue source).value.thenMap f.total.value =
        (moveArity f).thenMap (normalizedValue target).value :=
      (congrArg (nameArity source.old).thenMap preserves).trans
        (congrArg (fun map => map.thenMap target.value) (nameArity_move f))
    apply Map.equal_of_apply_eq
    intro d point
    let sample := ((VerticalPaths source.old).restrict point CubeSub.weaken, newestClock d)
    have atSample : (moveArity f).apply sample =
        ((VerticalPaths target.old).restrict ((moveVertical f).apply point) CubeSub.weaken, newestClock d) :=
      Prod.ext ((moveVertical f).natural point CubeSub.weaken).symm rfl
    exact Subtype.ext (Prod.ext rfl
      ((congrArg (fun map => map.apply sample) normalized).trans
        (congrArg (normalizedValue target).value.apply atSample)))
  · intro preserves
    apply Map.equal_of_apply_eq
    intro d point
    let named := (readArity source.old).apply point
    let after := ((input B).change f).apply point
    have matchPath : f.total.value.apply ((readOperator source).value.apply named.1).val.2 =
        ((readOperator target).value.apply ((moveVertical f).apply named.1)).val.2 :=
      congrArg (fun path => path.val.2) (congrArg (fun map => map.apply named.1) preserves)
    have matchArity : (moveArity f).apply named = (readArity target.old).apply after :=
      (congrArg (fun map => map.apply point) (readArity_move f)).symm
    exact (congrArg f.total.value.apply (original_read source point)).trans
      ((evaluateCube_map f.total.value ((readOperator source).value.apply named.1).val.2 named.2).trans
        ((congrArg (fun path => evaluateCube target.old.total.family.total path named.2) matchPath).trans
          ((congrArg (fun arg : (normalized target.old).At d => evaluateCube target.old.total.family.total
            ((readOperator target).value.apply arg.1).val.2 arg.2) matchArity).trans
            (original_read target after).symm)))

end Compatibility

end
end NatCubical.Glue.Sections.SignatureNativePathInputExactness
