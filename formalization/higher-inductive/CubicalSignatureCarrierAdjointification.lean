import CubicalSignatureCoherentCarrierInverse

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CarrierAdjointification

open BoundSides (CubeSub Dimension)
open BrownDenominators
open BrownMappingPaths
open BrownMappingPathDenominators
open CoherentCarrierInverse

universe m

section SquareOperations

variable {E F : Presheaf.{m}}

private abbrev endFace (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

private theorem endFace_pull {d e : Nat} (sub : CubeSub d e) :
    (endFace d).pull sub.lift = endFace e := by
  apply Extent.ext_holds
  intro g next
  change (Extent.newest d false).holds (sub.lift.thenDo next) ∨
    (Extent.newest d true).holds (sub.lift.thenDo next) ↔ _
  exact or_congr
    (Iff.of_eq (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift false sub)))
    (Iff.of_eq (congrArg (fun extent : Extent (e+1) => extent.holds next) (Extent.newest_pull_lift true sub)))

private def endWalls {d : Nat} (lines : Bool → E.At (d+1)) : Wall E (endFace d) :=
  letI {e : Nat} (move : CubeSub (d+1) e) := Extent.newestDecidable false move
  (Wall.atNewest (lines false) false).union (Wall.atNewest (lines true) true)
    (fun sub first next => (Extent.newest_disjoint sub first next).elim)

private theorem endWalls_on {d e : Nat} (lines : Bool → E.At (d+1)) (side : Bool)
    (move : CubeSub (d+1) e) (shown : (Extent.newest d side).holds move) (active : (endFace d).holds move) :
    (endWalls lines).value move active = E.restrict (lines side) (exteriorMap move).lift := by
  letI {e : Nat} (next : CubeSub (d+1) e) := Extent.newestDecidable false next
  cases side
  · exact Wall.union_left (Wall.atNewest (lines false) false) (Wall.atNewest (lines true) true)
      (fun sub first next => (Extent.newest_disjoint sub first next).elim) move shown
  · exact Wall.union_right (Wall.atNewest (lines false) false) (Wall.atNewest (lines true) true)
      (fun sub first next => (Extent.newest_disjoint sub first next).elim) move shown

private theorem endWalls_pull {d e : Nat} (lines : Bool → E.At (d+1)) (sub : CubeSub d e)
    (after : Bool → E.At (e+1)) (same : ∀ side, E.restrict (lines side) sub.lift = after side) :
    HEq ((endWalls lines).pull sub.lift) (endWalls after) := by
  apply Wall.values_eq (endFace_pull sub)
  intro g move old new
  have atSide (side : Bool) (present : (Extent.newest d side).holds (sub.lift.thenDo move)) :
      ((endWalls lines).pull sub.lift).value move old = (endWalls after).value move new := by
    have visible : (Extent.newest e side).holds move :=
      congrArg (fun face : Extent (e+1) => face.holds move) (Extent.newest_pull_lift side sub) ▸ present
    have compares : E.restrict (lines side) (exteriorMap (sub.lift.thenDo move)).lift =
        E.restrict (after side) (exteriorMap move).lift := by
      rw [exteriorMap_lift, ← CubeSub.lift_compose, ← E.compose, same side]
    exact (endWalls_on lines side _ present old).trans (compares.trans (endWalls_on after side _ visible new).symm)
  rcases old with first | next
  · exact atSide false first
  · exact atSide true next

private theorem readWall {d e : Nat} {first next : Extent d} {left : Wall E first} {right : Wall E next}
    (extent : first = next) (same : HEq left right) (sub : CubeSub d e)
    (visible : first.holds sub) (after : next.holds sub) :
    left.value sub visible = right.value sub after := by
  cases extent
  cases same
  rfl

/-- A genuine CCHM square problem, with an initial line and its two
perpendicular walls. The fresh coordinate is the composition axis. -/
structure OpenSquare (over : Map E F) (d : Nat) where
  parameter : F.At ((d+1)+1)
  cap : E.At (d+1)
  sides : Bool → E.At (d+1)
  capAt : over.apply cap = F.restrict parameter (CubeSub.close false)
  sideAt : ∀ side, over.apply (sides side) = F.restrict parameter (CubeSub.close side : CubeSub (d+1) d).lift
  meets : ∀ side, E.restrict (sides side) (CubeSub.close false) = E.restrict cap (CubeSub.close side)

namespace OpenSquare

variable {over : Map E F} {d : Nat} (square : OpenSquare over d)

private def box : Box over (d+1) where
  parameter := square.parameter
  extent := endFace d
  cap := square.cap
  side := endWalls square.sides
  capAt := square.capAt
  sideAt move visible := by
    have readSide (side : Bool) (shown : (Extent.newest d side).holds move) :
        over.apply ((endWalls square.sides).value move visible) = F.restrict square.parameter move.lift := by
      exact (congrArg over.apply (endWalls_on square.sides side move shown visible)).trans
        (((over.natural (square.sides side) (exteriorMap move).lift).symm).trans
          ((congrArg (fun point => F.restrict point (exteriorMap move).lift) (square.sideAt side)).trans
            ((F.compose square.parameter (CubeSub.close side).lift (exteriorMap move).lift).trans
              ((congrArg (F.restrict square.parameter) (CubeSub.lift_compose (CubeSub.close side) (exteriorMap move))).trans
                (F.congruent square.parameter (Extent.factor_newest side move shown).lift)))))
    rcases visible with lower | upper
    · exact readSide false lower
    · exact readSide true upper
  lower move visible := by
    have readSide (side : Bool) (shown : (Extent.newest d side).holds move) :
        E.restrict ((endWalls square.sides).value move visible) (CubeSub.close false) = E.restrict square.cap move := by
      exact (congrArg (fun point => E.restrict point (CubeSub.close false)) (endWalls_on square.sides side move shown visible)).trans
        (((Box.end_restrict (square.sides side) (exteriorMap move) false).symm).trans
          ((congrArg (fun point => E.restrict point (exteriorMap move)) (square.meets side)).trans
            ((E.compose square.cap (CubeSub.close side) (exteriorMap move)).trans
              (E.congruent square.cap (Extent.factor_newest side move shown)))))
    rcases visible with lower | upper
    · exact readSide false lower
    · exact readSide true upper

private theorem allowed : Cofibrations.original.allows (endFace d) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)

variable (kan : Kan Cofibrations.original over)

def output : E.At (d+1) := kan.compose square.box allowed

theorem output_over : over.apply (square.output kan) = F.restrict square.parameter (CubeSub.close true) :=
  kan.atUpper square.box allowed

theorem output_face (side : Bool) :
    E.restrict (square.output kan) (CubeSub.close side) = E.restrict (square.sides side) (CubeSub.close true) := by
  let move : CubeSub (d+1) d := CubeSub.close side
  have shown : (Extent.newest d side).holds move := Extent.newest_close_active d side
  have active : (endFace d).holds move := by cases side; exact Or.inl shown; exact Or.inr shown
  have identity : (exteriorMap move).lift = CubeSub.identity :=
    (congrArg CubeSub.lift (weaken_close d side)).trans (cube_lift_identity d)
  exact (kan.onSide square.box allowed move active).trans
    (congrArg (fun line => E.restrict line (CubeSub.close true)) ((endWalls_on square.sides side move shown active).trans
      ((congrArg (E.restrict (square.sides side)) identity).trans (E.identity (square.sides side)))))

theorem output_natural {e : Nat} (change : CubeSub d e) (next : OpenSquare over e)
    (parameter : F.restrict square.parameter change.lift.lift = next.parameter)
    (cap : E.restrict square.cap change.lift = next.cap)
    (walls : ∀ side, E.restrict (square.sides side) change.lift = next.sides side) :
    E.restrict (square.output kan) change.lift = next.output kan := by
  have boxes : square.box.pull change.lift = next.box := by
    apply Box.ext_components parameter (endFace_pull change) cap
    exact readWall (endFace_pull change) (endWalls_pull square.sides change next.sides walls)
  exact (kan.natural square.box allowed change.lift).trans (kan.compose_equal boxes _ allowed)

end OpenSquare

end SquareOperations

section NaturalPaths

variable {X Y Z : Presheaf.{m}}

private abbrev terminalOver (X : Presheaf.{m}) := (fibreData (Map.identityMap X)).baseOver

/-- A natural line with the two indicated actual carrier maps as
endpoints; all later comparisons retain these endpoints. -/
structure NaturalPath (first next : Map X Y) where
  line : ∀ {d}, X.At d → Y.At (d+1)
  natural : ∀ {d e} (value : X.At d) (sub : CubeSub d e),
    Y.restrict (line value) sub.lift = line (X.restrict value sub)
  lower : ∀ {d} (value : X.At d), Y.restrict (line value) (CubeSub.close false) = first.apply value
  upper : ∀ {d} (value : X.At d), Y.restrict (line value) (CubeSub.close true) = next.apply value

namespace NaturalPath

variable {first next last : Map X Y} (path : NaturalPath first next)

def reverse : NaturalPath next first where
  line {d} value := Y.restrict (path.line value) (reverseLineSub d)
  natural value sub := (restrict_reverseLine_lift Y (path.line value) sub).trans
    (congrArg (fun line => Y.restrict line (reverseLineSub _)) (path.natural value sub))
  lower value := (restrict_reverseLine_close Y (path.line value) false).trans (path.upper value)
  upper value := (restrict_reverseLine_close Y (path.line value) true).trans (path.lower value)

def post (map : Map Y Z) : NaturalPath (first.thenMap map) (next.thenMap map) where
  line value := map.apply (path.line value)
  natural value sub := (map.natural (path.line value) sub.lift).trans (congrArg map.apply (path.natural value sub))
  lower value := (map.natural (path.line value) (CubeSub.close false)).trans (congrArg map.apply (path.lower value))
  upper value := (map.natural (path.line value) (CubeSub.close true)).trans (congrArg map.apply (path.upper value))

def pre (map : Map Z X) : NaturalPath (map.thenMap first) (map.thenMap next) where
  line value := path.line (map.apply value)
  natural value sub := (path.natural (map.apply value) sub).trans (congrArg path.line (map.natural value sub))
  lower value := path.lower (map.apply value)
  upper value := path.upper (map.apply value)

def relabel {start endMap : Map X Y}
    (atFirst : ∀ {d} (value : X.At d), first.apply value = start.apply value)
    (atLast : ∀ {d} (value : X.At d), next.apply value = endMap.apply value) :
    NaturalPath start endMap :=
  ⟨path.line,path.natural,fun value => (path.lower value).trans (atFirst value),
    fun value => (path.upper value).trans (atLast value)⟩

variable (following : NaturalPath next last) (kan : CarrierKan Y)

private def appendSquare {d : Nat} (value : X.At d) : OpenSquare (terminalOver Y) d where
  parameter := (terminalOver Y).apply (Y.restrict (path.line value) CubeSub.weaken)
  cap := path.line value
  sides := fun side => if side then following.line value else Y.restrict (first.apply value) CubeSub.weaken
  capAt := rfl
  sideAt _ := rfl
  meets side := by
    cases side
    · exact (restrict_weaken_close Y (first.apply value) false).trans (path.lower value).symm
    · exact (following.lower value).trans (path.upper value).symm

/-- Compose the actual lines by filling the square with the original
initial line and the two chosen perpendicular sides. -/
def append : NaturalPath first last where
  line value := (appendSquare path following value).output kan
  natural value sub :=
    (appendSquare path following value).output_natural kan sub
      (appendSquare path following (X.restrict value sub)) rfl (path.natural value sub) (fun side => by
        cases side
        · exact (restrict_weaken_lift Y (first.apply value) sub).trans
            (congrArg (fun member => Y.restrict member CubeSub.weaken) (first.natural value sub))
        · exact following.natural value sub)
  lower value := ((appendSquare path following value).output_face kan false).trans
    (restrict_weaken_close Y (first.apply value) true)
  upper value := ((appendSquare path following value).output_face kan true).trans (following.upper value)

end NaturalPath

end NaturalPaths

section VerticalContraction

variable {E B : Presheaf.{m}}

private def joinDiagonal (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  Fin.cases (.join (.literal 0 true) (.literal 1 true)) (fun old => .literal old.succ.succ true)

private theorem joinDiagonal_lift {d e : Nat} (sub : CubeSub d e) :
    (joinDiagonal d).thenDo sub.lift.lift = sub.lift.thenDo (joinDiagonal e) := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken =
    ((sub old).subst CubeSub.weaken).subst (joinDiagonal e)
  have shifts : (CubeSub.weaken : CubeSub e (e+1)).thenDo (joinDiagonal e) =
      CubeSub.weaken.thenDo CubeSub.weaken := rfl
  rw [Dimension.subst_compose, Dimension.subst_compose, shifts]

private theorem join_lower (d : Nat) :
    CubeEquivalent ((joinDiagonal d).thenDo (CubeSub.close false)) (CubeSub.identity : CubeSub (d+1) (d+1)) := by
  intro name valuation
  exact Fin.cases rfl (fun _ => rfl) name

private theorem join_lower_lift (d : Nat) :
    CubeEquivalent ((joinDiagonal d).thenDo (CubeSub.close false : CubeSub (d+1) d).lift)
      (CubeSub.identity : CubeSub (d+1) (d+1)) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0,true) || false) = valuation (0,true)
  exact Bool.or_false _

private theorem join_upper (d : Nat) :
    CubeEquivalent ((joinDiagonal d).thenDo (CubeSub.close true)) ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  exact Fin.cases rfl (fun _ => rfl) name

private theorem join_upper_lift (d : Nat) :
    CubeEquivalent ((joinDiagonal d).thenDo (CubeSub.close true : CubeSub (d+1) d).lift)
      ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0,true) || true) = true
  exact Bool.or_true _

variable (projection : Map E B) (centre : Map B E)
  (split : ∀ {d} (base : B.At d), projection.apply (centre.apply base) = base)
  (homotopy : NaturalPath (projection.thenMap centre) (Map.identityMap E))

private def loop {d : Nat} (point : E.At d) : B.At (d+1) :=
  projection.apply (homotopy.line point)

private theorem loop_natural {d e : Nat} (point : E.At d) (sub : CubeSub d e) :
    B.restrict (loop projection centre homotopy point) sub.lift =
      loop projection centre homotopy (E.restrict point sub) :=
  (projection.natural (homotopy.line point) sub.lift).trans (congrArg projection.apply (homotopy.natural point sub))

include split in
private theorem loop_lower {d : Nat} (point : E.At d) :
    B.restrict (loop projection centre homotopy point) (CubeSub.close false) = projection.apply point :=
  (projection.natural (homotopy.line point) (CubeSub.close false)).trans
    ((congrArg projection.apply (homotopy.lower point)).trans (split (projection.apply point)))

private theorem loop_upper {d : Nat} (point : E.At d) :
    B.restrict (loop projection centre homotopy point) (CubeSub.close true) = projection.apply point :=
  (projection.natural (homotopy.line point) (CubeSub.close true)).trans (congrArg projection.apply (homotopy.upper point))

private def correctionSquare {d : Nat} (point : E.At d) : OpenSquare projection d where
  parameter := B.restrict (loop projection centre homotopy point) (joinDiagonal d)
  cap := homotopy.line point
  sides side := if side then E.restrict point CubeSub.weaken else centre.apply (loop projection centre homotopy point)
  capAt := ((B.compose _ (joinDiagonal d) (CubeSub.close false)).trans
    ((B.congruent _ (join_lower d)).trans (B.identity _))).symm
  sideAt side := by
    cases side
    · exact (split (loop projection centre homotopy point)).trans
        ((B.compose _ (joinDiagonal d) (CubeSub.close false).lift).trans
          ((B.congruent _ (join_lower_lift d)).trans (B.identity _))).symm
    · exact (projection.natural point CubeSub.weaken).symm.trans
        ((B.compose _ (joinDiagonal d) (CubeSub.close true).lift).trans
          ((B.congruent _ (join_upper_lift d)).trans
            ((B.compose _ (CubeSub.close true) CubeSub.weaken).symm.trans
              (congrArg (fun value => B.restrict value CubeSub.weaken)
                (loop_upper projection centre homotopy point))))).symm
  meets side := by
    cases side
    · exact (centre.natural (loop projection centre homotopy point) (CubeSub.close false)).trans
        ((congrArg centre.apply (loop_lower projection centre split homotopy point)).trans (homotopy.lower point).symm)
    · exact (restrict_weaken_close E point false).trans (homotopy.upper point).symm

private theorem correction_over {d : Nat} (point : E.At d) (kan : Kan Cofibrations.original projection) :
    projection.apply ((correctionSquare projection centre split homotopy point).output kan) =
      B.restrict (projection.apply point) CubeSub.weaken := by
  let baseLine := loop projection centre homotopy point
  exact ((correctionSquare projection centre split homotopy point).output_over kan).trans
    ((B.compose baseLine (joinDiagonal d) (CubeSub.close true)).trans
      ((B.congruent baseLine (join_upper d)).trans
        ((B.compose baseLine (CubeSub.close true) CubeSub.weaken).symm.trans
          (congrArg (fun value => B.restrict value CubeSub.weaken) (loop_upper projection centre homotopy point)))))

/-- Over a Kan projection, rectify an ordinary homotopy of a strict
section to a vertical contraction. The join square keeps the original
homotopy on its cap, the section on its lower wall, and the original
point on its upper wall. -/
def fibresOfSplitHomotopy (kan : Kan Cofibrations.original projection) : ContractedFibres projection where
  centre := centre
  sectionAt := split
  line point := (correctionSquare projection centre split homotopy point).output kan
  overLine point := correction_over projection centre split homotopy point kan
  lower point := ((correctionSquare projection centre split homotopy point).output_face kan false).trans
    ((centre.natural (loop projection centre homotopy point) (CubeSub.close true)).trans
      (congrArg centre.apply (loop_upper projection centre homotopy point)))
  upper point := ((correctionSquare projection centre split homotopy point).output_face kan true).trans
    (restrict_weaken_close E point true)
  natural := by
    intro d e point sub
    apply (correctionSquare projection centre split homotopy point).output_natural kan sub
      (correctionSquare projection centre split homotopy (E.restrict point sub))
    · let baseLine := loop projection centre homotopy point
      exact (B.compose baseLine (joinDiagonal d) sub.lift.lift).trans
        ((congrArg (B.restrict baseLine) (joinDiagonal_lift sub)).trans
          ((B.compose baseLine sub.lift (joinDiagonal e)).symm.trans
            (congrArg (fun line => B.restrict line (joinDiagonal e)) (loop_natural projection centre homotopy point sub))))
    · exact homotopy.natural point sub
    · intro side
      cases side
      · exact (centre.natural (loop projection centre homotopy point) sub.lift).trans
          (congrArg centre.apply (loop_natural projection centre homotopy point sub))
      · exact restrict_weaken_lift E point sub

end VerticalContraction

section ActualInverse

variable {A B : Presheaf.{m}} (map : Map A B)

/-- An ordinary carrier homotopy equivalence with actual natural
homotopies, without a choice of triangle square. -/
structure QuasiInverse where
  inverse : Map B A
  unit : NaturalPath (map.thenMap inverse) (Map.identityMap A)
  counit : NaturalPath (inverse.thenMap map) (Map.identityMap B)

namespace QuasiInverse

variable {map} (given : QuasiInverse map)

private def leftProjection : Map (mappingCarrier map) A :=
  (endpoint B false).pullbackProjection map

private def constantPath : Map A (mappingCarrier map) where
  apply value := ⟨(value,B.restrict (map.apply value) CubeSub.weaken),restrict_weaken_close B _ false⟩
  natural value sub := Subtype.ext (Prod.ext rfl
    ((restrict_weaken_lift B (map.apply value) sub).trans
      (congrArg (fun member => B.restrict member CubeSub.weaken) (map.natural value sub))))

/-- The given counit is the literal right section of the mapping path. -/
def sectionMap : Map B (mappingCarrier map) where
  apply value := ⟨(given.inverse.apply value,given.counit.line value),given.counit.lower value⟩
  natural value sub := Subtype.ext (Prod.ext (given.inverse.natural value sub) (given.counit.natural value sub))

theorem section_over {d : Nat} (value : B.At d) :
    (finish map).apply (given.sectionMap.apply value) = value :=
  given.counit.upper value

private def pathInInput : NaturalPath ((leftProjection (map := map)).thenMap map) (finish map) where
  line value := value.val.2
  natural _ _ := rfl
  lower value := value.property
  upper _ := rfl

private def carrierKan (right : Kan Cofibrations.original (finish map)) (target : CarrierKan B) :
    CarrierKan (mappingCarrier map) :=
  DependentSum.composedKan target right

private def leftCentrePath (target : CarrierKan B) :
    let chosen := ((lowerUniformOfCarrierKan target).pullback map).contractedFibres
    NaturalPath ((leftProjection (map := map)).thenMap chosen.centre) (Map.identityMap (mappingCarrier map)) :=
  let chosen := ((lowerUniformOfCarrierKan target).pullback map).contractedFibres
  ⟨chosen.line,chosen.natural,chosen.lower,chosen.upper⟩

private def leftSectionPath (ambient : CarrierKan (mappingCarrier map)) (target : CarrierKan B) :
    NaturalPath ((leftProjection (map := map)).thenMap constantPath) (Map.identityMap (mappingCarrier map)) :=
  let raw := leftCentrePath (map := map) target
  let initial := (raw.pre ((leftProjection (map := map)).thenMap constantPath)).relabel (fun _ => rfl) (fun _ => rfl)
  initial.reverse.append raw ambient

/-- An ordinary homotopy of the mapping-path right section. The
four segments read the source projection's section, the given target
line through the inverse, the unit, and the source projection again. -/
def rightHomotopy (right : Kan Cofibrations.original (finish map)) (target : CarrierKan B) :
    NaturalPath ((finish map).thenMap given.sectionMap) (Map.identityMap (mappingCarrier map)) := by
  let ambient := carrierKan right target
  let left := leftSectionPath (map := map) ambient target
  let start := (left.pre ((finish map).thenMap given.sectionMap)).reverse
  let travel := ((pathInInput (map := map)).post given.inverse |>.post (constantPath (map := map))).reverse
  let unit := (given.unit.pre (leftProjection (map := map))).post (constantPath (map := map))
  exact (((start.append travel ambient).append unit ambient).append left ambient)

/-- Obtain a coherent contraction of the actual homotopy fibres from
the ordinary inverse homotopies and the two carrier Kan operations. -/
def contractedFibres (source : CarrierKan A) (target : CarrierKan B) :
    ContractedFibres (finish map) :=
  let right := rightKanOfCarrierKan map source target
  fibresOfSplitHomotopy (finish map) given.sectionMap given.section_over (given.rightHomotopy right target) right

/-- Adjointification preserves the supplied inverse and counit. Its
unit and triangle are read from the rectified natural contraction. -/
def adjointify (source : CarrierKan A) (target : CarrierKan B) : InverseData map :=
  InverseData.ofContractedFibres map (given.contractedFibres source target)

theorem adjointify_inverse (source : CarrierKan A) (target : CarrierKan B) :
    (given.adjointify source target).map = given.inverse :=
  Map.equal_of_apply_eq fun {_} _ => rfl

theorem adjointify_counit (source : CarrierKan A) (target : CarrierKan B) {d : Nat} (value : B.At d) :
    (given.adjointify source target).target.line value = given.counit.line value :=
  rfl

def extension (source : CarrierKan A) (target : CarrierKan B) :
    Data.FibreExtension (data := fibreData map) (cof := Cofibrations.original) :=
  readExtension map ((given.contractedFibres source target).toUniformFillers (rightKanOfCarrierKan map source target))

def ofCoherent (data : InverseData map) : QuasiInverse map where
  inverse := data.map
  unit := ⟨data.source.line,data.source.natural,data.sourceLower,data.sourceUpper⟩
  counit := ⟨data.target.line,data.target.natural,data.targetLower,data.targetUpper⟩

/-- A cubical homotopy equivalence on fibrant carriers and natural
extension of its actual homotopy fibres are equivalent conditions. -/
theorem extension_iff (source : CarrierKan A) (target : CarrierKan B) :
    Nonempty (Data.FibreExtension (data := fibreData map) (cof := Cofibrations.original)) ↔ Nonempty (QuasiInverse map) :=
  ⟨fun ⟨extension⟩ => ⟨ofCoherent (InverseData.ofExtension map extension)⟩,
    fun ⟨inverse⟩ => ⟨inverse.extension source target⟩⟩

end QuasiInverse

end ActualInverse

section Zigzags

variable {X Y : Presheaf.{m}}

def NaturalPath.constant (map : Map X Y) : NaturalPath map map where
  line value := Y.restrict (map.apply value) CubeSub.weaken
  natural value sub := (restrict_weaken_lift Y (map.apply value) sub).trans
    (congrArg (fun point => Y.restrict point CubeSub.weaken) (map.natural value sub))
  lower value := restrict_weaken_close Y (map.apply value) false
  upper value := restrict_weaken_close Y (map.apply value) true

/-- Any finite, directed or reversed chain of actual natural cubical
homotopies can be read with its original endpoints. -/
inductive NaturalZigzag : Map X Y → Map X Y → Type m
  | refl (map : Map X Y) : NaturalZigzag map map
  | forward {first next : Map X Y} : NaturalPath first next → NaturalZigzag first next
  | backward {first next : Map X Y} : NaturalPath next first → NaturalZigzag first next
  | thenPath {first next last : Map X Y} :
      NaturalZigzag first next → NaturalZigzag next last → NaturalZigzag first last

def NaturalZigzag.compress (kan : CarrierKan Y) :
    ∀ {first next : Map X Y}, NaturalZigzag first next → NaturalPath first next
  | _, _, .refl map => NaturalPath.constant map
  | _, _, .forward path => path
  | _, _, .backward path => path.reverse
  | _, _, .thenPath first next => (NaturalZigzag.compress kan first).append (NaturalZigzag.compress kan next) kan

variable (map : Map X Y)

/-- Carrier weak-equivalence witnesses may use finite zigzags for
both inverse composites. -/
structure WeakInverse where
  inverse : Map Y X
  unit : NaturalZigzag (map.thenMap inverse) (Map.identityMap X)
  counit : NaturalZigzag (inverse.thenMap map) (Map.identityMap Y)

namespace WeakInverse

variable {map}

def compress (witness : WeakInverse map) (source : CarrierKan X) (target : CarrierKan Y) : QuasiInverse map :=
  ⟨witness.inverse,witness.unit.compress source,witness.counit.compress target⟩

def ofQuasiInverse (witness : QuasiInverse map) : WeakInverse map :=
  ⟨witness.inverse,.forward witness.unit,.forward witness.counit⟩

theorem extension_iff (source : CarrierKan X) (target : CarrierKan Y) :
    Nonempty (Data.FibreExtension (data := fibreData map) (cof := Cofibrations.original)) ↔ Nonempty (WeakInverse map) :=
  (QuasiInverse.extension_iff source target).trans
    ⟨fun ⟨inverse⟩ => ⟨ofQuasiInverse inverse⟩, fun ⟨inverse⟩ => ⟨inverse.compress source target⟩⟩

end WeakInverse

end Zigzags

section Strict

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open ComponentRoofNerves (CoversRows)
open GuardedRoofComposition (Denominator)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

variable {source target : Models} (checked : CheckedPathRows covers target)
  (arrow : Strict covers source target)
  (sourceKan : ∀ sort, CarrierKan (source.carrier.carrier sort))
  (targetKan : ∀ sort, CarrierKan (target.carrier.carrier sort))

include sourceKan targetKan

/-- On these actual fibrant carrier objects, the strict mapping-path
right leg is a guarded denominator exactly when the original carrier
maps are homotopy equivalences and the right leg covers admitted rows. -/
theorem strictRightDenominator_iff_weakInverse :
    Denominator covers (checked.value covers arrow) ↔
      (∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort))) ∧ CoversRows covers (checked.value covers arrow) := by
  refine (strictRightDenominator_iff covers checked arrow).trans ?_
  constructor
  · rintro ⟨fibre,rows⟩
    exact ⟨fun sort => (WeakInverse.extension_iff (sourceKan sort) (targetKan sort)).mp (fibre sort),rows⟩
  · rintro ⟨inverse,rows⟩
    exact ⟨fun sort => (WeakInverse.extension_iff (sourceKan sort) (targetKan sort)).mpr (inverse sort),rows⟩

theorem strictRightDenominatorOfWeakInverse
    (inverse : ∀ sort, WeakInverse (arrow.carrier.component sort))
    (rows : CoversRows covers arrow) :
    Denominator covers (checked.value covers arrow) :=
  strictRightDenominator covers checked arrow
    (fun sort => ((inverse sort).compress (sourceKan sort) (targetKan sort)).extension (sourceKan sort) (targetKan sort)) rows

end Strict

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CarrierAdjointification
