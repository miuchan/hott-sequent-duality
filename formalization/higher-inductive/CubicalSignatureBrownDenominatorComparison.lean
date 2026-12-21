import CubicalSignatureRoofFillerIndependence
import CubicalPresheafPathKan
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators

open BoundSides (CubeSub Dimension)
open Signature LedgerIteration ConstructorCharts ScheduledTarget

universe m w

section Carriers

variable {A B : Presheaf.{m}} (over : Map A B)

/-- A centre in every strict fibre and a natural vertical path from
the centre to each member of that fibre. -/
structure ContractedFibres where
  centre : Map B A
  sectionAt : ∀ {d} (base : B.At d), over.apply (centre.apply base) = base
  line : ∀ {d}, A.At d → A.At (d+1)
  overLine : ∀ {d} (member : A.At d),
    over.apply (line member) = B.restrict (over.apply member) CubeSub.weaken
  lower : ∀ {d} (member : A.At d),
    A.restrict (line member) (CubeSub.close false) = centre.apply (over.apply member)
  upper : ∀ {d} (member : A.At d), A.restrict (line member) (CubeSub.close true) = member
  natural : ∀ {d e} (member : A.At d) (change : CubeSub d e),
    A.restrict (line member) change.lift = line (A.restrict member change)

variable {over}

/-- Uniformity is a condition on actual selected lifts and the full
partial datum, including substitutions with connections or reversals. -/
structure UniformFillers (cof : Cofibrations) where
  lifts : CubeLifting.HasFillers over cof
  natural : ∀ {d e} {face : Extent d} (allowed : cof.allows face)
    (base : B.At d) (boundary : Partial A face) (liesOver : CubeLifting.OnCube over base boundary)
    (change : CubeSub d e)
    (restricted : CubeLifting.OnCube over (B.restrict base change) (boundary.pull change)),
    A.restrict (lifts face allowed base boundary liesOver).value change =
      (lifts (face.pull change) (cof.pull allowed change) (B.restrict base change) (boundary.pull change) restricted).value

namespace ContractedFibres

variable (contract : ContractedFibres over) {d : Nat} {face : Extent d}
  (base : B.At d) (boundary : Partial A face)
  (liesOver : CubeLifting.OnCube over base boundary)

private def boundaryWall : Wall A face where
  value move visible := contract.line (boundary.value move visible)
  natural move change visible after :=
    (contract.natural _ change).trans (congrArg contract.line (boundary.natural move change visible after))
  congruent same visible after := congrArg contract.line (boundary.congruent same visible after)

private def boundaryBox : Box over d where
  parameter := B.restrict base CubeSub.weaken
  extent := face
  cap := contract.centre.apply base
  side := contract.boundaryWall boundary
  capAt := (contract.sectionAt base).trans (restrict_weaken_close B base false).symm
  sideAt move visible := by
    change over.apply (contract.line (boundary.value move visible)) = B.restrict (B.restrict base CubeSub.weaken) move.lift
    rw [contract.overLine, liesOver move visible, restrict_weaken_lift]
  lower move visible := by
    change A.restrict (contract.line (boundary.value move visible)) (CubeSub.close false) =
      A.restrict (contract.centre.apply base) move
    rw [contract.lower, liesOver move visible, contract.centre.natural]

private theorem box_upper : (contract.boundaryBox base boundary liesOver).upper = base :=
  restrict_weaken_close B base true

private theorem box_pull {e : Nat} (change : CubeSub d e)
    (restricted : CubeLifting.OnCube over (B.restrict base change) (boundary.pull change)) :
    (contract.boundaryBox base boundary liesOver).pull change =
      contract.boundaryBox (B.restrict base change) (boundary.pull change) restricted := by
  apply Box.ext_components
  · exact restrict_weaken_lift B base change
  · rfl
  · exact contract.centre.natural base change
  · intros
    rfl

/-- Compose the lines from the fibre centre to the prescribed side
values, in the constant base line. The upper cap fills the face. -/
def toUniformFillers {cof : Cofibrations} (kan : Kan cof over) : UniformFillers (over := over) cof where
  lifts face allowed base boundary liesOver := by
    let box := contract.boundaryBox base boundary liesOver
    refine ⟨kan.compose box allowed, (kan.atUpper box allowed).trans (contract.box_upper base boundary liesOver), ?_⟩
    intro e move visible
    exact (kan.onSide box allowed move visible).trans (contract.upper (boundary.value move visible))
  natural allowed base boundary liesOver change restricted := by
    let box := contract.boundaryBox base boundary liesOver
    exact (kan.natural box allowed change).trans
      (kan.compose_equal (contract.box_pull base boundary liesOver change restricted) _ _)

end ContractedFibres

namespace UniformFillers

variable {cof : Cofibrations} {d e : Nat}

private theorem restrictProblem {face : Extent d} {base : B.At d} {boundary : Partial A face}
    (overCube : CubeLifting.OnCube over base boundary) (change : CubeSub d e) :
    CubeLifting.OnCube over (B.restrict base change) (boundary.pull change) :=
  fun next shown => (overCube (change.thenDo next) shown).trans (B.compose base change next).symm

private theorem sameValue (uniform : UniformFillers (over := over) cof)
    {firstFace nextFace : Extent d} {firstBase nextBase : B.At d}
    {first : Partial A firstFace} {next : Partial A nextFace}
    (baseEq : firstBase = nextBase) (faceEq : firstFace = nextFace) (dataEq : HEq first next)
    (firstAllowed : cof.allows firstFace) (nextAllowed : cof.allows nextFace)
    (firstOver : CubeLifting.OnCube over firstBase first) (nextOver : CubeLifting.OnCube over nextBase next) :
    (uniform.lifts firstFace firstAllowed firstBase first firstOver).value =
      (uniform.lifts nextFace nextAllowed nextBase next nextOver).value := by
  cases baseEq
  cases faceEq
  cases dataEq
  rfl

private theorem naturalOf (uniform : UniformFillers (over := over) cof)
    {firstFace : Extent d} {nextFace : Extent e} {firstBase : B.At d} {nextBase : B.At e}
    {first : Partial A firstFace} {next : Partial A nextFace} (change : CubeSub d e)
    (baseEq : B.restrict firstBase change = nextBase) (faceEq : firstFace.pull change = nextFace)
    (dataEq : HEq (first.pull change) next)
    (firstAllowed : cof.allows firstFace) (nextAllowed : cof.allows nextFace)
    (firstOver : CubeLifting.OnCube over firstBase first) (nextOver : CubeLifting.OnCube over nextBase next) :
    A.restrict (uniform.lifts firstFace firstAllowed firstBase first firstOver).value change =
      (uniform.lifts nextFace nextAllowed nextBase next nextOver).value :=
  (uniform.natural firstAllowed firstBase first firstOver change (restrictProblem firstOver change)).trans
    (uniform.sameValue baseEq faceEq dataEq _ nextAllowed _ nextOver)

private def emptyBoundary (d : Nat) : Partial A (Extent.empty d) where
  value _ visible := (Extent.empty_elim visible).elim
  natural _ _ visible _ := (Extent.empty_elim visible).elim
  congruent _ visible _ := (Extent.empty_elim visible).elim

private def centreValue (uniform : UniformFillers (over := over) Cofibrations.original) (base : B.At d) :=
  uniform.lifts (Extent.empty d) (Extent.empty_allowed d) base (emptyBoundary d)
    (fun _ shown => (Extent.empty_elim shown).elim)

private def centre (uniform : UniformFillers (over := over) Cofibrations.original) : Map B A where
  apply base := (uniform.centreValue base).value
  natural _base change :=
    uniform.naturalOf change rfl (Extent.formula_pull .bottom change)
      (Partial.values_heq (Extent.formula_pull .bottom change) fun _ _ shown => (Extent.empty_elim shown).elim)
      _ _ (fun _ shown => (Extent.empty_elim shown).elim) (fun _ shown => (Extent.empty_elim shown).elim)

private abbrev endpoints (d : Nat) : Extent (d+1) :=
  (Extent.newest d false).union (Extent.newest d true)

private def endpointPartial (value : A.At d) (side : Bool) : Partial A (Extent.newest d side) where
  value move _ := A.restrict value (exteriorMap move)
  natural move next _ _ :=
    (A.compose value (exteriorMap move) next).trans (congrArg (A.restrict value) (cube_compose CubeSub.weaken move next))
  congruent same _ _ := A.congruent value (same.before CubeSub.weaken)

private def endpointBoundary (left right : A.At d) : Partial A (endpoints d) :=
  letI {e : Nat} (move : CubeSub (d+1) e) := Extent.newestDecidable false move
  (endpointPartial left false).union (endpointPartial right true)
    (fun move lower upper => (Extent.newest_disjoint move lower upper).elim)

private theorem endpoint_value (left right : A.At d) (side : Bool) (move : CubeSub (d+1) e)
    (shown : (Extent.newest d side).holds move) (active : (endpoints d).holds move) :
    (endpointBoundary left right).value move active =
      A.restrict (if side then right else left) (exteriorMap move) := by
  letI {e : Nat} (change : CubeSub (d+1) e) := Extent.newestDecidable false change
  cases side
  · exact Partial.union_left (endpointPartial left false) (endpointPartial right true)
      (fun move lower upper => (Extent.newest_disjoint move lower upper).elim) move shown
  · exact Partial.union_right (endpointPartial left false) (endpointPartial right true)
      (fun move lower upper => (Extent.newest_disjoint move lower upper).elim) move shown

private theorem endpoints_pull (change : CubeSub d e) :
    (endpoints d).pull change.lift = endpoints e := by
  apply Extent.ext_holds
  intro f next
  change (Extent.newest d false).holds (change.lift.thenDo next) ∨
    (Extent.newest d true).holds (change.lift.thenDo next) ↔ _
  exact or_congr
    (Iff.of_eq (congrArg (fun face : Extent (e+1) => face.holds next) (Extent.newest_pull_lift false change)))
    (Iff.of_eq (congrArg (fun face : Extent (e+1) => face.holds next) (Extent.newest_pull_lift true change)))

private theorem endpointBoundary_pull (left right : A.At d) (change : CubeSub d e) :
    HEq ((endpointBoundary left right).pull change.lift)
      (endpointBoundary (A.restrict left change) (A.restrict right change)) := by
  apply Partial.values_heq (endpoints_pull change)
  intro f next before after
  have read (side : Bool)
      (shown : (Extent.newest d side).holds (change.lift.thenDo next)) :
      ((endpointBoundary left right).pull change.lift).value next before =
        (endpointBoundary (A.restrict left change) (A.restrict right change)).value next after := by
    have onNext : (Extent.newest e side).holds next :=
      congrArg (fun face : Extent (e+1) => face.holds next) (Extent.newest_pull_lift side change) ▸ shown
    have compare : A.restrict (if side then right else left) (exteriorMap (change.lift.thenDo next)) =
        A.restrict (if side then A.restrict right change else A.restrict left change) (exteriorMap next) := by
      cases side
      · rw [exteriorMap_lift]
        exact (A.compose left change (exteriorMap next)).symm
      · rw [exteriorMap_lift]
        exact (A.compose right change (exteriorMap next)).symm
    exact (endpoint_value left right side _ shown before).trans
      (compare.trans (endpoint_value _ _ side next onNext after).symm)
  rcases before with lower | upper
  · exact read false lower
  · exact read true upper

private theorem verticalOver (uniform : UniformFillers (over := over) Cofibrations.original) (member : A.At d) :
    CubeLifting.OnCube over (B.restrict (over.apply member) CubeSub.weaken)
      (endpointBoundary (uniform.centre.apply (over.apply member)) member) := by
  let base := over.apply member
  let first := uniform.centre.apply base
  intro e move visible
  have overSide (side : Bool) (shown : (Extent.newest d side).holds move) :
      over.apply ((endpointBoundary first member).value move visible) = B.restrict (B.restrict base CubeSub.weaken) move := by
    rw [endpoint_value first member side move shown visible, ← over.natural, B.compose]
    change B.restrict (over.apply (if side then member else first)) (exteriorMap move) = _
    cases side
    · exact congrArg (fun point => B.restrict point (exteriorMap move)) (uniform.centreValue base).over
    · rfl
  rcases visible with lower | upper
  · exact overSide false lower
  · exact overSide true upper

private def verticalFill (uniform : UniformFillers (over := over) Cofibrations.original) (member : A.At d) :=
  uniform.lifts (endpoints d)
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true))
    (B.restrict (over.apply member) CubeSub.weaken)
    (endpointBoundary (uniform.centre.apply (over.apply member)) member) (uniform.verticalOver member)

private theorem vertical_end (uniform : UniformFillers (over := over) Cofibrations.original) (member : A.At d)
    (side : Bool) :
    A.restrict (uniform.verticalFill member).value (CubeSub.close side) =
      if side then member else uniform.centre.apply (over.apply member) := by
  let close : CubeSub (d+1) d := CubeSub.close side
  have boundary : (Extent.newest d side).holds close := Extent.newest_close_active d side
  have visible : (endpoints d).holds close := by cases side; exact .inl boundary; exact .inr boundary
  exact ((uniform.verticalFill member).agrees close visible).trans
    ((endpoint_value _ member side close boundary visible).trans
      ((congrArg (A.restrict _) (weaken_close d side)).trans (A.identity _)))

/-- Uniform face lifts themselves give natural fibre centres and
vertical contractions by filling the empty face and both endpoints. -/
def contractedFibres (uniform : UniformFillers (over := over) Cofibrations.original) : ContractedFibres over where
  centre := uniform.centre
  sectionAt base := (uniform.centreValue base).over
  line member := (uniform.verticalFill member).value
  overLine member := (uniform.verticalFill member).over
  lower member := uniform.vertical_end member false
  upper member := uniform.vertical_end member true
  natural member change := by
    have baseEq : B.restrict (over.apply member) change = over.apply (A.restrict member change) :=
      over.natural member change
    have centreEq : A.restrict (uniform.centre.apply (over.apply member)) change =
        uniform.centre.apply (over.apply (A.restrict member change)) :=
      (uniform.centre.natural _ change).trans (congrArg uniform.centre.apply baseEq)
    change A.restrict (uniform.verticalFill member).value change.lift =
      (uniform.verticalFill (A.restrict member change)).value
    unfold verticalFill
    exact uniform.naturalOf change.lift ((restrict_weaken_lift B (over.apply member) change).trans
      (congrArg (fun base => B.restrict base CubeSub.weaken) baseEq)) (endpoints_pull change)
      ((endpointBoundary_pull _ _ change).trans (heq_of_eq (congrArg
        (fun centre => endpointBoundary centre (A.restrict member change)) centreEq))) _ _
      (uniform.verticalOver member) (uniform.verticalOver (A.restrict member change))

private theorem rebuildMove (move : CubeSub (d+1) e) :
    (exteriorMap move).lift.thenDo (FibreAxes.specialize (move 0)) = move := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change (((move old.succ).subst CubeSub.weaken).subst (FibreAxes.specialize (move 0))) = move old.succ
  rw [Dimension.subst_compose, FibreAxes.weaken_specialize, Dimension.subst_identity]

private theorem specializeEquivalent {first next : Dimension d}
    (same : ∀ valuation, first.erase.eval valuation = next.erase.eval valuation) :
    CubeEquivalent (FibreAxes.specialize first) (FibreAxes.specialize next) := by
  intro name valuation
  exact Fin.cases (same valuation) (fun _ => rfl) name

private def sidePartial {face : Extent d} (wall : Wall A face) :
    Partial A (face.pull (CubeSub.weaken : CubeSub d (d+1))) where
  value move visible := A.restrict (wall.value (exteriorMap move) visible) (FibreAxes.specialize (move 0))
  natural move next visible after := by
    rw [A.compose, PathLine.Member.specialize_restrict, ← A.compose,
      wall.natural (exteriorMap move) next visible (face.stable visible next)]
    change A.restrict (wall.value ((exteriorMap move).thenDo next) _) (FibreAxes.specialize ((move 0).subst next)) =
      A.restrict (wall.value (exteriorMap (move.thenDo next)) after) (FibreAxes.specialize ((move 0).subst next))
    have same : (exteriorMap move).thenDo next = exteriorMap (move.thenDo next) :=
      cube_compose CubeSub.weaken move next
    exact congrArg (fun value => A.restrict value (FibreAxes.specialize ((move 0).subst next))) (wall.value_congr same _ _)
  congruent := by
    intro f first next same visible after
    exact (A.congruent _ (specializeEquivalent (same 0))).trans
      (congrArg (fun value => A.restrict value (FibreAxes.specialize (next 0)))
        (wall.congruent (same.before CubeSub.weaken) visible after))

private abbrev boxFace (box : Box over d) :=
  (Extent.newest d false).union (box.extent.pull (CubeSub.weaken : CubeSub d (d+1)))

private theorem sideOnCap (box : Box over d) (move : CubeSub (d+1) e)
    (onCap : (Extent.newest d false).holds move) (onWall : box.extent.holds (exteriorMap move)) :
    (endpointPartial box.cap false).value move onCap = (sidePartial box.side).value move onWall := by
  change A.restrict box.cap (exteriorMap move) =
    A.restrict (box.side.value (exteriorMap move) onWall) (FibreAxes.specialize (move 0))
  exact (box.lower (exteriorMap move) onWall).symm.trans
    (A.congruent _ (specializeEquivalent (fun valuation => (Extent.newest_evaluates false move onCap valuation).symm)))

private def boxBoundary (box : Box over d) : Partial A (boxFace box) :=
  letI {e : Nat} (move : CubeSub (d+1) e) := Extent.newestDecidable false move
  (endpointPartial box.cap false).union (sidePartial box.side) (sideOnCap box)

private theorem boxBoundary_cap (box : Box over d) (move : CubeSub (d+1) e)
    (onCap : (Extent.newest d false).holds move) :
    (boxBoundary box).value move (.inl onCap) = A.restrict box.cap (exteriorMap move) := by
  letI {e : Nat} (change : CubeSub (d+1) e) := Extent.newestDecidable false change
  exact Partial.union_left (endpointPartial box.cap false) (sidePartial box.side) (sideOnCap box) move onCap

private theorem boxBoundary_wall (box : Box over d) (move : CubeSub (d+1) e)
    (onWall : box.extent.holds (exteriorMap move)) :
    (boxBoundary box).value move (.inr onWall) =
      A.restrict (box.side.value (exteriorMap move) onWall) (FibreAxes.specialize (move 0)) := by
  letI {e : Nat} (change : CubeSub (d+1) e) := Extent.newestDecidable false change
  exact Partial.union_right (endpointPartial box.cap false) (sidePartial box.side) (sideOnCap box) move onWall

private theorem boxOver (box : Box over d) : CubeLifting.OnCube over box.parameter (boxBoundary box) := by
  intro e move visible
  rcases visible with onCap | onWall
  · rw [boxBoundary_cap box move onCap, ← over.natural, box.capAt, B.compose]
    exact B.congruent box.parameter (Extent.factor_newest false move onCap)
  · rw [boxBoundary_wall box move onWall, ← over.natural, box.sideAt, B.compose, rebuildMove]

private theorem boxFace_pull (box : Box over d) (change : CubeSub d e) :
    (boxFace box).pull change.lift = boxFace (box.pull change) := by
  apply Extent.ext_holds
  intro f move
  change (Extent.newest d false).holds (change.lift.thenDo move) ∨
    box.extent.holds (exteriorMap (change.lift.thenDo move)) ↔
    (Extent.newest e false).holds move ∨ box.extent.holds (change.thenDo (exteriorMap move))
  rw [exteriorMap_lift]
  exact or_congr (Iff.of_eq (congrArg (fun face : Extent (e+1) => face.holds move)
    (Extent.newest_pull_lift false change))) Iff.rfl

private theorem boxBoundary_pull (box : Box over d) (change : CubeSub d e) :
    HEq ((boxBoundary box).pull change.lift) (boxBoundary (box.pull change)) := by
  apply Partial.values_heq (boxFace_pull box change)
  intro f move before after
  rcases before with onCap | onWall
  · have nextCap : (Extent.newest e false).holds move :=
      congrArg (fun face : Extent (e+1) => face.holds move) (Extent.newest_pull_lift false change) ▸ onCap
    change (boxBoundary box).value (change.lift.thenDo move) (.inl onCap) =
      (boxBoundary (box.pull change)).value move (.inl nextCap)
    rw [boxBoundary_cap box _ onCap, boxBoundary_cap (box.pull change) _ nextCap, exteriorMap_lift]
    exact (A.compose box.cap change (exteriorMap move)).symm
  · have nextWall : (box.pull change).extent.holds (exteriorMap move) := by
      change box.extent.holds (change.thenDo (exteriorMap move))
      change box.extent.holds (exteriorMap (change.lift.thenDo move)) at onWall
      rwa [exteriorMap_lift] at onWall
    change (boxBoundary box).value (change.lift.thenDo move) (.inr onWall) =
      (boxBoundary (box.pull change)).value move (.inr nextWall)
    rw [boxBoundary_wall, boxBoundary_wall]
    change A.restrict (box.side.value (exteriorMap (change.lift.thenDo move)) onWall) (FibreAxes.specialize (move 0)) =
      A.restrict (box.side.value (change.thenDo (exteriorMap move)) nextWall) (FibreAxes.specialize (move 0))
    exact congrArg (fun value => A.restrict value (FibreAxes.specialize (move 0)))
      (box.side.value_congr (exteriorMap_lift change move) onWall nextWall)

private theorem boxFace_allowed (box : Box over d) (allowed : Cofibrations.original.allows box.extent) :
    Cofibrations.original.allows (boxFace box) :=
  Cofibrations.original.union (Extent.newest_allowed d false) (Cofibrations.original.pull allowed CubeSub.weaken)

private def fillBox (uniform : UniformFillers (over := over) Cofibrations.original)
    (box : Box over d) (allowed : Cofibrations.original.allows box.extent) :=
  uniform.lifts (boxFace box) (boxFace_allowed box allowed) box.parameter (boxBoundary box) (boxOver box)

private theorem liftedClosedWall (box : Box over d) (upper : Bool) (change : CubeSub d e)
    (onWall : box.extent.holds change) :
    box.extent.holds (exteriorMap ((CubeSub.close upper).thenDo change)) :=
  (exteriorMap_close upper change).symm ▸ onWall

private theorem boxBoundary_end (box : Box over d) (upper : Bool) (change : CubeSub d e)
    (onWall : box.extent.holds change) :
    (boxBoundary box).value ((CubeSub.close upper).thenDo change) (.inr (liftedClosedWall box upper change onWall)) =
      (box.side.endpoint upper).value change onWall := by
  rw [boxBoundary_wall box _ (liftedClosedWall box upper change onWall)]
  have endpoint : FibreAxes.specialize (((CubeSub.close upper).thenDo change) 0) = CubeSub.close upper := by
    cases upper <;> rfl
  rw [endpoint]
  exact congrArg (fun value => A.restrict value (CubeSub.close upper))
    (box.side.value_congr (exteriorMap_close upper change) _ onWall)

/-- Fill the literal lower and lateral faces of the given open box
and take its upper endpoint to obtain uniform relative composition. -/
def kan (uniform : UniformFillers (over := over) Cofibrations.original) : Kan Cofibrations.original over where
  compose box allowed := A.restrict (uniform.fillBox box allowed).value (CubeSub.close true)
  atUpper box allowed := (over.natural _ _).symm.trans
    (congrArg (fun parameter => B.restrict parameter (CubeSub.close true)) (uniform.fillBox box allowed).over)
  natural box allowed change :=
    (Box.end_restrict (uniform.fillBox box allowed).value change true).trans
      (congrArg (fun value => A.restrict value (CubeSub.close true))
        (uniform.naturalOf change.lift rfl (boxFace_pull box change) (boxBoundary_pull box change)
          (boxFace_allowed box allowed) (boxFace_allowed (box.pull change) (Cofibrations.original.pull allowed change)) (boxOver box) (boxOver (box.pull change))))
  full := by
    intro dim box allowed active
    have recovery : (CubeSub.close true).thenDo CubeSub.identity =
        (CubeSub.close true : CubeSub (dim+1) dim) := cube_right_identity _
    refine (congrArg (A.restrict (uniform.fillBox box allowed).value) recovery.symm).trans ?_
    exact ((uniform.fillBox box allowed).agrees _ (.inr (liftedClosedWall box true CubeSub.identity active))).trans
      (boxBoundary_end box true CubeSub.identity active)

private theorem map_box_boundary {D K : Presheaf.{m}} {q : Map D K} {base : Map B K}
    (f : FamilyMap over q base) (box : Box over d) :
    CubeLifting.mapPartial f.value (boxBoundary box) = boxBoundary (f.mapBox box) := by
  apply eq_of_heq
  apply Partial.values_heq rfl
  intro rank sub active other
  rcases active with cap | wall
  · change f.value.apply ((boxBoundary box).value sub (.inl cap)) =
      (boxBoundary (f.mapBox box)).value sub (.inl cap)
    rw [boxBoundary_cap box sub cap, boxBoundary_cap (f.mapBox box) sub cap]
    exact (f.value.natural box.cap (exteriorMap sub)).symm
  · change f.value.apply ((boxBoundary box).value sub (.inr wall)) =
      (boxBoundary (f.mapBox box)).value sub (.inr wall)
    rw [boxBoundary_wall box sub wall, boxBoundary_wall (f.mapBox box) sub wall]
    exact (f.value.natural (box.side.value (exteriorMap sub) wall) (FibreAxes.specialize (sub 0))).symm

private theorem same_lift_boundary {D K : Presheaf.{m}} {q : Map D K} {n : Nat} {face : Extent n}
    (uniform : UniformFillers (over := q) Cofibrations.original) (allowed : Cofibrations.original.allows face)
    (point : K.At n) {original changed : Partial D face} (same : original = changed)
    (before : CubeLifting.OnCube q point original) (after : CubeLifting.OnCube q point changed) :
    (uniform.lifts face allowed point original before).value =
      (uniform.lifts face allowed point changed after).value := by
  cases same
  rfl

/-- Preserving all selected uniform lifts preserves the Kan operation
    defined from their actual lower and lateral boundary. -/
theorem kan_preserves_of_lifts {D K : Presheaf.{m}} {q : Map D K} {base : Map B K}
    (f : FamilyMap over q base) (before : UniformFillers (over := over) Cofibrations.original)
    (after : UniformFillers (over := q) Cofibrations.original)
    (respects : ∀ {n : Nat} {face : Extent n} (allowed : Cofibrations.original.allows face)
      (point : B.At n) (wall : Partial A face) (atSource : CubeLifting.OnCube over point wall)
      (atTarget : CubeLifting.OnCube q (base.apply point) (CubeLifting.mapPartial f.value wall)),
      f.value.apply (before.lifts face allowed point wall atSource).value =
        (after.lifts face allowed (base.apply point) (CubeLifting.mapPartial f.value wall) atTarget).value) :
    f.Preserves before.kan after.kan := by
  intro n box allowed
  let target := f.mapBox box
  have boundary := map_box_boundary f box
  have fits : CubeLifting.OnCube q (base.apply box.parameter) (CubeLifting.mapPartial f.value (boxBoundary box)) :=
    boundary.symm ▸ boxOver target
  have chosen :=
    (respects (boxFace_allowed box allowed) box.parameter (boxBoundary box) (boxOver box) fits).trans
      (same_lift_boundary after (boxFace_allowed box allowed) (base.apply box.parameter) boundary fits (boxOver target))
  exact ((f.value.natural (before.fillBox box allowed).value (CubeSub.close true)).symm).trans
    (congrArg (fun value => D.restrict value (CubeSub.close true)) chosen)

private theorem mapPartial_pull {Y : Presheaf.{m}} (f : Map A Y)
    {face : Extent d} (boundary : Partial A face) (change : CubeSub d e) :
    (CubeLifting.mapPartial f boundary).pull change = CubeLifting.mapPartial f (boundary.pull change) :=
  eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)

def identity (A : Presheaf.{m}) (cof : Cofibrations) :
    UniformFillers (over := Map.identityMap A) cof where
  lifts := CubeLifting.identity A cof
  natural _ _ _ _ _ _ := rfl

def pullback (uniform : UniformFillers (over := over) cof) {New : Presheaf.{m}}
    (change : Map New B) : UniformFillers (over := over.pullbackProjection change) cof where
  lifts := CubeLifting.pullback uniform.lifts change
  natural := by
    intro d e face allowed base boundary overCube move nextOver
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let forget := over.pullbackForget change
      have baseEq := change.natural base move
      exact uniform.naturalOf move baseEq rfl (heq_of_eq (mapPartial_pull forget boundary move))
        allowed (cof.pull allowed move)
        (fun next visible => (boundary.value next visible).property.trans
          ((congrArg change.apply (overCube next visible)).trans (change.natural base next).symm))
        (fun next visible => ((boundary.pull move).value next visible).property.trans
          ((congrArg change.apply (nextOver next visible)).trans (change.natural (New.restrict base move) next).symm))

def compose {D : Presheaf.{m}} {next : Map B D} (first : UniformFillers (over := over) cof)
    (second : UniformFillers (over := next) cof) : UniformFillers (over := over.thenMap next) cof where
  lifts := CubeLifting.compose first.lifts second.lifts
  natural := by
    intro d e face allowed base boundary overCube move nextOver
    let top := second.lifts face allowed base (CubeLifting.mapPartial over boundary) overCube
    let restrictedTop := second.lifts (face.pull move) (cof.pull allowed move) (D.restrict base move)
      (CubeLifting.mapPartial over (boundary.pull move)) nextOver
    have upperEq : B.restrict top.value move = restrictedTop.value :=
      second.naturalOf move rfl rfl (heq_of_eq (mapPartial_pull over boundary move))
        allowed (cof.pull allowed move) overCube nextOver
    exact first.naturalOf move upperEq rfl HEq.rfl allowed (cof.pull allowed move)
      (fun sub visible => (top.agrees sub visible).symm)
      (fun sub visible => (restrictedTop.agrees sub visible).symm)

section Retracts

variable {C D : Presheaf.{m}} {larger : Map C D}

/-- An arrow-category retract records both commuting cubical squares. -/
structure ArrowRetract (small : Map A B) (larger : Map C D) where
  intoDomain : Map A C
  backDomain : Map C A
  intoBase : Map B D
  backBase : Map D B
  intoSquare : ∀ {d} (cube : A.At d), larger.apply (intoDomain.apply cube) = intoBase.apply (small.apply cube)
  backSquare : ∀ {d} (cube : C.At d), small.apply (backDomain.apply cube) = backBase.apply (larger.apply cube)
  domainCancel : ∀ {d} (cube : A.At d), backDomain.apply (intoDomain.apply cube) = cube
  baseCancel : ∀ {d} (cube : B.At d), backBase.apply (intoBase.apply cube) = cube

private theorem ArrowRetract.problem (retract : ArrowRetract over larger)
    {face : Extent d} {base : B.At d} {boundary : Partial A face}
    (input : CubeLifting.OnCube over base boundary) :
    CubeLifting.OnCube larger (retract.intoBase.apply base) (CubeLifting.mapPartial retract.intoDomain boundary) :=
  fun move visible => (retract.intoSquare (boundary.value move visible)).trans
    ((congrArg retract.intoBase.apply (input move visible)).trans (retract.intoBase.natural base move).symm)

/-- Retracting the actual cubical lifting problem preserves uniformity. -/
def retract (retract : ArrowRetract over larger) (uniform : UniformFillers (over := larger) cof) :
    UniformFillers (over := over) cof where
  lifts face allowed base boundary input := by
    let filled := uniform.lifts face allowed (retract.intoBase.apply base)
      (CubeLifting.mapPartial retract.intoDomain boundary) (retract.problem input)
    refine ⟨retract.backDomain.apply filled.value, ?_, ?_⟩
    · exact (retract.backSquare filled.value).trans
        ((congrArg retract.backBase.apply filled.over).trans (retract.baseCancel base))
    · intro e move visible
      exact (retract.backDomain.natural filled.value move).trans
        ((congrArg retract.backDomain.apply (filled.agrees move visible)).trans
          (retract.domainCancel (boundary.value move visible)))
  natural allowed base boundary input move nextInput := by
    rw [retract.backDomain.natural]
    exact congrArg retract.backDomain.apply
      (uniform.naturalOf move (retract.intoBase.natural base move) rfl
        (heq_of_eq (mapPartial_pull retract.intoDomain boundary move))
        allowed (cof.pull allowed move) (retract.problem input) (retract.problem nextInput))

end Retracts

end UniformFillers

/-- The two descriptions have the same existence content. The forward
condition makes explicit what must be added to the bare roof lifting test. -/
theorem uniformFillers_iff_contractedKan :
    Nonempty (UniformFillers (over := over) Cofibrations.original) ↔
      Nonempty (Kan Cofibrations.original over × ContractedFibres over) :=
  ⟨fun ⟨uniform⟩ => ⟨uniform.kan, uniform.contractedFibres⟩,
    fun ⟨kan, contraction⟩ => ⟨contraction.toUniformFillers kan⟩⟩

end Carriers

section ExtendHomotopyFibres

variable {Context : Presheaf.{w}} {support : Face Context} (data : Data.{w,m} Context support)
  {cof : Cofibrations}
  (covered : ∀ {d} (base : data.Base.At d), support.holds (data.baseOver.apply base))
  (extension : Data.FibreExtension (data := data) (cof := cof))
  {d : Nat} {extent : Extent d}
  (base : data.Base.At d) (boundary : Partial data.Part extent)
  (liesOver : CubeLifting.OnCube data.forward base boundary)

private def constantPathWall : Wall data.Base extent where
  value move _ := data.Base.restrict (data.Base.restrict base move) CubeSub.weaken
  natural move next _ _ := (restrict_weaken_lift data.Base (data.Base.restrict base move) next).trans
    (congrArg (fun point => data.Base.restrict point CubeSub.weaken) (data.Base.compose base move next))
  congruent same _ _ := congrArg (fun point => data.Base.restrict point CubeSub.weaken) (data.Base.congruent base same)

private def homotopyBoundary : Data.FibreBoundary (data := data) base extent where
  piece := boundary
  path := constantPathWall data base
  pathAt move _ := by
    change data.baseOver.apply (data.Base.restrict (data.Base.restrict base move) CubeSub.weaken) = _
    rw [← data.baseOver.natural, ← data.baseOver.natural, Context.compose]
  lower move _ := restrict_weaken_close data.Base (data.Base.restrict base move) false
  upper move visible :=
    (restrict_weaken_close data.Base (data.Base.restrict base move) true).trans (liesOver move visible).symm

private theorem homotopyBoundary_pull {e : Nat} (move : CubeSub d e)
    (restricted : CubeLifting.OnCube data.forward (data.Base.restrict base move) (boundary.pull move)) :
    HEq ((homotopyBoundary data base boundary liesOver).pull move)
      (homotopyBoundary data (data.Base.restrict base move) (boundary.pull move) restricted) := by
  apply Data.FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intro f next old new
    exact congrArg (fun point => data.Base.restrict point CubeSub.weaken) (data.Base.compose base move next).symm

variable (allowed : cof.allows extent)

private def reversedExtensionBox : Box data.forward d := by
  let chosen := extension.extend base extent (covered base) allowed (homotopyBoundary data base boundary liesOver)
  refine ⟨data.Base.restrict chosen.path (reverseLineSub d), extent, chosen.piece, boundary.constantWall, ?_, ?_, ?_⟩
  · exact chosen.upper.symm.trans (restrict_reverseLine_close data.Base chosen.path false).symm
  · intro e move visible
    change data.forward.apply (data.Part.restrict (boundary.value move visible) CubeSub.weaken) = _
    rw [← data.forward.natural, liesOver move visible, restrict_reverseLine_lift,
      extension.pathBoundary base extent (covered base) allowed (homotopyBoundary data base boundary liesOver) move visible]
    change _ = data.Base.restrict (data.Base.restrict (data.Base.restrict base move) CubeSub.weaken) (reverseLineSub e)
    rw [data.Base.compose (data.Base.restrict base move) CubeSub.weaken (reverseLineSub e), reverseLine_weaken]
  · intro e move visible
    exact (restrict_weaken_close data.Part (boundary.value move visible) false).trans
      (extension.pieceBoundary base extent (covered base) allowed
        (homotopyBoundary data base boundary liesOver) move visible).symm

private theorem reversedExtensionBox_upper :
    (reversedExtensionBox data covered extension base boundary liesOver allowed).upper = base := by
  let chosen := extension.extend base extent (covered base) allowed (homotopyBoundary data base boundary liesOver)
  exact (restrict_reverseLine_close data.Base chosen.path true).trans chosen.lower

private theorem reversedExtensionBox_pull {e : Nat} (move : CubeSub d e)
    (restricted : CubeLifting.OnCube data.forward (data.Base.restrict base move) (boundary.pull move)) :
    (reversedExtensionBox data covered extension base boundary liesOver allowed).pull move =
      reversedExtensionBox data covered extension (data.Base.restrict base move) (boundary.pull move)
        restricted (cof.pull allowed move) := by
  let previous := homotopyBoundary data base boundary liesOver
  let next := homotopyBoundary data (data.Base.restrict base move) (boundary.pull move) restricted
  let chosen := extension.extend base extent (covered base) allowed previous
  let new := extension.extend (data.Base.restrict base move) (extent.pull move)
    (covered (data.Base.restrict base move)) (cof.pull allowed move) next
  have pulled := homotopyBoundary_pull data base boundary liesOver move restricted
  apply Box.ext_components
  · change data.Base.restrict (data.Base.restrict chosen.path (reverseLineSub d)) move.lift =
      data.Base.restrict new.path (reverseLineSub e)
    rw [restrict_reverseLine_lift]
    exact congrArg (fun path => data.Base.restrict path (reverseLineSub e))
      ((extension.pathNatural base extent (covered base) allowed previous move (covered _)).trans
        (extension.path_congr rfl rfl pulled (covered _) (covered _) (cof.pull allowed move) (cof.pull allowed move)))
  · rfl
  · exact (extension.pieceNatural base extent (covered base) allowed previous move (covered _)).trans
      (extension.piece_congr rfl rfl pulled (covered _) (covered _) (cof.pull allowed move) (cof.pull allowed move))
  · intros
    rfl

/-- A uniform Kan map with CCHM extension of its actual homotopy
fibres has uniform face lifts. Extend the prescribed pieces with
constant paths and transport backwards along the extended path,
keeping all prescribed pieces fixed on the old face. -/
def uniformFillersOfHomotopyFibreExtension (kan : Kan cof data.forward) :
    UniformFillers (over := data.forward) cof where
  lifts extent allowed base boundary liesOver := by
    let box := reversedExtensionBox data covered extension base boundary liesOver allowed
    refine ⟨kan.compose box allowed, (kan.atUpper box allowed).trans
      (reversedExtensionBox_upper data covered extension base boundary liesOver allowed), ?_⟩
    intro e move visible
    exact (kan.onSide box allowed move visible).trans
      (restrict_weaken_close data.Part (boundary.value move visible) true)
  natural allowed base boundary liesOver move restricted := by
    let box := reversedExtensionBox data covered extension base boundary liesOver allowed
    exact (kan.natural box allowed move).trans
      (kan.compose_equal (reversedExtensionBox_pull data covered extension base boundary liesOver allowed move restricted) _ _)

end ExtendHomotopyFibres

section StrictRoofs

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J} {cof : Cofibrations}
  (left : DiagramMap X Y)

/-- This is the carrier criterion; every witness uses the actual
relative Kan operation of the component map. -/
def ContractedKan := ∀ sort : J.Obj,
  Kan cof (left.component sort) × ContractedFibres (left.component sort)

def ContractedKan.leftLeg (witness : ContractedKan (cof := cof) left) : LeftLeg cof left :=
  fun sort => ((witness sort).2.toUniformFillers (witness sort).1).lifts

theorem contractedKan_leftLeg (witness : Nonempty (ContractedKan (cof := cof) left)) :
    Nonempty (LeftLeg cof left) :=
  witness.elim fun data => ⟨ContractedKan.leftLeg left data⟩

/-- Naturality of the extensions is a condition only on the chosen
carrier witnesses. Strict arrows continue to preserve the actual rows. -/
def UniformLeg (cof : Cofibrations) := ∀ sort : J.Obj,
  UniformFillers (over := left.component sort) cof

def ContractedKan.uniform (witness : ContractedKan (cof := cof) left) : UniformLeg left cof :=
  fun sort => ((witness sort).2.toUniformFillers (witness sort).1)

def UniformLeg.contractedKan (witness : UniformLeg left Cofibrations.original) :
    ContractedKan (cof := Cofibrations.original) left :=
  fun sort => ⟨(witness sort).kan, (witness sort).contractedFibres⟩

theorem uniformLeg_iff_contractedKan :
    Nonempty (UniformLeg left Cofibrations.original) ↔
      Nonempty (ContractedKan (cof := Cofibrations.original) left) :=
  ⟨fun ⟨uniform⟩ => ⟨UniformLeg.contractedKan left uniform⟩,
    fun ⟨fibres⟩ => ⟨ContractedKan.uniform left fibres⟩⟩

namespace UniformLeg

def identity (X : Diagram.{m,m,m} J) (cof : Cofibrations) :
    UniformLeg (CoverModels.identity X) cof :=
  fun sort => UniformFillers.identity (X.carrier sort) cof

def compose {Z : Diagram.{m,m,m} J} {next : DiagramMap Y Z}
    (first : UniformLeg left cof) (second : UniformLeg next cof) :
    UniformLeg (composeMap left next) cof :=
  fun sort => (first sort).compose (second sort)

def pullback {New : Diagram.{m,m,m} J} (uniform : UniformLeg left cof) (change : DiagramMap New Y) :
    UniformLeg (DiagramPullback.left change left) cof :=
  fun sort => (uniform sort).pullback (change.component sort)

end UniformLeg

end StrictRoofs

section RelativeMatching

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J}
  (f : DiagramMap X Y) {index sort : J.Obj} (projection : J.Hom sort index)

/-- The actual relative matching arrow for one structural index.
The target retains both an old-index value and a new total value. -/
def relativeMatching :
    Map (X.carrier sort) ((f.component index).pullback (Y.arrow projection)) where
  apply point := ⟨((f.component sort).apply point,(X.arrow projection).apply point),
    (f.commutes projection point).symm⟩
  natural point change := Subtype.ext (Prod.ext ((f.component sort).natural point change)
    ((X.arrow projection).natural point change))

theorem relativeMatching_factor :
    (relativeMatching f projection).thenMap ((f.component index).pullbackProjection (Y.arrow projection)) =
      f.component sort := Map.equal_of_apply_eq fun {_} _ => rfl

/-- Given a fibration with contracted strict fibres at the matching
arrow and its earlier index, the resulting total arrow has uniform lifts. -/
def relativeMatching_uniform
    (matching : UniformFillers (over := relativeMatching f projection) Cofibrations.original)
    (earlier : UniformFillers (over := f.component index) Cofibrations.original) :
    UniformFillers (over := f.component sort) Cofibrations.original :=
  relativeMatching_factor f projection ▸ matching.compose (earlier.pullback (Y.arrow projection))

variable (Base : J.Obj → Prop) (Earlier : J.Obj → Type m) (predecessor : ∀ sort, Earlier sort → J.Obj)
  (arrow : ∀ sort (which : Earlier sort), J.Hom sort (predecessor sort which))

/-- The choices governing this recursion are fixed on sort names.
A base sort supplies its own uniform fillers, and a dependent sort
supplies the fillers for its chosen relative matching arrow. -/
inductive OneIndexSchedule : J.Obj → Type m
  | base (sort : J.Obj) : Base sort → OneIndexSchedule sort
  | dependent (sort : J.Obj) (which : Earlier sort) :
      OneIndexSchedule (predecessor sort which) → OneIndexSchedule sort

def OneIndexSchedule.fill
    (base : ∀ sort, Base sort → UniformFillers (over := f.component sort) Cofibrations.original)
    (matching : ∀ sort (which : Earlier sort),
      UniformFillers (over := relativeMatching f (arrow sort which)) Cofibrations.original) :
    ∀ {sort}, OneIndexSchedule Base Earlier predecessor sort →
      UniformFillers (over := f.component sort) Cofibrations.original
  | _, .base sort atBase => base sort atBase
  | _, .dependent sort which previous =>
    relativeMatching_uniform f (arrow sort which) (matching sort which)
      (OneIndexSchedule.fill base matching previous)

end RelativeMatching

section RoofComposition

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor)
open RoofFillerIndependence (BareRoof)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "Faces" => Cofibrations.original

set_option hygiene false in
local notation "Bare(" a "," b ")" => BareRoof covers Faces a b

variable {source middle target : Models}

/-- The full subcategory of actual printed roofs with coherent
left-leg extensions, retaining the unmodified original row triangles. -/
def UniformRoof (source target : Models) :=
  {roof : Bare(source,target) // Nonempty (UniformLeg roof.left.carrier Faces)}

theorem uniformRoof_iff_contractedKan (roof : Bare(source,target)) :
    Nonempty (UniformLeg roof.left.carrier Faces) ↔ Nonempty (ContractedKan (cof := Faces) roof.left.carrier) :=
  uniformLeg_iff_contractedKan roof.left.carrier

def UniformRoof.graph (arrow : Strict covers source target) : UniformRoof covers source target :=
  ⟨RoofFillerIndependence.bareGraph covers Faces arrow, ⟨UniformLeg.identity source.carrier Faces⟩⟩

def UniformRoof.compose (first : UniformRoof covers source middle) (next : UniformRoof covers middle target) :
    UniformRoof covers source target := by
  refine ⟨RoofFillerIndependence.composeBare covers Faces first.val next.val, ?_⟩
  obtain ⟨firstLeg⟩ := first.property
  obtain ⟨nextLeg⟩ := next.property
  exact ⟨UniformLeg.compose _ (UniformLeg.pullback next.val.left.carrier nextLeg first.val.right.carrier) firstLeg⟩

theorem UniformRoof.compose_exact (first : UniformRoof covers source middle) (next : UniformRoof covers middle target) :
    (UniformRoof.compose covers first next).val = RoofFillerIndependence.composeBare covers Faces first.val next.val :=
  rfl

def uniformRoofCategory (source target : Models) : SortCategory.{m+1,m} where
  Obj := UniformRoof covers source target
  Hom first next := (BareRoof.category covers Faces source target).Hom first.val next.val
  id roof := (BareRoof.category covers Faces source target).id roof.val
  thenDo left next := (BareRoof.category covers Faces source target).thenDo left next
  id_then := (BareRoof.category covers Faces source target).id_then
  then_id := (BareRoof.category covers Faces source target).then_id
  assoc := (BareRoof.category covers Faces source target).assoc

def includeUniform (source target : Models) :
    Functor (uniformRoofCategory covers source target) (BareRoof.category covers Faces source target) where
  obj := Subtype.val
  map move := move
  map_id _ := rfl
  map_comp _ _ := rfl

end RoofComposition

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
