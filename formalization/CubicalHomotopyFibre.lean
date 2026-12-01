import CubicalPresheafPathKan
import CubicalGlueFibreBaseChange
import CubicalIdentityFibreExtension
import CubicalRussellLines

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

/-- A relative cubical homotopy of maps over the same context, in the
    form of an actual line for every generalized source member. -/
structure RelativeMapHomotopy {source target : Presheaf.{u}} {context : Presheaf.{v}}
    (overSource : Map source context) (overTarget : Map target context) where
  line : ∀ {d}, source.At d → target.At (d+1)
  lineAt : ∀ {d} (value : source.At d),
    overTarget.apply (line value) = context.restrict (overSource.apply value) CubeSub.weaken
  natural : ∀ {d e} (value : source.At d) (sub : CubeSub d e),
    target.restrict (line value) sub.lift = line (source.restrict value sub)

namespace RelativeMapHomotopy

variable {source target : Presheaf.{u}} {context : Presheaf.{v}}
variable {overSource : Map source context} {overTarget : Map target context}
variable (hom : RelativeMapHomotopy overSource overTarget)

def atEnd (side : Bool) : FamilyMap overSource overTarget (Map.identityMap context) where
  value :=
    { apply := fun value => target.restrict (hom.line value) (CubeSub.close side)
      natural := fun value sub => (Box.end_restrict (hom.line value) sub side).trans
        (congrArg (fun line => target.restrict line (CubeSub.close side)) (hom.natural value sub)) }
  over value :=
    (overTarget.natural (hom.line value) (CubeSub.close side)).symm.trans
      ((congrArg (fun point => context.restrict point (CubeSub.close side)) (hom.lineAt value)).trans
        (restrict_weaken_close context (overSource.apply value) side))

abbrev fibreData (side : Bool) := Data.fullFibreData (hom.atEnd side)

structure Parameters (overSource : Map source context) (overTarget : Map target context) (d : Nat) where
  member : source.At d
  targetValue : target.At d
  agrees : overSource.apply member = overTarget.apply targetValue
  time : (representable 1).At d

theorem Parameters.eq_fields {left right : Parameters overSource overTarget d}
    (member : left.member = right.member) (targetValue : left.targetValue = right.targetValue)
    (time : left.time = right.time) : left = right := by
  cases left
  cases right
  rw [Parameters.mk.injEq]
  exact ⟨member, targetValue, time⟩

def parameterPresheaf (overSource : Map source context) (overTarget : Map target context) : Presheaf.{u} where
  At := Parameters overSource overTarget
  restrict value sub := ⟨source.restrict value.member sub, target.restrict value.targetValue sub,
    (overSource.natural value.member sub).symm.trans
      ((congrArg (fun point => context.restrict point sub) value.agrees).trans (overTarget.natural value.targetValue sub)),
    (representable 1).restrict value.time sub⟩
  identity value := by
    cases value
    rw [Parameters.mk.injEq]
    exact ⟨source.identity _, target.identity _, (representable 1).identity _⟩
  compose value first next := by
    cases value
    rw [Parameters.mk.injEq]
    exact ⟨source.compose _ _ _, target.compose _ _ _, (representable 1).compose _ _ _⟩
  congruent := by
    intro d e value first next same
    cases value
    rw [Parameters.mk.injEq]
    exact ⟨source.congruent _ same, target.congruent _ same, (representable 1).congruent _ same⟩

abbrev params := parameterPresheaf overSource overTarget

def atTime : Map (parameterPresheaf overSource overTarget) target where
  apply value := Quot.lift
    (fun time => target.restrict (hom.line value.member) (substituteNewest (time 0)))
    (fun _ _ same => target.congruent _ (substituteNewest_equiv (same 0))) value.time
  natural value sub := by
    rcases value with ⟨member, targetValue, agreement, time⟩
    induction time using Quot.ind with
    | mk name =>
      change target.restrict (target.restrict (hom.line member) (substituteNewest (name 0))) sub =
        target.restrict (hom.line (source.restrict member sub)) (substituteNewest ((name 0).subst sub))
      rw [target.compose, substituteNewest_restrict, ← target.compose, hom.natural]

theorem atTime_parameter (value : params (overSource := overSource) (overTarget := overTarget) |>.At d) :
    overTarget.apply (hom.atTime.apply value) = overTarget.apply value.targetValue := by
  rcases value with ⟨member, targetValue, agreement, time⟩
  induction time using Quot.ind with
  | mk name =>
    change overTarget.apply (target.restrict (hom.line member) (substituteNewest (name 0))) =
      overTarget.apply targetValue
    rw [← overTarget.natural, hom.lineAt, context.compose]
    have collapse : CubeSub.weaken.thenDo (substituteNewest (name 0)) = CubeSub.identity := rfl
    rw [collapse, context.identity, agreement]

def pathLine : PathLine (parameterPresheaf overSource overTarget) overTarget where
  line value := context.restrict (overTarget.apply value.targetValue) CubeSub.weaken
  natural value sub :=
    (restrict_weaken_lift context (overTarget.apply value.targetValue) sub).trans
      (congrArg (fun point => context.restrict point CubeSub.weaken) (overTarget.natural value.targetValue sub))
  endpoint side := if side then hom.atTime else ⟨fun p => p.targetValue, fun _ _ => rfl⟩
  endpoint_at side value := by
    cases side
    · exact (restrict_weaken_close context (overTarget.apply value.targetValue) false).symm
    · exact (hom.atTime_parameter value).trans (restrict_weaken_close context (overTarget.apply value.targetValue) true).symm

def timeLine {d : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) :
    (parameterPresheaf overSource overTarget).At (d+1) :=
  ⟨source.restrict member CubeSub.weaken, target.restrict base CubeSub.weaken,
    (overSource.natural _ _).symm.trans
      ((congrArg (fun value => context.restrict value CubeSub.weaken) same).trans (overTarget.natural _ _)),
    Quot.mk _ (fun _ => .literal 0 true)⟩

def endParameter {d : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (side : Bool) :
    (parameterPresheaf overSource overTarget).At d :=
  ⟨member, base, same, Quot.mk _ (fun _ => if side then .top else .bottom)⟩

theorem timeLine_end {d : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (side : Bool) :
    (parameterPresheaf overSource overTarget).restrict (timeLine member base same) (CubeSub.close side) =
      endParameter member base same side := by
  apply Parameters.eq_fields (restrict_weaken_close source member side)
    (restrict_weaken_close target base side)
  cases side <;> rfl

theorem timeLine_natural {d e : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (sub : CubeSub d e)
    (moved : overSource.apply (source.restrict member sub) = overTarget.apply (target.restrict base sub)) :
    (parameterPresheaf overSource overTarget).restrict (timeLine member base same) sub.lift =
      timeLine (source.restrict member sub) (target.restrict base sub) moved := by
  exact Parameters.eq_fields (restrict_weaken_lift source member sub)
    (restrict_weaken_lift target base sub) rfl

theorem endParameter_natural {d e : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (side : Bool) (sub : CubeSub d e)
    (moved : overSource.apply (source.restrict member sub) = overTarget.apply (target.restrict base sub)) :
    (parameterPresheaf overSource overTarget).restrict (endParameter member base same side) sub =
      endParameter (source.restrict member sub) (target.restrict base sub) moved side := by
  apply Parameters.eq_fields
  · rfl
  · rfl
  · cases side <;> rfl

theorem atTime_end {d : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (side : Bool) :
    hom.atTime.apply (endParameter member base same side) = (hom.atEnd side).value.apply member := by
  cases side <;> rfl

private abbrev total := hom.pathLine.displayed.total

private def endpointPath {d : Nat} (member : source.At d) (base : target.At d)
    (same : overSource.apply member = overTarget.apply base) (side : Bool)
    (path : target.At (d+1))
    (atLine : overTarget.apply path = context.restrict (overTarget.apply base) CubeSub.weaken)
    (lower : target.restrict path (CubeSub.close false) = base)
    (upper : target.restrict path (CubeSub.close true) = (hom.atEnd side).value.apply member) :
    hom.total.At d :=
  ⟨endParameter member base same side,
    ⟨path, atLine, fun edge => by
      cases edge
      · exact lower
      · exact upper.trans (hom.atTime_end member base same side).symm⟩⟩

private theorem total_eq {d : Nat} {first next : hom.total.At d}
    (parameters : first.1 = next.1) (paths : first.2.value = next.2.value) : first = next :=
  Sigma.ext parameters (PathLine.Member.heq_value parameters paths)

private theorem endParameter_at {d : Nat} (side : Bool) {member : source.At d} {base : target.At d}
    {same : overSource.apply member = overTarget.apply base} {value : hom.total.At d}
    (atEnd : value.1 = endParameter member base same side) :
    overTarget.apply value.2.value = context.restrict (overTarget.apply base) CubeSub.weaken :=
  value.2.atLine.trans (congrArg hom.pathLine.line atEnd)

private theorem lower_at {d : Nat} (side : Bool) {member : source.At d} {base : target.At d}
    {same : overSource.apply member = overTarget.apply base} {value : hom.total.At d}
    (atEnd : value.1 = endParameter member base same side) :
    target.restrict value.2.value (CubeSub.close false) = base :=
  (value.2.endpoint false).trans (congrArg (hom.pathLine.endpoint false).apply atEnd)

private theorem upper_at {d : Nat} (side : Bool) {member : source.At d} {base : target.At d}
    {same : overSource.apply member = overTarget.apply base} {value : hom.total.At d}
    (atEnd : value.1 = endParameter member base same side) :
    target.restrict value.2.value (CubeSub.close true) = (hom.atEnd side).value.apply member :=
  (value.2.endpoint true).trans ((congrArg (hom.pathLine.endpoint true).apply atEnd).trans
    (hom.atTime_end member base same side))

section Prescribed

variable {d e f : Nat} {base : target.At d} {extent : Extent d}
variable (given : Data.FibreBoundary (data := hom.fibreData true) base extent)

private theorem sameSite (sub : CubeSub d e) (active : extent.holds sub) :
    overSource.apply (given.piece.value sub active) = overTarget.apply (target.restrict base sub) :=
  (given.pieceAt sub active).trans (overTarget.natural base sub)

private def givenTime (sub : CubeSub d e) (active : extent.holds sub) :
    (parameterPresheaf overSource overTarget).At (e+1) :=
  timeLine (given.piece.value sub active) (target.restrict base sub) (hom.sameSite given sub active)

private def givenPath (sub : CubeSub d e) (active : extent.holds sub) : hom.total.At e :=
  hom.endpointPath (given.piece.value sub active) (target.restrict base sub) (hom.sameSite given sub active)
    true (given.path.value sub active)
    ((given.pathAt sub active).trans
      ((context.compose (overTarget.apply base) sub CubeSub.weaken).symm.trans
        (congrArg (fun parameter => context.restrict parameter CubeSub.weaken) (overTarget.natural base sub))))
    (given.lower sub active) (given.upper sub active)

private theorem givenPath_at (sub : CubeSub d e) (active : extent.holds sub) :
    hom.pathLine.displayed.projection.apply (hom.givenPath given sub active) =
      (parameterPresheaf overSource overTarget).restrict (hom.givenTime given sub active) (CubeSub.close true) :=
  (timeLine_end _ _ _ true).symm

private theorem givenPath_natural (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (later : extent.holds (sub.thenDo next)) :
    hom.total.restrict (hom.givenPath given sub active) next = hom.givenPath given (sub.thenDo next) later := by
  apply hom.total_eq
  · change (parameterPresheaf overSource overTarget).restrict (endParameter _ _ _ true) next =
      endParameter _ _ _ true
    apply Parameters.eq_fields
    · exact given.piece.natural sub next active later
    · exact target.compose base sub next
    · rfl
  · exact given.path.natural sub next active later

private theorem givenTime_natural (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (later : extent.holds (sub.thenDo next)) :
    (parameterPresheaf overSource overTarget).restrict (hom.givenTime given sub active) next.lift =
      hom.givenTime given (sub.thenDo next) later := by
  apply Parameters.eq_fields
  · exact (restrict_weaken_lift source _ next).trans
      (congrArg (fun member => source.restrict member CubeSub.weaken) (given.piece.natural sub next active later))
  · exact (restrict_weaken_lift target _ next).trans
      (congrArg (fun member => target.restrict member CubeSub.weaken) (target.compose base sub next))
  · rfl

private theorem givenPath_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (later : extent.holds next) :
    hom.givenPath given sub active = hom.givenPath given next later :=
  hom.total_eq (Parameters.eq_fields (given.piece.congruent same active later)
    (target.congruent base same) rfl) (given.path.congruent same active later)

private theorem givenTime_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (later : extent.holds next) :
    hom.givenTime given sub active = hom.givenTime given next later :=
  Parameters.eq_fields
    (congrArg (fun member => source.restrict member CubeSub.weaken) (given.piece.congruent same active later))
    (congrArg (fun member => target.restrict member CubeSub.weaken) (target.congruent base same)) rfl

variable (ambient : Kan Cofibrations.original overTarget)

/-- Extend each prescribed upper fibre path backwards along the homotopy. -/
private def backwardSide (sub : CubeSub d e) (active : extent.holds sub) : hom.total.At (e+1) :=
  (hom.pathLine.kan ambient).lineBackwardFill (hom.givenTime given sub active)
    (hom.givenPath given sub active) (hom.givenPath_at given sub active)

private theorem backwardSide_at (sub : CubeSub d e) (active : extent.holds sub) :
    (hom.backwardSide given ambient sub active).1 = hom.givenTime given sub active :=
  (hom.pathLine.kan ambient).lineBackwardFill_at _ _ (hom.givenPath_at given sub active)

private theorem backwardSide_upper (sub : CubeSub d e) (active : extent.holds sub) :
    hom.total.restrict (hom.backwardSide given ambient sub active) (CubeSub.close true) =
      hom.givenPath given sub active :=
  (hom.pathLine.kan ambient).lineBackwardFill_upper _ _ (hom.givenPath_at given sub active)

private theorem backwardSide_natural (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds sub) (later : extent.holds (sub.thenDo next)) :
    hom.total.restrict (hom.backwardSide given ambient sub active) next.lift =
      hom.backwardSide given ambient (sub.thenDo next) later := by
  let capAt : hom.pathLine.displayed.projection.apply (hom.total.restrict (hom.givenPath given sub active) next) =
      (parameterPresheaf overSource overTarget).restrict
        ((parameterPresheaf overSource overTarget).restrict (hom.givenTime given sub active) next.lift)
        (CubeSub.close true) := by
    rw [← hom.pathLine.displayed.projection.natural, hom.givenPath_at, Box.end_restrict]
  refine ((hom.pathLine.kan ambient).lineBackwardFill_natural _ _ (hom.givenPath_at given sub active)
    next capAt).trans ?_
  unfold backwardSide
  congr 1
  · exact hom.givenTime_natural given sub next active later
  · exact hom.givenPath_natural given sub next active later

private theorem backwardSide_congruent {sub next : CubeSub d e} (same : CubeEquivalent sub next)
    (active : extent.holds sub) (later : extent.holds next) :
    hom.backwardSide given ambient sub active = hom.backwardSide given ambient next later := by
  unfold backwardSide
  congr 1
  · exact hom.givenTime_congruent given same active later
  · exact hom.givenPath_congruent given same active later

private theorem backwardSide_pull (sub : CubeSub d e) (next : CubeSub e f)
    (active : extent.holds (sub.thenDo next)) (later : (extent.pull sub).holds next) :
    hom.backwardSide given ambient (sub.thenDo next) active =
      hom.backwardSide (given.pull sub) ambient next later := by
  unfold backwardSide
  congr 1
  · apply Parameters.eq_fields
    · rfl
    · exact congrArg (fun member => target.restrict member CubeSub.weaken) (target.compose base sub next).symm
    · rfl
  · apply hom.total_eq
    · apply Parameters.eq_fields
      · rfl
      · exact (target.compose base sub next).symm
      · rfl
    · rfl

private def backwardCap (sub : CubeSub d e) (active : extent.holds sub) : hom.total.At e :=
  hom.total.restrict (hom.backwardSide given ambient sub active) (CubeSub.close false)

private theorem backwardCap_at (sub : CubeSub d e) (active : extent.holds sub) :
    (hom.backwardCap given ambient sub active).1 =
      endParameter (given.piece.value sub active) (target.restrict base sub)
        (hom.sameSite given sub active) false :=
  (congrArg (fun parameter => (parameterPresheaf overSource overTarget).restrict parameter (CubeSub.close false))
    (hom.backwardSide_at given ambient sub active)).trans (timeLine_end _ _ _ false)

/-- Transport a whole natural partial fibre section over the time line to its lower end,
    keeping its source coordinate and outer face literally unchanged. -/
def backwardBoundary : Data.FibreBoundary (data := hom.fibreData false) base extent where
  piece := given.piece
  path :=
    { value := fun sub active => (hom.backwardCap given ambient sub active).2.value
      natural := fun sub next active later => by
        change (hom.total.restrict (hom.backwardCap given ambient sub active) next).2.value = _
        unfold backwardCap
        rw [Box.end_restrict, hom.backwardSide_natural given ambient sub next active later]
      congruent := fun same active later =>
        congrArg (fun point => (hom.total.restrict point (CubeSub.close false)).2.value)
          (hom.backwardSide_congruent given ambient same active later) }
  pathAt sub active :=
    (hom.endParameter_at false (hom.backwardCap_at given ambient sub active)).trans
      ((congrArg (fun parameter => context.restrict parameter CubeSub.weaken)
        (overTarget.natural base sub).symm).trans (context.compose _ sub CubeSub.weaken))
  lower sub active := hom.lower_at false (hom.backwardCap_at given ambient sub active)
  upper sub active := hom.upper_at false (hom.backwardCap_at given ambient sub active)

theorem backwardBoundary_pull (sub : CubeSub d e) :
    (hom.backwardBoundary given ambient).pull sub = hom.backwardBoundary (given.pull sub) ambient := by
  apply eq_of_heq
  apply Data.FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intro _ next first second
    exact congrArg (fun value => (hom.total.restrict value (CubeSub.close false)).2.value)
      (hom.backwardSide_pull given ambient sub next first second)

end Prescribed

section Extension

variable {d e : Nat} {base : target.At d} {extent : Extent d}
variable (given : Data.FibreBoundary (data := hom.fibreData true) base extent)
variable (ambient : Kan Cofibrations.original overTarget)
variable (allowed : Cofibrations.original.allows extent)
variable (initial : Data.FibreExtension (data := hom.fibreData false) (cof := Cofibrations.original))

private def chooseLower : Data.FibrePoint (data := hom.fibreData false) base :=
  initial.extend base extent True.intro allowed (hom.backwardBoundary given ambient)

private theorem chooseLower_pieceBoundary (sub : CubeSub d e) (active : extent.holds sub) :
    source.restrict (hom.chooseLower given ambient allowed initial).piece sub = given.piece.value sub active :=
  initial.pieceBoundary base extent True.intro allowed (hom.backwardBoundary given ambient) sub active

private def forwardBox : Box hom.pathLine.displayed.projection d := by
  let point := hom.chooseLower given ambient allowed initial
  refine
    { parameter := timeLine point.piece base point.pieceAt
      extent := extent
      cap := hom.endpointPath point.piece base point.pieceAt false point.path point.pathAt point.lower point.upper
      side :=
        { value := hom.backwardSide given ambient
          natural := hom.backwardSide_natural given ambient
          congruent := hom.backwardSide_congruent given ambient }
      capAt := (timeLine_end _ _ _ false).symm
      sideAt := ?_
      lower := ?_ }
  · intro e sub active
    change (hom.backwardSide given ambient sub active).1 = (parameterPresheaf overSource overTarget).restrict _ _
    refine (hom.backwardSide_at given ambient sub active).trans ?_
    symm
    apply Parameters.eq_fields
    · exact (restrict_weaken_lift source point.piece sub).trans
        (congrArg (fun member => source.restrict member CubeSub.weaken)
          (hom.chooseLower_pieceBoundary given ambient allowed initial sub active))
    · exact restrict_weaken_lift target base sub
    · rfl
  · intro e sub active
    change hom.backwardCap given ambient sub active =
      hom.total.restrict (hom.endpointPath point.piece base point.pieceAt false point.path
        point.pathAt point.lower point.upper) sub
    apply hom.total_eq
    · refine (hom.backwardCap_at given ambient sub active).trans ?_
      symm
      apply Parameters.eq_fields
      · exact hom.chooseLower_pieceBoundary given ambient allowed initial sub active
      · rfl
      · rfl
    · exact (initial.pathBoundary base extent True.intro allowed (hom.backwardBoundary given ambient) sub active).symm

private theorem chooseLower_pieceNatural (sub : CubeSub d e) :
    source.restrict (hom.chooseLower given ambient allowed initial).piece sub =
      (hom.chooseLower (given.pull sub) ambient (Cofibrations.original.pull allowed sub) initial).piece := by
  unfold chooseLower
  rw [← hom.backwardBoundary_pull given ambient sub]
  exact initial.pieceNatural base extent True.intro allowed (hom.backwardBoundary given ambient) sub True.intro

private theorem chooseLower_pathNatural (sub : CubeSub d e) :
    target.restrict (hom.chooseLower given ambient allowed initial).path sub.lift =
      (hom.chooseLower (given.pull sub) ambient (Cofibrations.original.pull allowed sub) initial).path := by
  unfold chooseLower
  rw [← hom.backwardBoundary_pull given ambient sub]
  exact initial.pathNatural base extent True.intro allowed (hom.backwardBoundary given ambient) sub True.intro

private theorem forwardBox_pull (sub : CubeSub d e) :
    (hom.forwardBox given ambient allowed initial).pull sub =
      hom.forwardBox (given.pull sub) ambient (Cofibrations.original.pull allowed sub) initial := by
  apply Box.ext_components
  · apply Parameters.eq_fields
    · exact (restrict_weaken_lift source _ sub).trans
        (congrArg (fun member => source.restrict member CubeSub.weaken)
          (hom.chooseLower_pieceNatural given ambient allowed initial sub))
    · exact restrict_weaken_lift target base sub
    · rfl
  · rfl
  · apply hom.total_eq
    · apply Parameters.eq_fields
      · exact hom.chooseLower_pieceNatural given ambient allowed initial sub
      · rfl
      · rfl
    · exact hom.chooseLower_pathNatural given ambient allowed initial sub
  · intro _ next before after
    exact hom.backwardSide_pull given ambient sub next before after

private def selectedPath : hom.total.At d :=
  (hom.pathLine.kan ambient).compose (hom.forwardBox given ambient allowed initial) allowed

private theorem selectedPath_at :
    (hom.selectedPath given ambient allowed initial).1 =
      endParameter (hom.chooseLower given ambient allowed initial).piece base
        (hom.chooseLower given ambient allowed initial).pieceAt true :=
  ((hom.pathLine.kan ambient).atUpper (hom.forwardBox given ambient allowed initial) allowed).trans
    (timeLine_end _ _ _ true)

private def newPoint : Data.FibrePoint (data := hom.fibreData true) base where
  piece := (hom.chooseLower given ambient allowed initial).piece
  path := (hom.selectedPath given ambient allowed initial).2.value
  pathAt := hom.endParameter_at true (hom.selectedPath_at given ambient allowed initial)
  lower := hom.lower_at true (hom.selectedPath_at given ambient allowed initial)
  upper := hom.upper_at true (hom.selectedPath_at given ambient allowed initial)

private theorem newPoint_pathBoundary (sub : CubeSub d e) (active : extent.holds sub) :
    target.restrict (hom.newPoint given ambient allowed initial).path sub.lift = given.path.value sub active := by
  exact congrArg (fun point : hom.total.At e => point.2.value)
    (((hom.pathLine.kan ambient).onSide (hom.forwardBox given ambient allowed initial) allowed sub active).trans
      (hom.backwardSide_upper given ambient sub active))

private theorem newPoint_pathNatural (sub : CubeSub d e) :
    target.restrict (hom.newPoint given ambient allowed initial).path sub.lift =
      (hom.newPoint (given.pull sub) ambient (Cofibrations.original.pull allowed sub) initial).path := by
  have natural : hom.total.restrict (hom.selectedPath given ambient allowed initial) sub =
      hom.selectedPath (given.pull sub) ambient (Cofibrations.original.pull allowed sub) initial := by
    unfold selectedPath
    refine ((hom.pathLine.kan ambient).natural (hom.forwardBox given ambient allowed initial) allowed sub).trans ?_
    congr 1
    exact hom.forwardBox_pull given ambient allowed initial sub
  exact congrArg (fun point : hom.total.At e => point.2.value) natural

end Extension

/-- Relative cubical homotopies transfer natural strong fibre extension.
    The returned member agrees with every prescribed source and path coordinate. -/
def transportedExtension (ambient : Kan Cofibrations.original overTarget)
    (initial : Data.FibreExtension (data := hom.fibreData false) (cof := Cofibrations.original)) :
    Data.FibreExtension (data := hom.fibreData true) (cof := Cofibrations.original) where
  extend _ _ _ allowed given := hom.newPoint given ambient allowed initial
  pieceBoundary _ _ _ allowed given sub active := hom.chooseLower_pieceBoundary given ambient allowed initial sub active
  pathBoundary _ _ _ allowed given sub active := hom.newPoint_pathBoundary given ambient allowed initial sub active
  pieceNatural _ _ _ allowed given sub _ := hom.chooseLower_pieceNatural given ambient allowed initial sub
  pathNatural _ _ _ allowed given sub _ := hom.newPoint_pathNatural given ambient allowed initial sub

/-- Change the names of the two endpoint maps by their pointwise equalities. -/
def transfer
    {start finish : FamilyMap overSource overTarget (Map.identityMap context)}
    (start_eq : ∀ {d} (value : source.At d), (hom.atEnd false).value.apply value = start.value.apply value)
    (finish_eq : ∀ {d} (value : source.At d), (hom.atEnd true).value.apply value = finish.value.apply value)
    (ambient : Kan Cofibrations.original overTarget)
    (initial : Data.FibreExtension (data := Data.fullFibreData start) (cof := Cofibrations.original)) :
    Data.FibreExtension (data := Data.fullFibreData finish) (cof := Cofibrations.original) := by
  have startMap := FamilyMap.equal_of_value_eq start_eq
  have finishMap := FamilyMap.equal_of_value_eq finish_eq
  rw [← finishMap]
  apply hom.transportedExtension ambient
  change Data.FibreExtension (data := Data.fullFibreData (hom.atEnd false)) (cof := Cofibrations.original)
  rw [startMap]
  exact initial

/-- The same relative homotopy with its time coordinate negated. -/
def reverse : RelativeMapHomotopy overSource overTarget where
  line {d} value := target.restrict (hom.line value) (reverseLineSub d)
  lineAt value := by
    rw [← overTarget.natural, hom.lineAt, context.compose]
    rfl
  natural value sub :=
    (restrict_reverseLine_lift target (hom.line value) sub).trans
      (congrArg (fun line => target.restrict line (reverseLineSub _)) (hom.natural value sub))

theorem reverse_end {d : Nat} (value : source.At d) (side : Bool) :
    (hom.reverse.atEnd side).value.apply value = (hom.atEnd (!side)).value.apply value :=
  restrict_reverseLine_close target (hom.line value) side

/-- Existence of exact natural relative fibre extension is invariant under homotopy. -/
theorem extension_iff (ambient : Kan Cofibrations.original overTarget) :
    Nonempty (Data.FibreExtension (data := hom.fibreData false) (cof := Cofibrations.original)) ↔
    Nonempty (Data.FibreExtension (data := hom.fibreData true) (cof := Cofibrations.original)) :=
  ⟨fun ⟨initial⟩ => ⟨hom.transportedExtension ambient initial⟩,
    fun ⟨initial⟩ => ⟨hom.reverse.transfer (fun value => hom.reverse_end value false)
      (fun value => hom.reverse_end value true) ambient initial⟩⟩

end RelativeMapHomotopy

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)

/-- The chosen transport in a constant family is relatively homotopic to
    the identity, with no regularity equation for the Kan operation. -/
def constantTransportHomotopy : RelativeMapHomotopy over over where
  line value := kan.lineForwardFill (context.restrict (over.apply value) CubeSub.weaken)
    value (restrict_weaken_close context (over.apply value) false).symm
  lineAt value := kan.lineForwardFill_at _ value _
  natural value sub := by
    let parameter := context.restrict (over.apply value) CubeSub.weaken
    have named := (restrict_weaken_lift context (over.apply value) sub).trans
      (congrArg (fun point => context.restrict point CubeSub.weaken) (over.natural value sub))
    have lower : over.apply value = context.restrict parameter (CubeSub.close false) :=
      (restrict_weaken_close context (over.apply value) false).symm
    have nextLower : over.apply (family.restrict value sub) =
        context.restrict (context.restrict parameter sub.lift) (CubeSub.close false) :=
      (over.natural value sub).symm.trans
        ((congrArg (fun point => context.restrict point sub) lower).trans
          (Box.end_restrict parameter sub false))
    exact (kan.lineForwardFill_natural parameter value lower sub nextLower).trans
      (kan.lineForwardFill_congr named (family.restrict value sub) nextLower _)

theorem constantTransportHomotopy_start {d : Nat} (value : family.At d) :
    (kan.constantTransportHomotopy.atEnd false).value.apply value = value :=
  kan.lineForwardFill_lower _ _ _

theorem constantTransportHomotopy_finish {d : Nat} (value : family.At d) :
    (kan.constantTransportHomotopy.atEnd true).value.apply value =
      kan.lineForward (context.restrict (over.apply value) CubeSub.weaken)
        value (restrict_weaken_close context (over.apply value) false).symm :=
  kan.lineForwardFill_upper _ _ _

end Kan

end NatCubical.Glue.Sections
