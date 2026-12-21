import CubicalSignatureMixedChoiceInitiality
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureMixedFramePullbacks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureLexicalTypeClosure (Value)
open SignatureMixedParametricInitiality (Frame)
open SignatureMemberChartDescent (DegreewiseSurjective ConstantOnFibers descendMap descendMap_reads precompose_injective)
open ConstructorIdentityIntegration (NamedLine)
open BoundSides (CubeSub)

universe u v m w

noncomputable section

section Presheaf

variable {L R T X : Context.{u}} (left : Map L T) (right : Map R T)

/-- Pair maps into the literal cubical pullback, imposing equality at
    every generalized point and hence along all restrictions. -/
def pairMap (first : Map X L) (last : Map X R)
    (square : first.thenMap left = last.thenMap right) : Map X (right.pullback left) where
  apply point := ⟨⟨first.apply point, last.apply point⟩, (congrArg (fun name => name.apply point) square).symm⟩
  natural point sub := Subtype.ext (Prod.ext (first.natural point sub) (last.natural point sub))

theorem pullback_map_ext {first last : Map X (right.pullback left)}
    (firstSide : first.thenMap (right.pullbackProjection left) = last.thenMap (right.pullbackProjection left))
    (lastSide : first.thenMap (right.pullbackForget left) = last.thenMap (right.pullbackForget left)) : first = last :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (congrArg (fun name => name.apply point) firstSide)
    (congrArg (fun name => name.apply point) lastSide))

theorem projection_cover (cover : DegreewiseSurjective right) : DegreewiseSurjective (right.pullbackProjection left) := by
  intro degree point
  obtain ⟨over, equal⟩ := cover degree (left.apply point)
  exact ⟨⟨⟨point, over⟩, equal⟩, rfl⟩

theorem forget_cover (cover : DegreewiseSurjective left) : DegreewiseSurjective (right.pullbackForget left) := by
  intro degree point
  obtain ⟨over, equal⟩ := cover degree (right.apply point)
  exact ⟨⟨⟨over, point⟩, equal.symm⟩, rfl⟩

end Presheaf

section Frames

variable {finish : Scope.{u}} {left right common : Frame finish}
  (first : Frame.Arrow left common) (last : Frame.Arrow right common)

set_option hygiene false in
local notation "Left" => last.map.pullbackProjection first.map
set_option hygiene false in
local notation "Right" => last.map.pullbackForget first.map

/-- The actual pullback context inherits its lexical scope by
    weakening the left scope along its literal pullback projection.
    Frame arrows compare the total chart maps. -/
def pullback : Frame finish :=
  ⟨⟨left.scope.base, last.map.pullback first.map, (Left).thenMap left.scope.parameters,
    left.scope.locals.map (Value.weaken (Left))⟩, (Left).thenMap left.chart⟩

def leftArrow : Frame.Arrow (pullback first last) left := ⟨Left, rfl⟩

def rightArrow : Frame.Arrow (pullback first last) right where
  map := Right
  same := by
    apply Map.equal_of_apply_eq
    intro degree point
    exact ((congrArg (fun name => name.apply point.val.2) last.same).symm.trans
      (congrArg common.chart.apply point.property)).trans (congrArg (fun name => name.apply point.val.1) first.same)

theorem commutes : Frame.thenMap (leftArrow first last) first = Frame.thenMap (rightArrow first last) last :=
  Frame.Arrow.ext (Map.equal_of_apply_eq fun point => point.property.symm)

structure Cone (probe : Frame finish) where
  leftArrow : Frame.Arrow probe left
  rightArrow : Frame.Arrow probe right
  commutes : Frame.thenMap leftArrow first = Frame.thenMap rightArrow last

variable {probe : Frame finish}

def glue (cone : Cone first last probe) : Frame.Arrow probe (pullback first last) :=
  ⟨pairMap first.map last.map cone.leftArrow.map cone.rightArrow.map (congrArg Frame.Arrow.map cone.commutes), cone.leftArrow.same⟩

theorem glue_left (cone : Cone first last probe) :
    Frame.thenMap (glue first last cone) (leftArrow first last) = cone.leftArrow :=
  Frame.Arrow.ext rfl

theorem glue_right (cone : Cone first last probe) :
    Frame.thenMap (glue first last cone) (rightArrow first last) = cone.rightArrow :=
  Frame.Arrow.ext rfl

theorem glue_unique (cone : Cone first last probe) (other : Frame.Arrow probe (pullback first last))
    (asLeft : Frame.thenMap other (leftArrow first last) = cone.leftArrow)
    (asRight : Frame.thenMap other (rightArrow first last) = cone.rightArrow) : other = glue first last cone :=
  Frame.Arrow.ext (pullback_map_ext _ _ (congrArg Frame.Arrow.map asLeft) (congrArg Frame.Arrow.map asRight))

def restrict (arrow : Frame.Arrow probe (pullback first last)) : Cone first last probe where
  leftArrow := Frame.thenMap arrow (leftArrow first last)
  rightArrow := Frame.thenMap arrow (rightArrow first last)
  commutes := Frame.Arrow.ext (Map.equal_of_apply_eq fun point => (arrow.map.apply point).property.symm)

theorem glue_restrict (arrow : Frame.Arrow probe (pullback first last)) :
    glue first last (restrict first last arrow) = arrow :=
  (glue_unique first last _ arrow rfl rfl).symm

theorem restrict_glue (cone : Cone first last probe) : restrict first last (glue first last cone) = cone := by
  cases cone
  rfl

theorem left_cover (cover : DegreewiseSurjective last.map) : DegreewiseSurjective (leftArrow first last).map :=
  projection_cover first.map last.map cover

theorem right_cover (cover : DegreewiseSurjective first.map) : DegreewiseSurjective (rightArrow first last).map :=
  forget_cover first.map last.map cover

end Frames

section Lines

variable {L R T X : Context.{u}} (left : Map L T) (right : Map R T)

private theorem line_ext {P Q : Context.{u}} {one two : NamedLine P Q}
    (whole : @one.value = @two.value) (ends : one.endpoint = two.endpoint) : one = two := by
  cases one
  cases two
  cases whole
  cases ends
  rfl

def constantLine (name : Map X T) : NamedLine X T where
  value point := T.restrict (name.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift T (name.apply point) sub).trans
    (congrArg (fun base => T.restrict base CubeSub.weaken) (name.natural point sub))
  endpoint _ := name
  end_at point side := restrict_weaken_close T (name.apply point) side

/-- Pair complete named lines with a common image, without repicking
    any intermediate cube or either of their signed endpoints. -/
def pairLine (first : NamedLine X L) (last : NamedLine X R) (square : first.map left = last.map right) :
    NamedLine X (right.pullback left) where
  value point := ⟨⟨first.value point, last.value point⟩,
    (congrArg (fun line => line.value point) square).symm⟩
  natural point sub := Subtype.ext (Prod.ext (first.natural point sub) (last.natural point sub))
  endpoint side := pairMap left right (first.endpoint side) (last.endpoint side)
    (congrArg (fun line => line.endpoint side) square)
  end_at point side := Subtype.ext (Prod.ext (first.end_at point side) (last.end_at point side))

theorem pairLine_left (first : NamedLine X L) (last : NamedLine X R) (square : first.map left = last.map right) :
    (pairLine left right first last square).map (right.pullbackProjection left) = first := rfl

theorem pairLine_right (first : NamedLine X L) (last : NamedLine X R) (square : first.map left = last.map right) :
    (pairLine left right first last square).map (right.pullbackForget left) = last := rfl

theorem pullback_line_ext {first last : NamedLine X (right.pullback left)}
    (leftSide : first.map (right.pullbackProjection left) = last.map (right.pullbackProjection left))
    (rightSide : first.map (right.pullbackForget left) = last.map (right.pullbackForget left)) : first = last := by
  apply line_ext
  · funext degree point
    exact Subtype.ext (Prod.ext (congrArg (fun line => line.value point) leftSide) (congrArg (fun line => line.value point) rightSide))
  · funext side
    exact pullback_map_ext left right (congrArg (fun line => line.endpoint side) leftSide)
      (congrArg (fun line => line.endpoint side) rightSide)

/-- A cover reflects equality of whole named lines, in all cube
    degrees and with both endpoint maps retained. -/
theorem line_substitute_injective {Y : Context.{u}} (cover : Map Y X) (onto : DegreewiseSurjective cover) :
    Function.Injective (fun (line : NamedLine X T) => line.substitute cover) := by
  intro one two equality
  apply line_ext
  · funext degree point
    obtain ⟨lifted, identified⟩ := onto degree point
    exact (congrArg one.value identified).symm.trans
      ((congrArg (fun line => line.value lifted) equality).trans (congrArg two.value identified))
  · funext side
    exact precompose_injective cover onto (congrArg (fun line => line.endpoint side) equality)

end Lines

section RelativeLines

variable {finish : Scope.{u}} (probe target : Frame finish)

/-- A chart-fixed homotopy has constant image in the original mixed
    context on the whole line. -/
structure RelativeLine where
  line : NamedLine probe.scope.total target.scope.total
  over : line.map target.chart = constantLine probe.chart

namespace RelativeLine

variable {probe target} {next : Frame finish}

theorem ext {first last : RelativeLine probe target} (same : first.line = last.line) : first = last := by
  cases first
  cases last
  cases same
  rfl

def endpoint (line : RelativeLine probe target) (side : Bool) : Frame.Arrow probe target :=
  ⟨line.line.endpoint side, congrArg (fun value => value.endpoint side) line.over⟩

def project (line : RelativeLine probe target) (arrow : Frame.Arrow target next) : RelativeLine probe next :=
  ⟨line.line.map arrow.map, (congrArg line.line.map arrow.same).trans line.over⟩

def substitute {earlier : Frame finish} (line : RelativeLine probe target) (change : Frame.Arrow earlier probe) :
    RelativeLine earlier target :=
  ⟨line.line.substitute change.map,
    (congrArg (fun named => named.substitute change.map) line.over).trans (congrArg constantLine change.same)⟩

theorem substitute_injective {earlier : Frame finish} (change : Frame.Arrow earlier probe)
    (cover : DegreewiseSurjective change.map) : Function.Injective (fun line : RelativeLine probe target => line.substitute change) :=
  fun _ _ same => RelativeLine.ext (line_substitute_injective change.map cover (congrArg RelativeLine.line same))

end RelativeLine

variable {probe target} {left right common : Frame finish} (first : Frame.Arrow left common) (last : Frame.Arrow right common)

structure LineCone (probe : Frame finish) where
  leftLine : RelativeLine probe left
  rightLine : RelativeLine probe right
  commutes : leftLine.project first = rightLine.project last

def glueLine (cone : LineCone first last probe) : RelativeLine probe (pullback first last) :=
  let paired := pairLine first.map last.map cone.leftLine.line cone.rightLine.line (congrArg RelativeLine.line cone.commutes)
  ⟨paired, (congrArg (fun line => line.map left.chart) (pairLine_left first.map last.map cone.leftLine.line
    cone.rightLine.line (congrArg RelativeLine.line cone.commutes))).trans cone.leftLine.over⟩

theorem glueLine_left (cone : LineCone first last probe) :
    (glueLine first last cone).project (leftArrow first last) = cone.leftLine := RelativeLine.ext rfl

theorem glueLine_right (cone : LineCone first last probe) :
    (glueLine first last cone).project (rightArrow first last) = cone.rightLine := RelativeLine.ext rfl

theorem glueLine_unique (cone : LineCone first last probe) (other : RelativeLine probe (pullback first last))
    (asLeft : other.project (leftArrow first last) = cone.leftLine)
    (asRight : other.project (rightArrow first last) = cone.rightLine) : other = glueLine first last cone :=
  RelativeLine.ext (pullback_line_ext _ _ (congrArg RelativeLine.line asLeft) (congrArg RelativeLine.line asRight))

def restrictLine (line : RelativeLine probe (pullback first last)) : LineCone first last probe where
  leftLine := line.project (leftArrow first last)
  rightLine := line.project (rightArrow first last)
  commutes := RelativeLine.ext (congrArg line.line.map (congrArg Frame.Arrow.map (commutes first last)))

theorem glueLine_restrict (line : RelativeLine probe (pullback first last)) :
    glueLine first last (restrictLine first last line) = line :=
  (glueLine_unique first last _ line rfl rfl).symm

theorem restrictLine_glue (cone : LineCone first last probe) : restrictLine first last (glueLine first last cone) = cone := by
  cases cone
  rfl

def LineCone.endpoints (cone : LineCone first last probe) (side : Bool) : Cone first last probe where
  leftArrow := cone.leftLine.endpoint side
  rightArrow := cone.rightLine.endpoint side
  commutes := Frame.Arrow.ext (congrArg (fun line => (line : RelativeLine probe common).line.endpoint side) cone.commutes)

theorem glueLine_endpoints (cone : LineCone first last probe) (side : Bool) :
    (glueLine first last cone).endpoint side = glue first last (cone.endpoints first last side) := Frame.Arrow.ext rfl

def LineCone.substitute {earlier : Frame finish} (cone : LineCone first last probe) (change : Frame.Arrow earlier probe) :
    LineCone first last earlier :=
  ⟨cone.leftLine.substitute change, cone.rightLine.substitute change,
    RelativeLine.ext (congrArg (fun line => line.substitute change.map) (congrArg RelativeLine.line cone.commutes))⟩

theorem glueLine_substitute {earlier : Frame finish} (cone : LineCone first last probe) (change : Frame.Arrow earlier probe) :
    (glueLine first last cone).substitute change = glueLine first last (cone.substitute first last change) :=
  RelativeLine.ext rfl

end RelativeLines

section CoverSystem

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
  OperationalHypercovers

variable {finish : Scope.{u}}

/-- This cover condition concerns the actual cubical parameter map. -/
abbrev ChartCover {source target : (Frame.category finish).Obj} (arrow : (Frame.category finish).Hom source target) : Prop :=
  DegreewiseSurjective arrow.map

def chosenPullback {left right common : Frame finish} (first : Frame.Arrow left common) (last : Frame.Arrow right common) :
    Pullback (D := Frame.category finish) first last where
  apex := pullback first last
  left := leftArrow first last
  right := rightArrow first last
  square := commutes first last
  lift left right same := glue first last ⟨left, right, same⟩
  lift_left left right same := glue_left first last ⟨left, right, same⟩
  lift_right left right same := glue_right first last ⟨left, right, same⟩
  unique left right same map asLeft asRight := glue_unique first last ⟨left, right, same⟩ map asLeft asRight

/-- The original frame category has the chosen pullbacks needed for
    its degreewise-surjective chart covers. -/
def hypercovers (finish : Scope.{u}) : HypercoverSystem (D := Frame.category finish) (ChartCover (finish := finish)) where
  identities _ _ point := ⟨point, rfl⟩
  composition first next degree point := by
    obtain ⟨middle, second⟩ := next degree point
    obtain ⟨source, initial⟩ := first degree middle
    exact ⟨source, (congrArg _ initial).trans second⟩
  isomorphisms := by
    intro source target arrow ⟨iso⟩ degree point
    exact ⟨iso.inv.map.apply point, congrArg (fun mapped : Frame.Arrow target target => mapped.map.apply point) iso.inv_forward⟩
  baseChange first last cover := ⟨chosenPullback first last, left_cover first last cover⟩

end CoverSystem

section ChartDescent

variable {finish : Scope.{u}} {source base target : Frame finish} (cover : Frame.Arrow source base)
  (onto : DegreewiseSurjective cover.map) (localArrow : Frame.Arrow source target)

def descendArrow (agrees : ConstantOnFibers cover.map localArrow.map) : Frame.Arrow base target where
  map := descendMap cover.map onto localArrow.map agrees
  same := by
    apply precompose_injective cover.map onto
    exact (congrArg (fun map => map.thenMap target.chart) (descendMap_reads cover.map onto localArrow.map agrees)).trans
      (localArrow.same.trans cover.same.symm)

theorem descendArrow_reads (agrees : ConstantOnFibers cover.map localArrow.map) :
    Frame.thenMap cover (descendArrow cover onto localArrow agrees) = localArrow :=
  Frame.Arrow.ext (descendMap_reads cover.map onto localArrow.map agrees)

theorem descendArrow_unique (agrees : ConstantOnFibers cover.map localArrow.map) (other : Frame.Arrow base target)
    (identified : Frame.thenMap cover other = localArrow) : other = descendArrow cover onto localArrow agrees :=
  Frame.Arrow.ext (precompose_injective cover.map onto
    ((congrArg Frame.Arrow.map identified).trans (descendMap_reads cover.map onto localArrow.map agrees).symm))

/-- Equal readings on the actual two Čech projections are exactly
    constancy on fibres of the original chart map. -/
theorem descent_test :
    Frame.thenMap (leftArrow cover cover) localArrow = Frame.thenMap (rightArrow cover cover) localArrow ↔
      ConstantOnFibers cover.map localArrow.map := by
  constructor
  · intro equality degree first last same
    let lifted : (pullback cover cover).scope.total.At degree := ⟨⟨first, last⟩, same.symm⟩
    exact congrArg (fun arrow => (arrow : Frame.Arrow (pullback cover cover) target).map.apply lifted) equality
  · intro agrees
    exact Frame.Arrow.ext (Map.equal_of_apply_eq fun point => agrees point.property.symm)

include onto in
theorem descend_from_cech
    (matching : Frame.thenMap (leftArrow cover cover) localArrow = Frame.thenMap (rightArrow cover cover) localArrow) :
    ∃ global : Frame.Arrow base target, Frame.thenMap cover global = localArrow ∧
      ∀ other : Frame.Arrow base target, Frame.thenMap cover other = localArrow → other = global :=
  let agrees : ConstantOnFibers cover.map localArrow.map := (descent_test cover localArrow).mp matching
  ⟨descendArrow cover onto localArrow agrees, descendArrow_reads cover onto localArrow agrees,
    fun other read => descendArrow_unique cover onto localArrow agrees other read⟩

end ChartDescent

section LineDescent

variable {X Y T : Context.{u}} (cover : Map Y X) (onto : DegreewiseSurjective cover) (localLine : NamedLine Y T)

def ConstantLineFibres : Prop :=
  ∀ {d : Nat} {first last : Y.At d}, cover.apply first = cover.apply last → localLine.value first = localLine.value last

variable (agrees : ConstantLineFibres cover localLine)

include agrees in
theorem line_ends_agree (side : Bool) : ConstantOnFibers cover (localLine.endpoint side) := by
  intro degree first last same
  exact (localLine.end_at first side).symm.trans
    ((congrArg (fun value => T.restrict value (CubeSub.close side)) (agrees same)).trans (localLine.end_at last side))

private def pointAbove {d : Nat} (point : X.At d) : Y.At d := Classical.choose (onto d point)

private theorem pointAbove_reads {d : Nat} (point : X.At d) : cover.apply (pointAbove cover onto point) = point :=
  Classical.choose_spec (onto d point)

/-- Descend a whole cube line along a chart cover. Its endpoint
    constancy follows from constancy of the whole line. -/
def descendNamedLine : NamedLine X T where
  value point := localLine.value (pointAbove cover onto point)
  natural point sub :=
    (localLine.natural (pointAbove cover onto point) sub).trans (agrees
      ((cover.natural (pointAbove cover onto point) sub).symm.trans
        ((congrArg (fun value => X.restrict value sub) (pointAbove_reads cover onto point)).trans
          (pointAbove_reads cover onto (X.restrict point sub)).symm)))
  endpoint side := descendMap cover onto (localLine.endpoint side) (line_ends_agree cover localLine agrees side)
  end_at point side := localLine.end_at (pointAbove cover onto point) side

theorem descendNamedLine_reads : (descendNamedLine cover onto localLine agrees).substitute cover = localLine := by
  refine line_ext (one := (descendNamedLine cover onto localLine agrees).substitute cover) (two := localLine) ?_ ?_
  · funext degree point
    exact agrees (pointAbove_reads cover onto (cover.apply point))
  · funext side
    exact descendMap_reads cover onto (localLine.endpoint side) (line_ends_agree cover localLine agrees side)

variable {finish : Scope.{u}} {source base target : Frame finish}
  (coverArrow : Frame.Arrow source base) (covers : DegreewiseSurjective coverArrow.map)
  (localHomotopy : RelativeLine source target)

theorem line_descent_test :
    localHomotopy.substitute (leftArrow coverArrow coverArrow) = localHomotopy.substitute (rightArrow coverArrow coverArrow) ↔
      ConstantLineFibres coverArrow.map localHomotopy.line := by
  constructor
  · intro equality degree first last same
    let pair : (pullback coverArrow coverArrow).scope.total.At degree := ⟨⟨first, last⟩, same.symm⟩
    exact congrArg (fun line => (line : RelativeLine (pullback coverArrow coverArrow) target).line.value pair) equality
  · intro agreed
    apply RelativeLine.ext
    refine line_ext (one := (localHomotopy.substitute (leftArrow coverArrow coverArrow)).line)
      (two := (localHomotopy.substitute (rightArrow coverArrow coverArrow)).line) ?_ ?_
    · funext degree point
      exact agreed point.property.symm
    · funext side
      exact Map.equal_of_apply_eq fun point => line_ends_agree coverArrow.map localHomotopy.line agreed side point.property.symm

def descendRelativeLine (agreed : ConstantLineFibres coverArrow.map localHomotopy.line) : RelativeLine base target where
  line := descendNamedLine coverArrow.map covers localHomotopy.line agreed
  over := line_substitute_injective coverArrow.map covers
    ((congrArg (fun line => line.map target.chart) (descendNamedLine_reads coverArrow.map covers localHomotopy.line agreed)).trans
      (localHomotopy.over.trans (congrArg constantLine coverArrow.same).symm))

include covers in
theorem descendLine_from_cech
    (matching : localHomotopy.substitute (leftArrow coverArrow coverArrow) =
      localHomotopy.substitute (rightArrow coverArrow coverArrow)) :
    ∃ global : RelativeLine base target, global.substitute coverArrow = localHomotopy ∧
      ∀ other : RelativeLine base target, other.substitute coverArrow = localHomotopy → other = global := by
  let agreed : ConstantLineFibres coverArrow.map localHomotopy.line := (line_descent_test coverArrow localHomotopy).mp matching
  let global := descendRelativeLine coverArrow covers localHomotopy agreed
  have reads : global.substitute coverArrow = localHomotopy :=
    RelativeLine.ext (descendNamedLine_reads coverArrow.map covers localHomotopy.line agreed)
  exact ⟨global, reads, fun other observed => RelativeLine.substitute_injective coverArrow covers (observed.trans reads.symm)⟩

end LineDescent

section Choices

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Host RawTerm RawSignature)
open SignatureKaposiKovacsLargeGuardedFields (History)
open SignatureCompleteSignature (TypeHost)
open SignatureMixedDependentChoices (Choices)
open SignatureMixedChoiceInitiality (parameter_arrow fields fields_natural)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}
  {scope finish : Scope.{u}} {earlier terminal : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {written : RawSignature} (history : History.{u,v,m,w} native lexical translate scope earlier written finish terminal)
  {left right common : Frame finish} (first : Frame.Arrow left common) (last : Frame.Arrow right common)

/-- The actual pullback frame reads the same dependent choices from
    either leg. Each continuation still uses its preceding field's lift. -/
theorem pullback_fields :
    (parameter_arrow history (leftArrow first last) ▸ Choices.pull history (fields history left) (leftArrow first last).map) =
      fields history (pullback first last) ∧
    (parameter_arrow history (rightArrow first last) ▸ Choices.pull history (fields history right) (rightArrow first last).map) =
      fields history (pullback first last) :=
  ⟨fields_natural history (leftArrow first last), fields_natural history (rightArrow first last)⟩

end Choices

section GuardedObservations

open SignatureKaposiKovacsSyntax (Host)
open SignatureLexicalTypeClosure (TypeAt TypeForm)
open SignatureKaposiKovacsLargeGuardedFields (Graph Boundary Satisfies choose)
open SignatureMixedHistoryGuards (LargeSite choose_presence_cover satisfies_of_cover)

variable {A X Y : Context.{u}} {formed : TypeForm A} {parameter : Map X A}

/-- Equality of two field graphs at the same chart reflects along
    a degreewise cover of that chart. -/
theorem graph_pull_injective (cover : Map Y X) (onto : DegreewiseSurjective cover) :
    Function.Injective (fun graph : Graph formed parameter => graph.pull cover) :=
  fun _ _ same => Graph.ext (precompose_injective cover onto (congrArg Graph.value same))

variable (cover : Map Y X) (onto : DegreewiseSurjective cover) (localGraph : Graph formed (cover.thenMap parameter))
  (agrees : ConstantOnFibers cover localGraph.value)

def descendGraph : Graph formed parameter where
  value := descendMap cover onto localGraph.value agrees
  over := precompose_injective cover onto
    ((congrArg (fun map => map.thenMap formed.formed.projection) (descendMap_reads cover onto localGraph.value agrees)).trans localGraph.over)

theorem descendGraph_reads : (descendGraph cover onto localGraph agrees).pull cover = localGraph :=
  Graph.ext (descendMap_reads cover onto localGraph.value agrees)

/-- An agreeing local graph descends together with any original guard
    comparisons already checked on the pulled boundary contexts. -/
theorem descendGraph_guarded {Address : Type w} (boundaries : Address → Boundary formed parameter)
    (checked : Satisfies localGraph (fun address => (boundaries address).pull cover)) :
    Satisfies (descendGraph cover onto localGraph agrees) boundaries :=
  satisfies_of_cover _ _ cover onto ((descendGraph_reads cover onto localGraph agrees).symm ▸ checked)

variable {native : Host.{u}} {finish : Scope.{u}} (site : LargeSite.{u,v} native finish) (frame : Frame finish)

def largeMap : Map frame.scope.total (site.scope.bind site.accepted.formed).total := frame.chart.thenMap site.suffix

def largeGraph : Graph site.accepted.formed ((largeMap site frame).thenMap (TypeAt.here site.accepted.formed).atCurrent.projection) :=
  (Graph.generic site.accepted.formed).pull (largeMap site frame)

theorem largeGraph_preserved {before after : Frame finish} (arrow : Frame.Arrow before after) :
    (largeGraph site before).value = arrow.map.thenMap (largeGraph site after).value :=
  congrArg (fun map => map.thenMap (Graph.generic site.accepted.formed).value) (Frame.arrow_preserves site arrow).symm

variable {left right common : Frame finish} (first : Frame.Arrow left common) (last : Frame.Arrow right common)
  {Address : Type w}

/-- Recheck prescribed boundary names of an actual large field on
    the pulled chart. A cover of the original leg reflects success. -/
theorem left_guard_cover (cover : DegreewiseSurjective last.map) (boundaries : Address → Boundary site.accepted.formed
    ((largeMap site left).thenMap (TypeAt.here site.accepted.formed).atCurrent.projection)) :
    (choose ((largeGraph site left).pull (leftArrow first last).map)
      (fun address => (boundaries address).pull (leftArrow first last).map)).isSome ↔
      (choose (largeGraph site left) boundaries).isSome :=
  choose_presence_cover (largeGraph site left) boundaries (leftArrow first last).map (left_cover first last cover)

end GuardedObservations

end
end NatCubical.Glue.Sections.SignatureMixedFramePullbacks
