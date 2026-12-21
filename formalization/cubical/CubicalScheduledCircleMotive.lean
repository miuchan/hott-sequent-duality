import CubicalRecursiveCircleSystemConversion
import CubicalPresheafFilling
import ReadyCutRooted

namespace NatCubical.Glue.Sections.ScheduledCircleMotive

open BoundSides (CubeSub Dimension Profile)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr Rows SystemTyped)

universe u

variable {context circle motive : Presheaf.{u}} {circleOver : Map circle context} {over : Map motive circle}

structure LiftedBoundary (box : Box circleOver d) where
  cap : motive.At d
  capAt : over.apply cap = box.cap
  side : Wall motive box.extent
  sideAt : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    over.apply (side.value sub active) = box.side.value sub active
  lower : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    (side.endpoint false).value sub active = motive.restrict cap sub

/-- The dependent motive is instantiated on the actual chosen circle
    filler before applying its own Kan operation. -/
def motiveBox {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (allowed : Cofibrations.original.allows box.extent) (children : LiftedBoundary (over := over) box) :
    Box over d where
  parameter := circleKan.cchmFilling.fill box allowed
  extent := box.extent
  cap := children.cap
  side := children.side
  capAt := children.capAt.trans (circleKan.cchmFilling.lower box allowed).symm
  sideAt sub active := (children.sideAt sub active).trans
    (circleKan.cchmFilling.onSide box allowed sub active).symm
  lower := children.lower

def eliminateBox {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (children : LiftedBoundary (over := over) box) : motive.At d :=
  motiveKan.compose (motiveBox circleKan allowed children) allowed

theorem eliminateBox_at {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (children : LiftedBoundary (over := over) box) :
    over.apply (eliminateBox circleKan motiveKan allowed children) = circleKan.compose box allowed :=
  (motiveKan.atUpper (motiveBox circleKan allowed children) allowed).trans
    (circleKan.cchmFilling.upper box allowed)

theorem eliminateBox_onSide {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (children : LiftedBoundary (over := over) box) (sub : CubeSub d e) (active : box.extent.holds sub) :
    motive.restrict (eliminateBox circleKan motiveKan allowed children) sub =
      (children.side.endpoint true).value sub active :=
  motiveKan.onSide (motiveBox circleKan allowed children) allowed sub active

def LiftedBoundary.pull {box : Box circleOver d} (children : LiftedBoundary (over := over) box)
    (sub : CubeSub d e) : LiftedBoundary (over := over) (box.pull sub) where
  cap := motive.restrict children.cap sub
  capAt := (over.natural children.cap sub).symm.trans (congrArg (fun value => circle.restrict value sub) children.capAt)
  side := children.side.pull sub
  sideAt next active := children.sideAt (sub.thenDo next) active
  lower next active :=
    (children.lower (sub.thenDo next) active).trans (motive.compose children.cap sub next).symm

theorem motiveBox_pull {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (allowed : Cofibrations.original.allows box.extent) (children : LiftedBoundary (over := over) box)
    (sub : CubeSub d e) :
    (motiveBox circleKan allowed children).pull sub =
      motiveBox circleKan (Cofibrations.original.pull allowed sub) (children.pull sub) := by
  apply Box.ext_components
  · exact circleKan.cchmFilling.natural box allowed sub
  · rfl
  · rfl
  · intros; rfl

theorem eliminateBox_natural {box : Box circleOver d} (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (children : LiftedBoundary (over := over) box) (sub : CubeSub d e) :
    motive.restrict (eliminateBox circleKan motiveKan allowed children) sub =
      eliminateBox circleKan motiveKan (Cofibrations.original.pull allowed sub) (children.pull sub) :=
  (motiveKan.natural (motiveBox circleKan allowed children) allowed sub).trans
    (motiveKan.compose_equal (motiveBox_pull circleKan allowed children sub) _ _)

private def uniformWall (extent : Extent d) (line : motive.At (d+1)) : Wall motive extent where
  value sub _ := motive.restrict line sub.lift
  natural sub next _ _ := by rw [motive.compose, CubeSub.lift_compose]
  congruent same _ _ := motive.congruent _ same.lift

/-- A whole-line child can supply the uniform moving wall. The lower
    equation is at the actual endpoint of the line child. -/
def LiftedBoundary.wholeLine {box : Box circleOver d}
    (cap : motive.At d) (line : motive.At (d+1))
    (capAt : over.apply cap = box.cap)
    (lineAt : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
      circle.restrict (over.apply line) sub.lift = box.side.value sub active)
    (lower : motive.restrict line (CubeSub.close false) = cap) : LiftedBoundary (over := over) box where
  cap := cap
  capAt := capAt
  side := uniformWall box.extent line
  sideAt sub active := (over.natural line sub.lift).symm.trans (lineAt sub active)
  lower sub _ := (Box.end_restrict line sub false).symm.trans
    (congrArg (fun value => motive.restrict value sub) lower)

/-- Chosen base and loop methods in the actual motive over the semantic
    circle. The loop carries both endpoint equations at the base point. -/
structure Methods (over : Map motive circle) where
  point : circle.At 0
  loop : circle.At 1
  baseMethod : motive.At 0
  loopMethod : motive.At 1
  baseAt : over.apply baseMethod = point
  loopAt : over.apply loopMethod = loop
  endpoints : ∀ side, motive.restrict loopMethod (CubeSub.close side) = baseMethod

def Methods.atomValue (methods : Methods over) : CircleAtom d → motive.At d
  | .base => motive.restrict methods.baseMethod Fin.elim0
  | .loop argument => motive.restrict methods.loopMethod (fun _ => argument)

def Methods.atomBase (methods : Methods over) : CircleAtom d → circle.At d
  | .base => circle.restrict methods.point Fin.elim0
  | .loop argument => circle.restrict methods.loop (fun _ => argument)

theorem Methods.atomAt (methods : Methods over) (atom : CircleAtom d) :
    over.apply (methods.atomValue atom) = methods.atomBase atom := by
  cases atom with
  | base =>
    exact (over.natural methods.baseMethod _).symm.trans
      (congrArg (fun value => circle.restrict value Fin.elim0) methods.baseAt)
  | loop argument =>
    exact (over.natural methods.loopMethod _).symm.trans
      (congrArg (fun value => circle.restrict value (fun _ => argument)) methods.loopAt)

theorem Methods.atomNatural (methods : Methods over) (atom : CircleAtom d) (sub : CubeSub d e) :
    motive.restrict (methods.atomValue atom) sub = methods.atomValue (atom.reindex sub) := by
  cases atom with
  | base =>
    unfold Methods.atomValue NatCubical.DependentVectors.CircleAtom.reindex
    rw [motive.compose]
    have same : CubeSub.thenDo (Fin.elim0 : CubeSub 0 d) sub = (Fin.elim0 : CubeSub 0 e) := by
      funext index
      exact Fin.elim0 index
    rw [same]
  | loop argument =>
    exact motive.compose methods.loopMethod (fun _ => argument) sub

theorem Methods.literalEndpoint (methods : Methods over) (side : Bool) :
    methods.atomValue (.loop (NatCubical.DependentVectors.endpointArgument (d := d) side)) =
      methods.atomValue (.base : CircleAtom d) := by
  change motive.restrict methods.loopMethod (fun _ => NatCubical.DependentVectors.endpointArgument side) =
    motive.restrict methods.baseMethod Fin.elim0
  have equals : (CubeSub.close (d := 0) side).thenDo (Fin.elim0 : CubeSub 0 d) =
      (fun _ => NatCubical.DependentVectors.endpointArgument side) := by
    funext name
    exact Fin.cases (by cases side <;> rfl) (fun absent => Fin.elim0 absent) name
  rw [← equals, ← motive.compose, methods.endpoints]

/-- Presheaf interpretation data, with the result in the actual fibre. -/
structure Outcome (over : Map motive circle) (d : Nat) where
  base : circle.At d
  value : motive.At d
  atBase : over.apply value = base

def Methods.atomOutcome (methods : Methods over) (value : CircleAtom d) : Outcome over d :=
  ⟨methods.atomBase value, methods.atomValue value, methods.atomAt value⟩

/-- A singleton presentation relates a written source guard to a
    certified presheaf box. The congruence it needs is the lower edge
    of the recursively interpreted whole line on the actual target. -/
structure SingletonNode (over : Map motive circle) (box : Box circleOver d) (guard : Profile d)
    (cap : Outcome over d) (line : Outcome over (d+1)) where
  extent : box.extent = Extent.formula (BoundSides.profileDimension guard)
  allowed : Cofibrations.original.allows box.extent
  capBase : cap.base = box.cap
  lineBase : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    circle.restrict line.base sub.lift = box.side.value sub active
  lower : motive.restrict line.value (CubeSub.close false) = cap.value

def SingletonNode.boundary {box : Box circleOver d} {guard : Profile d}
    {cap : Outcome over d} {line : Outcome over (d+1)} (node : SingletonNode over box guard cap line) :
    LiftedBoundary (over := over) box :=
  .wholeLine cap.value line.value (cap.atBase.trans node.capBase) (fun sub active =>
    (congrArg (fun value => circle.restrict value sub.lift) line.atBase).trans (node.lineBase sub active)) node.lower

def SingletonNode.outcome {box : Box circleOver d} {guard : Profile d}
    {cap : Outcome over d} {line : Outcome over (d+1)} (node : SingletonNode over box guard cap line)
    (circleKan : Kan Cofibrations.original circleOver) (motiveKan : Kan Cofibrations.original over) : Outcome over d :=
  ⟨circleKan.compose box node.allowed, eliminateBox circleKan motiveKan node.allowed node.boundary,
    eliminateBox_at circleKan motiveKan node.allowed node.boundary⟩

/-- Finite recursive source elaboration with authenticated semantic
    singleton walls. Both immediate subtrees can nest further boxes. -/
inductive Elimination (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (methods : Methods over) :
    {d : Nat} → Expr d → Outcome over d → Type u
  | atom (value : CircleAtom d) : Elimination circleKan motiveKan methods (.atom value) (methods.atomOutcome value)
  | hcomp {d : Nat} {box : Box circleOver d} {guard : Profile d}
      {cap : Expr d} {line : Expr (d+1)} {capValue : Outcome over d} {lineValue : Outcome over (d+1)}
      (sourceTyped : SystemTyped (.hcomp cap (.cons guard line .empty)))
      (capProof : Elimination circleKan motiveKan methods cap capValue)
      (lineProof : Elimination circleKan motiveKan methods line lineValue)
      (node : SingletonNode over box guard capValue lineValue) :
      Elimination circleKan motiveKan methods (.hcomp cap (.cons guard line .empty)) (node.outcome circleKan motiveKan)

theorem Elimination.sourceTyped {circleKan : Kan Cofibrations.original circleOver}
    {motiveKan : Kan Cofibrations.original over} {methods : Methods over} {term : Expr d} {output : Outcome over d}
    (program : Elimination circleKan motiveKan methods term output) : SystemTyped term :=
  match program with
  | .atom value => NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom value
  | .hcomp valid _ _ _ => valid

private def installChildren {box : Box circleOver d} {guard : Profile d}
    {cap : Outcome over d} {line : Outcome over (d+1)} (node : SingletonNode over box guard cap line)
    (lower : {value : motive.At d // value = cap.value})
    (wall : {value : motive.At (d+1) // value = line.value}) :
    LiftedBoundary (over := over) box :=
  .wholeLine lower.val wall.val
    (lower.property.symm ▸ (cap.atBase.trans node.capBase))
    (wall.property.symm ▸ fun sub active =>
      (congrArg (fun value => circle.restrict value sub.lift) line.atBase).trans (node.lineBase sub active))
    (lower.property.symm ▸ wall.property.symm ▸ node.lower)

private theorem installChildren_eq {box : Box circleOver d} {guard : Profile d}
    {cap : Outcome over d} {line : Outcome over (d+1)} (node : SingletonNode over box guard cap line)
    (lower : {value : motive.At d // value = cap.value})
    (wall : {value : motive.At (d+1) // value = line.value}) :
    installChildren node lower wall = node.boundary := by
  obtain ⟨value, rfl⟩ := lower
  obtain ⟨value, rfl⟩ := wall
  rfl

/-- The actual cap and entire moving side are recursively compiled
    and consumed at the typed composition node. -/
def Elimination.compile {circleKan : Kan Cofibrations.original circleOver}
    {motiveKan : Kan Cofibrations.original over} {methods : Methods over} {term : Expr d} {output : Outcome over d}
    (program : Elimination circleKan motiveKan methods term output) :
    ReadyCuts.Rooted {value : motive.At d // value = output.value} :=
  match program with
  | .atom constructor => .atom ⟨methods.atomValue constructor, rfl⟩
  | .hcomp _ cap line node =>
    cap.compile.map₂ line.compile (fun lower wall =>
      ⟨eliminateBox circleKan motiveKan node.allowed (installChildren node lower wall), by
        rw [installChildren_eq]
        rfl⟩)

theorem Elimination.terminal {circleKan : Kan Cofibrations.original circleOver}
    {motiveKan : Kan Cofibrations.original over} {methods : Methods over} {term : Expr d} {output : Outcome over d}
    (program : Elimination circleKan motiveKan methods term output)
    {state : ReadyCuts.State program.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial program.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values program.compile.root).map (cast program.compile.resultType)).map Subtype.val = some output.value := by
  have root := program.compile.terminal_value reached terminal
  rw [root, Option.map_some, program.compile.canonical.property]

namespace Cofree

private abbrev Probe (d : Nat) := (representable d).At 1

private def generic : Probe 1 := Quot.mk _ CubeSub.identity

private def pre (sub : CubeSub d e) (probe : Probe e) : Probe d :=
  Quot.lift (fun q => Quot.mk _ (sub.thenDo q))
    (fun _ _ equal => Quot.sound (equal.before sub)) probe

private abbrev cofree (value : Type) : Presheaf.{0} where
  At d := Probe d → value
  restrict term sub := fun probe => term (pre sub probe)
  identity term := by
    funext probe
    induction probe using Quot.ind with
    | mk q => rfl
  compose term first next := by
    funext probe
    induction probe using Quot.ind with
    | mk q =>
      change term (Quot.mk _ (first.thenDo (next.thenDo q))) =
        term (Quot.mk _ ((first.thenDo next).thenDo q))
      rw [cube_compose]
  congruent := by
    intro _ _ term first next equal
    funext probe
    induction probe using Quot.ind with
    | mk q => exact congrArg term (Quot.sound (equal.after q))

private def maps (f : a → b) : Map (cofree a) (cofree b) :=
  ⟨fun term i => f (term i), fun _ _ => rfl⟩

private theorem evalGeneric (term : (cofree a).At d) (sub : CubeSub d 1) :
    ((cofree a).restrict term sub) generic = term (Quot.mk _ sub) := by
  change term (Quot.mk _ (sub.thenDo CubeSub.identity)) = _
  rw [cube_right_identity]

private noncomputable def extendAt {over : Map (cofree a) context} (box : Box over d)
    (default : Probe d → a) : (cofree a).At d :=
  fun probe => Quot.lift (fun q => by
    classical
    exact if active : box.extent.holds q then (box.side.endpoint true).value q active generic
      else default (Quot.mk _ q))
    (fun first next equal => by
      classical
      by_cases active : box.extent.holds first
      · have along := (box.extent.congruent equal).mp active
        rw [dite_eq_left active, dite_eq_left along]
        exact congrFun ((box.side.endpoint true).congruent equal active along) generic
      · have along : ¬ box.extent.holds next := fun activeNext => active ((box.extent.congruent equal).mpr activeNext)
        rw [dite_eq_right active, dite_eq_right along]
        exact congrArg default (Quot.sound equal)) probe

private theorem extendAt_full {over : Map (cofree a) context} (box : Box over d)
    (default : Probe d → a) (whole : box.extent.holds CubeSub.identity) :
    extendAt box default = (box.side.endpoint true).value CubeSub.identity whole := by
  funext probe
  induction probe using Quot.ind with
  | mk q =>
    classical
    have active : box.extent.holds q := (cube_left_identity q) ▸ (box.extent.stable whole q)
    change (if present : box.extent.holds q then (box.side.endpoint true).value q present generic
      else default (Quot.mk _ q)) = _
    rw [dite_eq_left active]
    have natural := (box.side.endpoint true).natural CubeSub.identity q whole
      (box.extent.stable whole q)
    exact (congrFun natural generic).symm.trans (evalGeneric _ q)

private theorem extendAt_pull {over : Map (cofree a) context} (box : Box over d)
    (default : Probe d → a) (sub : CubeSub d e) :
    (cofree a).restrict (extendAt box default) sub =
      extendAt (box.pull sub) (fun probe => default (pre sub probe)) := by
  funext probe
  induction probe using Quot.ind with
  | mk q => rfl

private theorem mapped_upper {f : a → b} (box : Box (maps f) d)
    (q : CubeSub d 1) (active : box.extent.holds q) :
    f ((box.side.endpoint true).value q active generic) = box.upper (Quot.mk _ q) := by
  have before := congrArg (fun value => (cofree b).restrict value (CubeSub.close true)) (box.sideAt q active)
  have atProbe := congrFun (before.trans (Box.end_restrict box.parameter q true).symm) generic
  exact atProbe.trans (evalGeneric box.upper q)

/-- A displayed cofree family with fibres indexed by the observed
    circle value, and chosen default fillers only off the given wall. -/
private noncomputable def relativeKan (fibre : a → Type) (default : ∀ a, fibre a) :
    Kan Cofibrations.original (maps (Sigma.fst (β := fibre))) where
  compose box _ := extendAt box (fun probe => ⟨box.upper probe, default (box.upper probe)⟩)
  atUpper box _ := by
    funext probe
    induction probe using Quot.ind with
    | mk q =>
      classical
      change (if active : box.extent.holds q then (box.side.endpoint true).value q active generic
        else ⟨box.upper (Quot.mk _ q), default _⟩).1 = _
      split
      · exact mapped_upper box q ‹_›
      · rfl
  natural box _ sub := by
    rw [extendAt_pull]
    have equal := Box.end_restrict box.parameter sub true
    change (cofree a).restrict box.upper sub = (box.pull sub).upper at equal
    change extendAt (box.pull sub) (fun probe =>
      ⟨((cofree a).restrict box.upper sub) probe, default (((cofree a).restrict box.upper sub) probe)⟩) = _
    rw [equal]
  full box _ whole := extendAt_full box _ whole

private abbrev terminal : Presheaf.{0} := cofree PUnit

private noncomputable def absoluteKan (default : a) :
    Kan Cofibrations.original (maps (fun _ : a => PUnit.unit)) where
  compose box _ := extendAt box (fun _ => default)
  atUpper _ _ := funext fun _ => Subsingleton.elim _ _
  natural box _ sub := extendAt_pull box (fun _ => default) sub
  full box _ whole := extendAt_full box _ whole

namespace Example

private abbrev grade (flag : Bool) := Fin (if flag then 2 else 1)
private abbrev circleModel : Presheaf.{0} := cofree Bool
private abbrev motiveModel : Presheaf.{0} := cofree (Sigma grade)
def circleProjection : Map circleModel terminal := maps (fun _ => PUnit.unit)
def motiveProjection : Map motiveModel circleModel := maps Sigma.fst

private def initial : (flag : Bool) → grade flag
  | false => 0
  | true => 0

private def mark : (flag : Bool) → grade flag
  | false => 0
  | true => 1

private def tag (probe : Probe 1) : Bool :=
  !((representableFaceTest (.literal 0 false)).exposed probe ||
    (representableFaceTest (.literal 0 true)).exposed probe)

def methods : Methods motiveProjection where
  point := fun _ => false
  loop := tag
  baseMethod := fun _ => ⟨false, 0⟩
  loopMethod := fun probe => ⟨tag probe, mark (tag probe)⟩
  baseAt := rfl
  loopAt := rfl
  endpoints side := by
    funext probe
    induction probe using Quot.ind with
    | mk query =>
      have empty : query = Fin.elim0 := funext fun name => Fin.elim0 name
      subst query
      cases side <;> rfl

noncomputable def circleKan : Kan Cofibrations.original circleProjection :=
  absoluteKan false

noncomputable def motiveKan : Kan Cofibrations.original motiveProjection :=
  relativeKan grade initial

def atomAt (name : Fin d) : Outcome motiveProjection d :=
  methods.atomOutcome (.loop (.literal name true))

theorem atomLower (name : Fin d) (side : Bool) :
    motiveModel.restrict (atomAt name.succ).value (CubeSub.close side) = (atomAt name).value :=
  methods.atomNatural (.loop (.literal name.succ true)) (CubeSub.close side)

theorem atomLowerBase (name : Fin d) (side : Bool) :
    circleModel.restrict (atomAt name.succ).base (CubeSub.close side) = (atomAt name).base := by
  change circleModel.restrict (circleModel.restrict methods.loop (fun _ => .literal name.succ true))
    (CubeSub.close side) = circleModel.restrict methods.loop (fun _ => .literal name true)
  exact circleModel.compose methods.loop _ _

private def tube (guard : Profile d) (cap : Outcome motiveProjection d) (side : Outcome motiveProjection (d+1))
    (lower : circleModel.restrict side.base (CubeSub.close false) = cap.base) : Box circleProjection d where
  parameter := fun _ => PUnit.unit
  extent := Extent.formula (BoundSides.profileDimension guard)
  cap := cap.base
  side := uniformWall _ side.base
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := (Box.end_restrict side.base sub false).symm.trans
    (congrArg (fun value => circleModel.restrict value sub) lower)

private def testedBox (name : Fin d) (guard : Profile d) : Box circleProjection d :=
  tube guard (atomAt name) (atomAt name.succ) (atomLowerBase name false)

private theorem testedNode (name : Fin d) (guard : Profile d) :
    SingletonNode motiveProjection (testedBox name guard) guard (atomAt name) (atomAt name.succ) where
  extent := rfl
  allowed := ⟨_, rfl⟩
  capBase := rfl
  lineBase _ _ := rfl
  lower := atomLower name false

private def guard : Profile 2 := [(0, false)]
private def loopName : Fin 2 := 1

private def activeProbe : CubeSub 2 1 :=
  Fin.cases .bottom (fun _ => .literal 0 true)

private def inactiveProbe : CubeSub 2 1 := fun _ => .literal 0 true

private theorem properActive : (testedBox loopName guard).extent.holds activeProbe := by
  apply (Extent.formula_holds _ _).mpr
  rfl

private theorem properInactive : ¬ (testedBox loopName guard).extent.holds inactiveProbe := by
  intro invalid
  have contradict := (Extent.formula_holds _ _).mp invalid
  change false = true at contradict
  cases contradict

private theorem selectedActive :
    (circleKan.compose (testedBox loopName guard) (testedNode loopName guard).allowed)
      (Quot.mk _ activeProbe) = true := by
  have selected := circleKan.onSide (testedBox loopName guard) (testedNode loopName guard).allowed activeProbe properActive
  have equality := congrFun selected generic
  refine (evalGeneric _ _).symm.trans (equality.trans ?_)
  rfl

private theorem selectedInactive :
    (circleKan.compose (testedBox loopName guard) (testedNode loopName guard).allowed)
      (Quot.mk _ inactiveProbe) = false := by
  classical
  change (if active : (testedBox loopName guard).extent.holds inactiveProbe then
    ((testedBox loopName guard).side.endpoint true).value inactiveProbe active generic else false) = false
  rw [dite_eq_right properInactive]

private def fullSource (name : Fin d) : Expr d :=
  .hcomp (.atom (.loop (.literal name true))) (.cons [] (.atom (.loop (.literal name.succ true))) .empty)

private noncomputable def fullOutcome (name : Fin d) : Outcome motiveProjection d :=
  (testedNode name []).outcome circleKan motiveKan

private theorem fullOn (name : Fin d) : (testedBox name []).extent.holds CubeSub.identity :=
  (Extent.formula_holds _ _).mpr rfl

private theorem fullBase (name : Fin d) : (fullOutcome name).base = (atomAt name).base := by
  have computed := circleKan.full (testedBox name []) (testedNode name []).allowed (fullOn name)
  change circleKan.compose (testedBox name []) (testedNode name []).allowed =
    circleModel.restrict (circleModel.restrict (atomAt name.succ).base CubeSub.identity.lift)
      (CubeSub.close true) at computed
  rw [cube_lift_identity, circleModel.identity] at computed
  exact computed.trans (atomLowerBase name true)

private theorem fullValue (name : Fin d) : (fullOutcome name).value = (atomAt name).value := by
  have computed := eliminateBox_onSide circleKan motiveKan (testedNode name []).allowed
    (testedNode name []).boundary CubeSub.identity (fullOn name)
  change motiveModel.restrict (fullOutcome name).value CubeSub.identity =
    motiveModel.restrict (motiveModel.restrict (atomAt name.succ).value CubeSub.identity.lift)
      (CubeSub.close true) at computed
  rw [cube_lift_identity, motiveModel.identity, motiveModel.identity] at computed
  exact computed.trans (atomLower name true)

private theorem nestedNode :
    SingletonNode motiveProjection (testedBox loopName guard) guard
      (fullOutcome loopName) (fullOutcome loopName.succ) where
  extent := rfl
  allowed := ⟨_, rfl⟩
  capBase := fullBase loopName
  lineBase sub active := by
    rw [fullBase]
    rfl
  lower := by
    rw [fullValue, fullValue]
    exact atomLower loopName false

private theorem checkedFullCap : SystemTyped (fullSource loopName) := by unfold SystemTyped; decide +kernel
private theorem checkedFullSide : SystemTyped (fullSource loopName.succ) := by unfold SystemTyped; decide +kernel

private theorem checkedNested :
    SystemTyped (.hcomp (fullSource loopName) (.cons guard (fullSource loopName.succ) .empty)) := by
  unfold SystemTyped
  decide +kernel

private noncomputable def nested :
    Elimination circleKan motiveKan methods
      (.hcomp (fullSource loopName) (.cons guard (fullSource loopName.succ) .empty))
      (nestedNode.outcome circleKan motiveKan) :=
  .hcomp checkedNested
    (.hcomp checkedFullCap (.atom _) (.atom _) (testedNode loopName []))
    (.hcomp checkedFullSide (.atom _) (.atom _) (testedNode loopName.succ []))
    nestedNode

theorem nestedHasProperExterior :
    (testedBox loopName guard).extent.holds activeProbe ∧
      ¬ (testedBox loopName guard).extent.holds CubeSub.identity := by
  refine ⟨properActive, ?_⟩
  intro full
  exact properInactive ((testedBox loopName guard).extent.stable full inactiveProbe)

theorem nestedResultGrade :
    ((nestedNode.outcome circleKan motiveKan).value (Quot.mk _ activeProbe)).1 = true ∧
      ((nestedNode.outcome circleKan motiveKan).value (Quot.mk _ inactiveProbe)).1 = false := by
  have witnessed := (nestedNode.outcome circleKan motiveKan).atBase
  exact ⟨(congrFun witnessed _).trans selectedActive, (congrFun witnessed _).trans selectedInactive⟩

theorem nested_terminal {state : ReadyCuts.State nested.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial nested.compile.program) state) (terminal : ReadyCuts.Terminal state) :
    ((state.values nested.compile.root).map (cast nested.compile.resultType)).map Subtype.val =
      some (nestedNode.outcome circleKan motiveKan).value :=
  nested.terminal reached terminal

end Example

end Cofree

end NatCubical.Glue.Sections.ScheduledCircleMotive
