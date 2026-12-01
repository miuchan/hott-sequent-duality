import CubicalRecipeJudgement
import CubicalPresheafPiKan
import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.CheckedPiComposition

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)
open DependentProduct (ProductBox)
open JudgementCompiler (ValueAt WallAt)

variable {functions arguments target : Language} {functionCode : CodedMap functions target}
  {argumentCode : CodedMap arguments target}
  {context domain codomain : Presheaf.{0}} {a : Map domain context} {b : Map codomain domain}

/-- The function and argument languages interpret over the same actual
parameter map. In particular comparing their written parameter codes
suffices to identify the actual argument's upper fibre. -/
structure Model (functionCode : CodedMap functions target) (argumentCode : CodedMap arguments target)
    (a : Map domain context) (b : Map codomain domain) where
  parameter : Map target.family context
  function : FamilyMap functionCode.map (DependentProduct.displayed a b).projection parameter
  argument : FamilyMap argumentCode.map a parameter

def upperCheck (argumentCode : CodedMap arguments target) (raw : RawBox functions target d)
    (argument : arguments.Code d) : Bool :=
  target.equal (argumentCode.encode argument) (target.rename raw.parameter (CubeSub.close true))

theorem upperCheck_iff (argumentCode : CodedMap arguments target) (raw : RawBox functions target d)
    (argument : arguments.Code d) :
    upperCheck argumentCode raw argument = true ↔
      argumentCode.map.apply (arguments.denote argument) =
        target.family.restrict (target.denote raw.parameter) (CubeSub.close true) := by
  rw [upperCheck, target.equal_iff, argumentCode.sound, target.rename_denote]

theorem upperCheck_reindex (argumentCode : CodedMap arguments target) (raw : RawBox functions target d)
    (argument : arguments.Code d) (accepted : upperCheck argumentCode raw argument = true) (sub : CubeSub d e) :
    upperCheck argumentCode (raw.reindex sub) (arguments.rename argument sub) = true := by
  apply (upperCheck_iff _ _ _).mpr
  change argumentCode.map.apply (arguments.denote (arguments.rename argument sub)) =
    target.family.restrict (target.denote (target.rename raw.parameter sub.lift)) (CubeSub.close true)
  rw [arguments.rename_denote, ← argumentCode.map.natural,
    (upperCheck_iff _ _ _).mp accepted, target.rename_denote, Box.end_restrict]

theorem upperCheck_iff_actual (model : Model functionCode argumentCode a b)
    (raw : RawBox functions target d) (argument : arguments.Code d)
    (reflects : ∀ {e} {first next : target.family.At e},
      model.parameter.apply first = model.parameter.apply next → first = next) :
    upperCheck argumentCode raw argument = true ↔
      a.apply (model.argument.value.apply (arguments.denote argument)) =
        context.restrict (model.parameter.apply (target.denote raw.parameter)) (CubeSub.close true) := by
  rw [upperCheck_iff, model.argument.over, model.parameter.natural]
  exact ⟨congrArg model.parameter.apply, reflects⟩

structure Input (functionCode : CodedMap functions target) (argumentCode : CodedMap arguments target)
    (raw : RawBox functions target d) (argument : arguments.Code d) where
  box : RawBox.Checked functionCode raw
  atUpper : upperCheck argumentCode raw argument = true

def check (functionCode : CodedMap functions target) (argumentCode : CodedMap arguments target)
    (raw : RawBox functions target d) (argument : arguments.Code d) :
    Option (Input functionCode argumentCode raw argument) :=
  if upper : upperCheck argumentCode raw argument = true then
    (raw.checkBox functionCode).map fun box => ⟨box, upper⟩
  else none

theorem check_accepted (functionCode : CodedMap functions target) (argumentCode : CodedMap arguments target)
    (raw : RawBox functions target d) (argument : arguments.Code d) :
    (check functionCode argumentCode raw argument).isSome = true ↔
      RawBox.Valid functionCode raw ∧ upperCheck argumentCode raw argument = true := by
  unfold check
  split
  · rw [Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]
    simp_all
  · simp_all

theorem check_reindex (functionCode : CodedMap functions target) (argumentCode : CodedMap arguments target)
    (raw : RawBox functions target d) (argument : arguments.Code d)
    (accepted : (check functionCode argumentCode raw argument).isSome = true) (sub : CubeSub d e) :
    (check functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)).isSome = true := by
  obtain ⟨written, upper⟩ := (check_accepted functionCode argumentCode raw argument).mp accepted
  exact (check_accepted _ _ _ _).mpr ⟨written.reindex sub, upperCheck_reindex _ _ _ upper sub⟩

namespace Input

variable {raw : RawBox functions target d} {argument : arguments.Code d}
  (input : Input functionCode argumentCode raw argument)
  (model : Model functionCode argumentCode a b)

def functionBox : ProductBox a b d := model.function.mapBox input.box.box

def upperArgument (_input : Input functionCode argumentCode raw argument)
    (model : Model functionCode argumentCode a b) : domain.At d := model.argument.value.apply (arguments.denote argument)

theorem argument_at : a.apply (input.upperArgument model) = (input.functionBox model).upper := by
  refine (model.argument.over _).trans ?_
  have coded := (upperCheck_iff argumentCode raw argument).mp input.atUpper
  change _ = (model.function.mapBox input.box.box).upper
  rw [← model.function.mapBox_upper]
  apply congrArg model.parameter.apply
  simpa only [Box.upper, input.box.parameter_exact] using coded

theorem functionBox_reindex (sub : CubeSub d e)
    (pulled : Input functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)) :
    pulled.functionBox model = (input.functionBox model).pull sub :=
  (congrArg model.function.mapBox (input.box.reindex_box sub pulled.box)).trans
    (model.function.mapBox_pull input.box.box sub).symm

theorem upperArgument_reindex (sub : CubeSub d e)
    (pulled : Input functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)) :
    pulled.upperArgument model = domain.restrict (input.upperArgument model) sub := by
  simp only [upperArgument, arguments.rename_denote, model.argument.value.natural]

private def replaceFields {box : Box functionCode.map d} (cap : ValueAt box.cap) (wall : WallAt box.side) :
    Box functionCode.map d where
  parameter := box.parameter
  extent := box.extent
  cap := cap.val
  side := wall.val
  capAt := (congrArg functionCode.map.apply cap.property).trans box.capAt
  sideAt sub active := by rw [wall.property]; exact box.sideAt sub active
  lower sub active := by rw [wall.property, cap.property]; exact box.lower sub active

private theorem replaceFields_exact {box : Box functionCode.map d}
    (cap : ValueAt box.cap) (wall : WallAt box.side) : replaceFields cap wall = box := by
  obtain ⟨_, rfl⟩ := cap
  obtain ⟨_, rfl⟩ := wall
  rfl

def functionGraph : ReadyCuts.Rooted {box : ProductBox a b d // box = input.functionBox model} :=
  input.box.cap.compile.map₂ input.box.sides.compile fun cap wall =>
    ⟨model.function.mapBox (replaceFields cap wall),
      congrArg model.function.mapBox (replaceFields_exact cap wall)⟩

def argumentGraph : ReadyCuts.Rooted (ValueAt (family := domain) (input.upperArgument model)) :=
  (arguments.derivation argument).compile.map fun value =>
    ⟨model.argument.value.apply value.val, congrArg model.argument.value.apply value.property⟩

variable (domainKan : Kan Cofibrations.original a) (codomainKan : Kan Cofibrations.original b)

def backwardLine :=
  DependentProduct.argumentLine domainKan (input.functionBox model) (input.upperArgument model)
    (input.argument_at model)

/-- The whole backward argument filler is computed in its own node. -/
def backwardGraph : ReadyCuts.Rooted (ValueAt (family := domain) (input.backwardLine model domainKan)) :=
  (input.argumentGraph model).map fun member =>
    ⟨DependentProduct.argumentLine domainKan (input.functionBox model) member.val
      ((congrArg a.apply member.property).trans (input.argument_at model)), by
        obtain ⟨_, rfl⟩ := member
        rfl⟩

def evaluatedBox :=
  DependentProduct.codomainBox domainKan (input.functionBox model) (input.upperArgument model)
    (input.argument_at model)

/-- The codomain cap and whole wall are obtained by evaluation along
the same backward filler read from the earlier graph node. -/
def evaluatedGraph : ReadyCuts.Rooted {box : Box b d // box = input.evaluatedBox model domainKan} :=
  (input.functionGraph model).map₂ (input.backwardGraph model domainKan) fun function line =>
    ⟨DependentProduct.evaluateBox function.val line.val
      ((congrArg a.apply line.property).trans
        ((domainKan.lineBackwardFill_at _ _ (input.argument_at model)).trans
          (congrArg Box.parameter function.property).symm)), by
        obtain ⟨_, rfl⟩ := function
        obtain ⟨_, rfl⟩ := line
        rfl⟩

def result : codomain.At d :=
  DependentProduct.pointwise domainKan codomainKan (input.functionBox model) input.box.allowed
    (input.upperArgument model) (input.argument_at model)

theorem result_at : b.apply (input.result model domainKan codomainKan) = input.upperArgument model :=
  DependentProduct.pointwise_at domainKan codomainKan _ _ _ _

/-- The resulting program retains the actual codomain member at the
written upper argument. Every intermediate graph is checked against the
same written table and is independent of topological scheduling. -/
def compile : ReadyCuts.Rooted {value : codomain.At d // b.apply value = input.upperArgument model} :=
  (input.evaluatedGraph model domainKan).map fun box =>
    ⟨codomainKan.compose box.val (box.property.symm ▸ input.box.allowed),
      ((codomainKan.atUpper box.val _).trans (congrArg Box.upper box.property)).trans
        (domainKan.lineBackwardFill_upper _ _ (input.argument_at model))⟩

theorem compile_canonical : (input.compile model domainKan codomainKan).canonical.val =
    input.result model domainKan codomainKan := by
  unfold compile
  rw [ReadyCuts.Rooted.canonical_map]
  exact codomainKan.compose_equal (input.evaluatedGraph model domainKan).canonical.property _ _

theorem compile_terminal {state : ReadyCuts.State (input.compile model domainKan codomainKan).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (input.compile model domainKan codomainKan).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := input.compile model domainKan codomainKan
    ((state.values graph.root).map (cast graph.resultType)).map Subtype.val =
      some (input.result model domainKan codomainKan) := by
  change _ = some _
  rw [(input.compile model domainKan codomainKan).terminal_value reaches terminal, Option.map_some,
    input.compile_canonical]

private theorem pointwise_congr {first next : ProductBox a b e} (equal : first = next)
      {old newValue : domain.At e} (values : old = newValue)
      (firstAllowed : Cofibrations.original.allows first.extent)
      (nextAllowed : Cofibrations.original.allows next.extent)
      (firstAt : a.apply old = first.upper) (nextAt : a.apply newValue = next.upper) :
      DependentProduct.pointwise domainKan codomainKan first firstAllowed old firstAt =
        DependentProduct.pointwise domainKan codomainKan next nextAllowed newValue nextAt := by
    subst next
    subst newValue
    rfl
theorem evaluatedBox_reindex (sub : CubeSub d e)
    (pulled : Input functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)) :
    (input.evaluatedBox model domainKan).pull sub = pulled.evaluatedBox model domainKan := by
  have boxEqual := input.functionBox_reindex model sub pulled
  have argumentEqual := input.upperArgument_reindex model sub pulled
  have localAt : a.apply (domain.restrict (input.upperArgument model) sub) =
      ((input.functionBox model).pull sub).upper :=
    (congrArg a.apply argumentEqual.symm).trans
      ((pulled.argument_at model).trans (congrArg Box.upper boxEqual))
  refine (DependentProduct.codomainBox_pull domainKan (input.functionBox model)
    (input.upperArgument model) (input.argument_at model) sub localAt).trans ?_
  have congruent {first next : ProductBox a b e} (same : first = next)
      {old newValue : domain.At e} (values : old = newValue)
      (firstAt : a.apply old = first.upper) (nextAt : a.apply newValue = next.upper) :
      DependentProduct.codomainBox domainKan first old firstAt =
        DependentProduct.codomainBox domainKan next newValue nextAt := by
    subst next
    subst newValue
    rfl
  exact congruent boxEqual.symm argumentEqual.symm _ _

theorem backwardLine_reindex (sub : CubeSub d e)
    (pulled : Input functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)) :
    domain.restrict (input.backwardLine model domainKan) sub.lift = pulled.backwardLine model domainKan :=
  congrArg Box.parameter (input.evaluatedBox_reindex model domainKan sub pulled)

theorem result_reindex (sub : CubeSub d e)
    (pulled : Input functionCode argumentCode (raw.reindex sub) (arguments.rename argument sub)) :
    codomain.restrict (input.result model domainKan codomainKan) sub =
      pulled.result model domainKan codomainKan :=
  (codomainKan.natural (input.evaluatedBox model domainKan) input.box.allowed sub).trans
    (codomainKan.compose_equal (input.evaluatedBox_reindex model domainKan sub pulled) _ _)

private theorem pull_identity (box : ProductBox a b d) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change context.restrict box.parameter CubeSub.identity.lift = box.parameter
    rw [cube_lift_identity, context.identity]
  · apply Extent.ext_holds
    intro e sub
    change box.extent.holds (CubeSub.identity.thenDo sub) ↔ box.extent.holds sub
    rw [cube_left_identity]
  · exact (DependentProduct.displayed a b).total.identity box.cap
  · intro e sub before after
    exact box.side.value_congr (cube_left_identity sub) before after

/-- Application of the actual chosen product composite is the checked
codomain computation, in the fibre of the written upper argument. -/
theorem result_is_application :
    let fn := (DependentProduct.kan domainKan codomainKan).compose (input.functionBox model) input.box.allowed
    input.result model domainKan codomainKan =
      DependentProduct.evaluate fn (input.upperArgument model) (input.argument_at model) := by
  change _ = DependentProduct.pointwise domainKan codomainKan ((input.functionBox model).pull CubeSub.identity) _
    (input.upperArgument model) _
  exact pointwise_congr domainKan codomainKan (pull_identity (input.functionBox model)).symm rfl _ _ _ _

def writtenUpper (row : Row functions d) (sub : CubeSub d e) :
    (DependentProduct.displayed a b).total.At e :=
  let product := (DependentProduct.displayed a b).total
  product.restrict (product.restrict (model.function.value.apply (functions.denote row.line)) sub.lift)
    (CubeSub.close true)

theorem composedFunction_onRow (row : Row functions d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    (DependentProduct.displayed a b).total.restrict
      ((DependentProduct.kan domainKan codomainKan).compose (input.functionBox model) input.box.allowed) sub =
      writtenUpper model row sub := by
  have present : (input.functionBox model).extent.holds sub :=
    (input.box.extent_exact sub).mpr ⟨row, listed, active⟩
  have equal := (DependentProduct.kan domainKan codomainKan).onSide (input.functionBox model) input.box.allowed sub present
  change _ = (DependentProduct.displayed a b).total.restrict
    (model.function.value.apply (input.box.box.side.value sub present)) (CubeSub.close true) at equal
  rw [input.box.row_exact sub present row listed active] at equal
  change _ = (DependentProduct.displayed a b).total.restrict
    (model.function.value.apply (functions.family.restrict (functions.denote row.line) sub.lift))
    (CubeSub.close true) at equal
  exact equal.trans (congrArg
    (fun member => (DependentProduct.displayed a b).total.restrict member (CubeSub.close true))
    (model.function.value.natural (functions.denote row.line) sub.lift).symm)

theorem writtenUpperArgumentAt (domainKan : Kan Cofibrations.original a)
    (codomainKan : Kan Cofibrations.original b) (row : Row functions d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    a.apply (domain.restrict (input.upperArgument model) sub) = (writtenUpper model row sub).1 :=
  (a.natural (input.upperArgument model) sub).symm.trans
    ((congrArg (fun x => context.restrict x sub) (input.argument_at model)).trans
      (congrArg Sigma.fst (input.composedFunction_onRow model domainKan codomainKan row listed sub active)))

/-- On each active written side, the checked computation restricts to
application of exactly that side's upper function to the reindexed argument. -/
theorem result_onRow (row : Row functions d) (listed : row ∈ raw.rows) (sub : CubeSub d e)
    (active : (Extent.formula row.guard).holds sub) :
    codomain.restrict (input.result model domainKan codomainKan) sub =
      DependentProduct.evaluate (writtenUpper model row sub)
        (domain.restrict (input.upperArgument model) sub)
        (input.writtenUpperArgumentAt model domainKan codomainKan row listed sub active) := by
  rw [input.result_is_application model domainKan codomainKan]
  let fn := (DependentProduct.kan domainKan codomainKan).compose (input.functionBox model) input.box.allowed
  have pulledAt : a.apply (domain.restrict (input.upperArgument model) sub) =
      ((DependentProduct.displayed a b).total.restrict fn sub).1 :=
    (a.natural (input.upperArgument model) sub).symm.trans
      (congrArg (fun x => context.restrict x sub) (input.argument_at model))
  exact (DependentProduct.evaluate_natural fn _ _ sub pulledAt).trans
    (DependentProduct.evaluate_eq (input.composedFunction_onRow model domainKan codomainKan row listed sub active)
      rfl pulledAt _)

end Input

def checkAndCompile (model : Model functionCode argumentCode a b)
    (domainKan : Kan Cofibrations.original a) (codomainKan : Kan Cofibrations.original b)
    (raw : RawBox functions target d) (argument : arguments.Code d) :
    Option ((input : Input functionCode argumentCode raw argument) ×
      ReadyCuts.Rooted {value : codomain.At d // b.apply value = input.upperArgument model}) :=
  (check functionCode argumentCode raw argument).map fun input => ⟨input, input.compile model domainKan codomainKan⟩

theorem checkAndCompile_accepted (model : Model functionCode argumentCode a b)
    (domainKan : Kan Cofibrations.original a) (codomainKan : Kan Cofibrations.original b)
    (raw : RawBox functions target d) (argument : arguments.Code d) :
    (checkAndCompile model domainKan codomainKan raw argument).isSome = true ↔
      RawBox.Valid functionCode raw ∧ upperCheck argumentCode raw argument = true := by
  rw [checkAndCompile, Option.isSome_map, check_accepted]

namespace Example

open BoundSides (Dimension)
open NormalCodeComparison (Recipe View)
open RecipeJudgement (language presheaf)
open ScheduledCircleMotive.Cofree.Example (circleProjection motiveProjection circleKan motiveKan)

private abbrev exampleMap : CodedMap language language where
  map := Map.identityMap presheaf
  encode code := code
  sound _ := rfl

private theorem observe_congruent (member : presheaf.At d)
    {first next : CubeSub d 1} (same : CubeEquivalent first next) :
    RecipeJudgement.observe member first = RecipeJudgement.observe member next :=
  Quotient.inductionOn member fun recipe => RecipeJudgement.read_congruent recipe same

private def observeAt (member : presheaf.At d) (sub : CubeSub d e)
    (probe : (representable e).At 1) : View 1 :=
  Quot.lift (fun query => RecipeJudgement.observe member (sub.thenDo query))
    (fun _ _ same => observe_congruent member (same.before sub)) probe

private def isMarked : View 1 → Bool
  | .atom 1 => true
  | _ => false

private abbrev Grade (flag : Bool) := Fin (if flag then 2 else 1)

private def payload : (flag : Bool) → View 1 → Grade flag
  | false, _ => 0
  | true, value => if isMarked value then 1 else 0

private def interpretation : Model exampleMap exampleMap circleProjection motiveProjection where
  parameter := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
  argument := {
    value := {
      apply := fun member probe => isMarked (observeAt member CubeSub.identity probe)
      natural := by
        intro d e member sub
        funext probe
        induction probe using Quot.ind with
        | mk query =>
          change isMarked (RecipeJudgement.observe member (CubeSub.identity.thenDo (sub.thenDo query))) =
            isMarked (RecipeJudgement.observe (presheaf.restrict member sub) (CubeSub.identity.thenDo query))
          rw [cube_left_identity, cube_left_identity, RecipeJudgement.observe_restrict] }
    over _ := rfl }
  function := {
    value := {
      apply := fun member => ⟨(fun _ => PUnit.unit), {
        apply := fun sub arg _ probe => ⟨arg probe, payload (arg probe) (observeAt member sub probe)⟩
        atArgument := fun _ _ _ => rfl
        natural := by
          intro e f sub arg fit next after
          funext probe
          induction probe using Quot.ind with
          | mk query =>
            change (⟨arg (Quot.mk _ (next.thenDo query)), payload _ (RecipeJudgement.observe member
              (sub.thenDo (next.thenDo query)))⟩ : Sigma Grade) =
                ⟨arg (Quot.mk _ (next.thenDo query)), payload _ (RecipeJudgement.observe member
                  ((sub.thenDo next).thenDo query))⟩
            rw [cube_compose]
        congruent := by
          intro e sub next same arg fit after
          funext probe
          induction probe using Quot.ind with
          | mk query =>
            change (⟨arg (Quot.mk _ query), payload _ (RecipeJudgement.observe member
              (sub.thenDo query))⟩ : Sigma Grade) = ⟨arg (Quot.mk _ query), payload _
                (RecipeJudgement.observe member (next.thenDo query))⟩
            rw [observe_congruent member (same.after query)] }⟩
      natural := by
        intro d e member sub
        refine Sigma.ext ?_ ?_
        · rfl
        apply heq_of_eq
        apply DependentProduct.Section.ext
        intro f later arg fit
        funext probe
        induction probe using Quot.ind with
        | mk query =>
          change (⟨arg (Quot.mk _ query), payload _ (RecipeJudgement.observe member
            ((sub.thenDo later).thenDo query))⟩ : Sigma Grade) = ⟨arg (Quot.mk _ query), payload _
              (RecipeJudgement.observe (presheaf.restrict member sub) (later.thenDo query))⟩
          rw [RecipeJudgement.observe_restrict, cube_compose] }
    over _ := rfl }

private def low : Recipe d := .fixed (.atom 0)
private def high : Recipe d := .fixed (.atom 1)
private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true
private def time : Dimension 3 := .literal 0 true
private def timeCode : Recipe 3 := .choose (.face time) high low

private def rowI : Row language 2 := ⟨i.neg, timeCode⟩
private def rowJ : Row language 2 := ⟨j.neg, timeCode⟩
private def conflicting : Row language 2 := ⟨j.neg, low⟩
private def checkedRaw : RawBox language language 2 := ⟨timeCode, low, [rowI, rowJ]⟩
private def conflictingRaw : RawBox language language 2 := ⟨timeCode, low, [rowI, conflicting]⟩

private def reverse : CubeSub 2 2 :=
  Fin.cases (.literal 0 false) (fun _ => .literal 1 true)

#guard (check exampleMap exampleMap checkedRaw high).isSome
#guard !(check exampleMap exampleMap checkedRaw low).isSome
#guard !(check exampleMap exampleMap conflictingRaw high).isSome
#guard (check exampleMap exampleMap (checkedRaw.reindex reverse) (language.rename high reverse)).isSome

private theorem endpointCode (endpoint : Bool) :
    presheaf.restrict (RecipeJudgement.denote timeCode) (CubeSub.close endpoint) =
      RecipeJudgement.denote (if endpoint then high else low) := by
  cases endpoint <;> rw [RecipeJudgement.restrict_denote] <;>
    apply (RecipeJudgement.denote_eq_iff _ _).mpr <;> intro e sub <;> rw [Recipe.read_reindex] <;> rfl

private theorem writtenLine {row : Row language 2} (written : row ∈ checkedRaw.rows) :
    row.line = timeCode := by
  simp only [checkedRaw, List.mem_cons, List.not_mem_nil, or_false] at written
  rcases written with rfl | rfl <;> rfl

private theorem checkedValid : RawBox.Valid exampleMap checkedRaw := by
  constructor
  · exact (endpointCode false).symm
  · intro row listed e sub active
    change presheaf.restrict (presheaf.restrict (RecipeJudgement.denote row.line) sub.lift)
      (CubeSub.close false) = presheaf.restrict (RecipeJudgement.denote low) sub
    rw [writtenLine listed]
    exact (Box.end_restrict (RecipeJudgement.denote timeCode) sub false).symm.trans
      (congrArg (fun member => presheaf.restrict member sub) (endpointCode false))
  · intro row listed e sub active
    simp only [writtenLine listed]
    rfl
  · refine .cons ?_ (.cons ?_ .nil)
    · intro row written e sub before after
      have same : row = rowJ := by simpa using written
      subst row
      rfl
    · simp

private def checked : Input exampleMap exampleMap checkedRaw high :=
  ⟨checkedRaw.certify exampleMap ((checkedRaw.check_iff _).mpr checkedValid),
    (upperCheck_iff _ _ _).mpr (endpointCode true).symm⟩

theorem properExterior : ¬ (checked.functionBox interpretation).extent.holds CubeSub.identity := by
  intro present
  obtain ⟨row, listed, active⟩ := (checked.box.extent_exact CubeSub.identity).mp present
  simp only [checkedRaw, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl <;> contradiction

private def activeProbe : CubeSub 2 1 := Fin.cases .bottom (fun _ => .literal 0 true)

private noncomputable def selected := checked.result interpretation circleKan motiveKan

/-- On the written side the upper function evaluates to the nonzero
member of the two-element fibre over the true argument. -/
theorem selectedUpperFibre : selected (Quot.mk _ activeProbe) = ⟨true, 1⟩ := by
  have restriction := checked.result_onRow interpretation circleKan motiveKan rowI
    (by simp [checkedRaw]) activeProbe (by rfl)
  have probe := congrFun restriction (Quot.mk _ (CubeSub.identity : CubeSub 1 1))
  change selected (Quot.mk _ (activeProbe.thenDo CubeSub.identity)) = _ at probe
  rw [cube_right_identity] at probe
  exact probe

theorem terminalUpperFibre
    {state : ReadyCuts.State (checked.compile interpretation circleKan motiveKan).program}
    (reaches : ReadyCuts.Reaches
      (ReadyCuts.initial (checked.compile interpretation circleKan motiveKan).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := checked.compile interpretation circleKan motiveKan
    (((state.values graph.root).map (cast graph.resultType)).map Subtype.val).map
      (fun member => member (Quot.mk _ activeProbe)) = some ⟨true, 1⟩ := by
  have computed := checked.compile_terminal interpretation circleKan motiveKan reaches terminal
  change _ = _
  rw [computed, Option.map_some]
  exact congrArg some selectedUpperFibre

end Example
end NatCubical.Glue.Sections.CheckedPiComposition
