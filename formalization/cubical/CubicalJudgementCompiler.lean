import CubicalFormationCompiler
import CubicalScheduledKanBox

namespace NatCubical.Glue.Sections.JudgementCompiler

open BoundSides (CubeSub Dimension)
open ScheduledRussellProducts (Small)

abbrev ValueAt {family : Presheaf.{0}} {d : Nat} (value : family.At d) :=
  {actual : family.At d // actual = value}

abbrev WallAt {family : Presheaf.{0}} {d : Nat} {extent : Extent d} (wall : Wall family extent) :=
  {actual : Wall family extent // actual = wall}

def wallLine (family : Presheaf.{0}) (extent : Extent d) (line : family.At (d+1)) : Wall family extent where
  value sub _ := family.restrict line sub.lift
  natural sub next _ _ := by rw [family.compose, sub.lift_compose]
  congruent same _ _ := family.congruent line same.lift

abbrev Overlap {family : Presheaf.{0}} {d : Nat} {first next : Extent d}
    (left : Wall family first) (right : Wall family next) :=
  ∀ {e} (sub : CubeSub d e) (onFirst : first.holds sub) (onNext : next.holds sub),
    left.value sub onFirst = right.value sub onNext

def wallUnion {family : Presheaf.{0}} {d : Nat} {first next : Extent d}
    (left : Wall family first) (right : Wall family next)
    (test : ∀ {e} (sub : CubeSub d e), Decidable (first.holds sub)) (overlap : Overlap left right) :
    Wall family (first.union next) :=
  @Wall.union _ _ _ _ left right test overlap

mutual

  /-- A checked value derivation at an actual generalized cube. Its
  output index records the selected semantic value at that cube. -/
  inductive Value : (family : Presheaf.{0}) → {d : Nat} → family.At d → Type 1
    | given (value : family.At d) : Value family value
    | ready {family : Presheaf.{0}} {value : family.At d} (compiled : ReadyCuts.Rooted (ValueAt value)) :
        Value family value
    | mapped {value : source.At d} (operand : Value source value) (map : Map source target) :
        Value target (map.apply value)
    | restricted {value : family.At d} (operand : Value family value) (sub : CubeSub d e) :
        Value family (family.restrict value sub)
    | app {a : Map domain context} {b : Map codomain domain}
        {fn : (DependentProduct.displayed a b).total.At d} {arg : domain.At d}
        (function : Value (DependentProduct.displayed a b).total fn) (argument : Value domain arg)
        (named : a.apply arg = fn.1) :
        Value codomain (DependentProduct.evaluate fn arg named)
    | pathAt {over : Map family context} {path : PathLine base over} {value : path.displayed.total.At d}
        (operand : Value path.displayed.total value) (argument : Dimension d) :
        Value family (value.2.evaluate argument)
    | comp {cof : Cofibrations} {over : Map family context} {box : Box over d}
        (cap : Value family box.cap) (sides : Walls family box.side)
        (kan : Kan cof over) (allowed : cof.allows box.extent) :
        Value family (kan.compose box allowed)

  /-- The side field may itself be a finite system of independently
  compiled, recursively dependent whole-line values. -/
  inductive Walls : (family : Presheaf.{0}) → {d : Nat} → {extent : Extent d} → Wall family extent → Type 1
    | given (value : Wall family extent) : Walls family value
    | line {line : family.At (d+1)} (operand : Value family line) (extent : Extent d) :
        Walls family (wallLine family extent line)
    | union {family : Presheaf.{0}} {d : Nat} {first next : Extent d}
        {left : Wall family first} {right : Wall family next}
        (firstWalls : Walls family left) (nextWalls : Walls family right)
        (test : ∀ {e} (sub : CubeSub d e), Decidable (first.holds sub)) (overlap : Overlap left right) :
        Walls family (wallUnion left right (fun sub => test sub) overlap)

end

private def readApp {a : Map domain context} {b : Map codomain domain}
    {fn : (DependentProduct.displayed a b).total.At d} {arg : domain.At d}
    (named : a.apply arg = fn.1)
    (function : ValueAt fn) (argument : ValueAt arg) :
    ValueAt (DependentProduct.evaluate fn arg named) :=
  let actualName := (congrArg a.apply argument.property).trans
    (named.trans (congrArg (fun f : (DependentProduct.displayed a b).total.At d => f.1) function.property).symm)
  ⟨DependentProduct.evaluate function.val argument.val actualName,
    DependentProduct.evaluate_eq function.property argument.property actualName named⟩

private def readUnion {family : Presheaf.{0}} {first next : Extent d}
    {left : Wall family first} {right : Wall family next}
    (test : ∀ {e} (sub : CubeSub d e), Decidable (first.holds sub))
    (overlap : Overlap left right) (firstWalls : WallAt left) (nextWalls : WallAt right) :
    WallAt (wallUnion left right test overlap) :=
  let compatible : Overlap firstWalls.val nextWalls.val := fun sub active after =>
    (congrArg (fun wall : Wall family first => wall.value sub active) firstWalls.property).trans
      ((overlap sub active after).trans
        (congrArg (fun wall : Wall family next => wall.value sub after) nextWalls.property).symm)
  ⟨wallUnion firstWalls.val nextWalls.val test compatible, by
    obtain ⟨left, rfl⟩ := firstWalls
    obtain ⟨right, rfl⟩ := nextWalls
    rfl⟩

mutual

  def Value.compile : {family : Presheaf.{0}} → {d : Nat} → {value : family.At d} →
      Value family value → ReadyCuts.Rooted (ValueAt value)
    | _, _, _, .given value => .atom ⟨value, rfl⟩
    | _, _, _, .ready compiled => compiled
    | _, _, _, .mapped operand map => operand.compile.map fun field =>
      ⟨map.apply field.val, congrArg map.apply field.property⟩
    | family, _, _, .restricted operand sub => operand.compile.map fun field =>
      ⟨family.restrict field.val sub, congrArg (fun value => family.restrict value sub) field.property⟩
    | _, _, _, .app function argument named => function.compile.map₂ argument.compile (readApp named)
    | _, _, _, .pathAt operand argument => operand.compile.map fun field =>
      ⟨field.val.2.evaluate argument, congrArg (fun value => value.2.evaluate argument) field.property⟩
    | _, _, _, .comp cap sides kan allowed =>
      let fields : ScheduledKanBox.Fields _ := ⟨cap.compile, sides.compile⟩
      let graph := ScheduledKanBox.compile fields kan allowed
      graph.certified.map fun actual => ⟨actual.val.val,
        (congrArg Subtype.val actual.property).trans
          (congrArg Subtype.val (ScheduledKanBox.compile_canonical fields kan allowed))⟩

  def Walls.compile : {family : Presheaf.{0}} → {d : Nat} → {extent : Extent d} → {wall : Wall family extent} →
      Walls family wall → ReadyCuts.Rooted (WallAt wall)
    | _, _, _, _, .given value => .atom ⟨value, rfl⟩
    | family, _, _, _, .line operand extent => operand.compile.map fun field =>
      ⟨wallLine family extent field.val, congrArg (wallLine family extent) field.property⟩
    | _, _, _, _, .union first next test overlap => first.compile.map₂ next.compile (readUnion test overlap)

end

namespace Value

def unglue {input : DisplayedGlueInput.{0} context} {value : input.normalizedGlueFamily.total.At d}
    (operand : Value input.normalizedGlueFamily.total value) :
    Value input.base.family.total (input.glueData.unglue.apply (input.normalizedGlueEncode.apply value)) :=
  operand.mapped (input.normalizedGlueEncode.thenMap input.glueData.unglue)

def sumFirst {context : Presheaf.{0}} {first : Small.{0} context} {second : Small.{0} first.family.total}
    {value : (first.sigma second).family.total.At d} (operand : Value (first.sigma second).family.total value) :
    Value first.family.total ⟨value.1, value.2.1⟩ :=
  operand.mapped ((first.family.sigmaNested second.family).value.thenMap second.family.projection)

def sumSecond {context : Presheaf.{0}} {first : Small.{0} context} {second : Small.{0} first.family.total}
    {value : (first.sigma second).family.total.At d} (operand : Value (first.sigma second).family.total value) :
    Value second.family.total ⟨⟨value.1, value.2.1⟩, value.2.2⟩ :=
  operand.mapped (first.family.sigmaNested second.family).value

theorem terminal {family : Presheaf.{0}} {value : family.At d} (derivation : Value family value)
    {state : ReadyCuts.State derivation.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial derivation.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values derivation.compile.root).map (cast derivation.compile.resultType)).map Subtype.val = some value :=
  (congrArg (Option.map Subtype.val) (derivation.compile.terminal_value reached terminal)).trans
    (congrArg some derivation.compile.canonical.property)

end Value

structure JudgementResult {context : Presheaf.{0}} {selected : Small.{0} context} {d : Nat}
    (parameter : context.At d) (value : selected.family.total.At d) where
  type : Small.{0} context
  member : type.family.total.At d
  over : type.family.projection.apply member = parameter
  atType : type = selected
  atValue : HEq member value

private def finish {context : Presheaf.{0}} {selected : Small.{0} context}
    {parameter : context.At d} {value : selected.family.total.At d}
    (over : selected.family.projection.apply value = parameter)
    (type : FormationCompiler.Selected selected) (member : ValueAt value) :
    JudgementResult parameter value :=
  let typed := cast (congrArg (fun family : Small.{0} context => family.family.total.At d) type.property.symm) member.val
  ⟨type.val, typed, by obtain ⟨_, rfl⟩ := type; obtain ⟨_, rfl⟩ := member; exact over,
    type.property, by obtain ⟨_, rfl⟩ := type; obtain ⟨_, rfl⟩ := member; rfl⟩

private theorem finish_exact {context : Presheaf.{0}} {selected : Small.{0} context}
    {parameter : context.At d} {value : selected.family.total.At d}
    (over : selected.family.projection.apply value = parameter)
    (type : FormationCompiler.Selected selected) (member : ValueAt value) :
    finish over type member = ⟨selected, value, over, rfl, HEq.rfl⟩ := by
  obtain ⟨_, rfl⟩ := type
  obtain ⟨_, rfl⟩ := member
  rfl

/-- Compile a formed type and a checked value together. The compiler
prepares the type's structural substitutions and retains the index of
the actual member it supplies to the next rule. -/
def compileJudgement {context : Presheaf.{0}} {selected : Small.{0} context}
    {parameter : context.At d} {value : selected.family.total.At d}
    (type : FormationCompiler.Derivation context selected)
    (term : Value selected.family.total value)
    (over : selected.family.projection.apply value = parameter) :
    ReadyCuts.Rooted (JudgementResult parameter value) :=
  type.prepare.compile.map₂ term.compile.lift (fun formed result => finish over formed result.down)

theorem judgement_canonical {context : Presheaf.{0}} {selected : Small.{0} context}
    {parameter : context.At d} {value : selected.family.total.At d}
    (type : FormationCompiler.Derivation context selected)
    (term : Value selected.family.total value)
    (over : selected.family.projection.apply value = parameter) :
    (compileJudgement type term over).canonical = ⟨selected, value, over, rfl, HEq.rfl⟩ := by
  unfold compileJudgement
  rw [ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_lift]
  exact finish_exact over type.prepare.compile.canonical term.compile.canonical

theorem judgement_terminal {context : Presheaf.{0}} {selected : Small.{0} context}
    {parameter : context.At d} {value : selected.family.total.At d}
    (type : FormationCompiler.Derivation context selected)
    (term : Value selected.family.total value)
    (over : selected.family.projection.apply value = parameter)
    {state : ReadyCuts.State (compileJudgement type term over).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileJudgement type term over).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileJudgement type term over
    (state.values graph.root).map (cast graph.resultType) = some ⟨selected, value, over, rfl, HEq.rfl⟩ :=
  ((compileJudgement type term over).terminal_value reached terminal).trans
    (congrArg some (judgement_canonical type term over))

end NatCubical.Glue.Sections.JudgementCompiler
