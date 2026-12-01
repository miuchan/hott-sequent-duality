import CubicalGuardedReadback
import CubicalNeutralSpines
import CubicalRussellUaTransport
import ReadyCutRooted
import CubicalLiftedBoxes
import CubicalPresheafNatElimination
import CubicalJudgementCompiler

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub)
open GuardedReadback (Neutral)
open Russell.UATransport (intervalProduct)

/-- Mixed telescope formation keeps the actual context extension, and
counts only term variables in the ordinary de Bruijn indices. -/
inductive Telescope : Presheaf.{0} → Nat → Type 1
  | empty (parameters : Presheaf.{0}) : Telescope parameters 0
  | term {context : Presheaf.{0}} (earlier : Telescope context count)
      (type : Fibrant.{0,0} context) : Telescope type.family.total (count+1)
  | dimension {context : Presheaf.{0}} (earlier : Telescope context count) :
      Telescope (intervalProduct context) count
  | face {context : Presheaf.{0}} (earlier : Telescope context count) (guard : Face context) :
      Telescope guard.context count

def forgetDimension (context : Presheaf.{0}) : Map (intervalProduct context) context :=
  ⟨Prod.fst, fun _ _ => rfl⟩

def forgetFace {context : Presheaf.{0}} (guard : Face context) : Map guard.context context :=
  ⟨Subtype.val, fun _ _ => rfl⟩

structure Field (context : Presheaf.{0}) where
  prefixContext : Presheaf.{0}
  type : Fibrant.{0,0} prefixContext
  parameter : Map context prefixContext
  member : Map context type.family.total
  atParameter : ∀ {d} (environment : context.At d), type.family.projection.apply (member.apply environment) =
    parameter.apply environment

namespace Field

variable {context : Presheaf.{0}} (field : Field context)

def pull {source : Presheaf.{0}} (change : Map source context) : Field source where
  prefixContext := field.prefixContext
  type := field.type
  parameter := change.thenMap field.parameter
  member := change.thenMap field.member
  atParameter environment := field.atParameter (change.apply environment)

/-- A variable's type in the whole context is its original type
reindexed along the exact dependency projection. -/
def inContext : Fibrant.{0,0} context := field.type.reindex field.parameter

theorem inContext_pull {source : Presheaf.{0}} (change : Map source context) :
    (field.pull change).inContext = field.inContext.reindex change :=
  (field.type.reindex_compose field.parameter change).symm

/-- Interpret the variable as a section in its reindexed displayed type. -/
def sectionMap : Map context field.inContext.family.total where
  apply value := (field.type.family.reindexLift field.parameter).lift value (field.member.apply value) (field.atParameter value)
  natural value sub := by
    let comparison := field.type.family.reindexFamilyMap field.parameter
    let lift := field.type.family.reindexLift field.parameter
    let atBase := field.atParameter value
    have moved := lift.value_lift_natural value (field.member.apply value) atBase sub
      ((field.type.family.projection.natural (field.member.apply value) sub).symm.trans
        ((congrArg (fun parameter => field.prefixContext.restrict parameter sub) atBase).trans
          (field.parameter.natural value sub)))
    apply lift.ext
    · exact (congrArg field.inContext.family.projection.apply moved).trans
        ((lift.lift_parameter _ _ _).trans (lift.lift_parameter _ _ _).symm)
    · exact (congrArg comparison.value.apply moved).trans
        ((lift.lift_value _ _ _).trans ((field.member.natural value sub).trans (lift.lift_value _ _ _).symm))

theorem sectionMap_over (environment : context.At d) :
    field.inContext.family.projection.apply (field.sectionMap.apply environment) = environment :=
  (field.type.family.reindexLift field.parameter).lift_parameter environment
    (field.member.apply environment) (field.atParameter environment)

theorem sectionMap_restrict (environment : context.At d) (sub : CubeSub d e) :
    field.inContext.family.total.restrict (field.sectionMap.apply environment) sub =
      field.sectionMap.apply (context.restrict environment sub) :=
  field.sectionMap.natural environment sub

def compile {d : Nat} (environment : ReadyCuts.Rooted (context.At d)) :
    ReadyCuts.Rooted (field.inContext.family.total.At d) :=
  environment.map field.sectionMap.apply

theorem compile_canonical {d : Nat} (environment : ReadyCuts.Rooted (context.At d)) :
    (field.compile environment).canonical = field.sectionMap.apply environment.canonical :=
  ReadyCuts.Rooted.canonical_map _ _

/-- A freshly reflected variable has its finite spine on the dormant
branch. Where the environment exposes it, use the actual projection. -/
def guarded (index : Nat) (environment : context.At d) (exposure : GeneratedGuard d) :
    Neutral NeutralSpines.presheaf field.type.family.projection (field.parameter.apply environment) where
  spine := ⟨index, []⟩
  guard := exposure
  onGuard :=
    { value := fun sub _ => field.member.apply (context.restrict environment sub)
      atParameter := fun sub _ => (field.atParameter (context.restrict environment sub)).trans
        (field.parameter.natural environment sub).symm
      natural := fun sub next _ _ => (field.member.natural (context.restrict environment sub) next).trans
        (congrArg field.member.apply (context.compose environment sub next))
      congruent := fun same _ _ => congrArg field.member.apply (context.congruent environment same) }

theorem guarded_read_pull (index : Nat) (environment : context.At d) (exposure : GeneratedGuard d)
    (sub : BoundSides.CubeSub d e) (next : BoundSides.CubeSub e f) :
    (field.guarded index (context.restrict environment sub) ((exposure.reindex sub).canonical .top)).read next =
      (field.guarded index environment exposure).read (sub.thenDo next) := by
  have test :
      ((exposure.reindex sub).canonical .top).extent.holds next ↔ exposure.extent.holds (sub.thenDo next) := by
    rw [Neutral.canonical_extent, GeneratedGuard.extent_reindex]
  by_cases active : exposure.extent.holds (sub.thenDo next)
  · exact ((field.guarded index (context.restrict environment sub) ((exposure.reindex sub).canonical .top)).read_active
      next (test.mpr active)).trans
      ((congrArg (fun target => Sum.inr (field.member.apply target)) (context.compose environment sub next)).trans
        ((field.guarded index environment exposure).read_active (sub.thenDo next) active).symm)
  · exact ((field.guarded index (context.restrict environment sub) ((exposure.reindex sub).canonical .top)).read_dormant
      next (fun seen => active (test.mp seen))).trans
      ((field.guarded index environment exposure).read_dormant (sub.thenDo next) active).symm

end Field

namespace Telescope

def field : {context : Presheaf.{0}} → {count : Nat} → Telescope context count → Fin count → Field context
  | _, _, .empty _, index => Fin.elim0 index
  | _, _, .term earlier type, index =>
    Fin.cases
      { prefixContext := _
        type := type
        parameter := type.family.projection
        member := Map.identityMap type.family.total
        atParameter := fun _ => rfl }
      (fun oldIndex => (earlier.field oldIndex).pull type.family.projection) index
  | _, _, .dimension earlier, index => (earlier.field index).pull (forgetDimension _)
  | _, _, .face earlier guard, index => (earlier.field index).pull (forgetFace guard)

/-- The reflected variables of the identity environment. Geometry
changes their actual typed parameters without consuming term indices. -/
def reflect {context : Presheaf.{0}} (telescope : Telescope context count) (environment : context.At d)
    (index : Fin count) :
    Neutral NeutralSpines.presheaf (telescope.field index).type.family.projection
      ((telescope.field index).parameter.apply environment) :=
  (telescope.field index).guarded index.val environment (.face .bottom)

theorem reflect_read {context : Presheaf.{0}} (telescope : Telescope context count) (environment : context.At d)
    (index : Fin count) (sub : BoundSides.CubeSub d e) :
    (telescope.reflect environment index).read sub = .inl ⟨index.val, []⟩ := by
  exact (telescope.reflect environment index).read_dormant sub (fun impossible => Bool.noConfusion impossible)

end Telescope

abbrev CertifiedEnv {context : Presheaf.{0}} {d : Nat} (environment : context.At d) :=
  {actual : context.At d // actual = environment}

/-- Compile an environment in declaration order. Each term field uses
the actual preceding environment as its type index. -/
inductive Assignment : {context : Presheaf.{0}} → {count : Nat} → Telescope context count →
    {d : Nat} → context.At d → Type 1
  | parameters {context : Presheaf.{0}} {environment : context.At d}
      (value : ReadyCuts.Rooted (CertifiedEnv environment)) : Assignment (.empty context) environment
  | term {context : Presheaf.{0}} {earlier : Telescope context count} {type : Fibrant.{0,0} context}
      {environment : context.At d} {value : type.family.fibre environment}
      (before : Assignment earlier environment) (next : ReadyCuts.Rooted {actual // actual = value}) :
      Assignment (.term earlier type) ⟨environment, value⟩
  | dimension {context : Presheaf.{0}} {earlier : Telescope context count} {environment : context.At d}
      {value : (representable 1).At d}
      (before : Assignment earlier environment) (coordinate : ReadyCuts.Rooted (CertifiedEnv value)) :
      Assignment (.dimension earlier) (environment, value)
  | face {context : Presheaf.{0}} {earlier : Telescope context count} {guard : Face context}
      {environment : context.At d} (before : Assignment earlier environment) (active : guard.holds environment) :
      Assignment (.face earlier guard) ⟨environment, active⟩

private def packTerm {context : Presheaf.{0}} {type : Fibrant.{0,0} context} {environment : context.At d}
    {value : type.family.fibre environment} (actual : CertifiedEnv environment) (term : {x // x = value}) :
    CertifiedEnv (context := type.family.total) ⟨environment, value⟩ :=
  ⟨⟨actual.val, cast (congrArg type.family.fibre actual.property.symm) term.val⟩, by
    obtain ⟨_, rfl⟩ := actual
    obtain ⟨_, rfl⟩ := term
    rfl⟩

namespace Assignment

def compile : {context : Presheaf.{0}} → {count : Nat} → {telescope : Telescope context count} →
    {d : Nat} → {environment : context.At d} → Assignment telescope environment → ReadyCuts.Rooted (CertifiedEnv environment)
  | _, _, _, _, _, .parameters value => value
  | _, _, _, _, _, .term (type := type) before next => before.compile.map₂ next (packTerm (type := type))
  | _, _, _, _, _, .dimension before next => before.compile.map₂ next fun pref coordinate =>
    ⟨(pref.val, coordinate.val), Prod.ext pref.property coordinate.property⟩
  | _, _, _, _, _, .face before active => before.compile.map fun pref =>
    ⟨⟨pref.val, pref.property.symm ▸ active⟩, Subtype.ext pref.property⟩

def pull : {context : Presheaf.{0}} → {count : Nat} → {telescope : Telescope context count} →
    {d : Nat} → {environment : context.At d} → Assignment telescope environment → (sub : CubeSub d e) →
    Assignment telescope (context.restrict environment sub)
  | context, _, _, _, _, .parameters value, sub => .parameters (value.map fun actual =>
    ⟨context.restrict actual.val sub, congrArg (fun target => context.restrict target sub) actual.property⟩)
  | _, _, _, _, _, .term (type := type) before next, sub => .term (before.pull sub) (next.map fun value =>
    ⟨type.family.restrict value.val sub, congrArg (fun witness => type.family.restrict witness sub) value.property⟩)
  | _, _, _, _, _, .dimension before coordinate, sub => .dimension (before.pull sub) (coordinate.map fun value =>
    ⟨(representable 1).restrict value.val sub, congrArg (fun argument => (representable 1).restrict argument sub) value.property⟩)
  | _, _, _, _, _, .face (guard := guard) before active, sub => .face (before.pull sub) (guard.stable active sub)

theorem compile_pull {context : Presheaf.{0}} {telescope : Telescope context count}
    {environment : context.At d} (assignment : Assignment telescope environment) (sub : CubeSub d e) :
    (assignment.pull sub).compile.canonical.val = context.restrict assignment.compile.canonical.val sub :=
  (assignment.pull sub).compile.canonical.property.trans
    (congrArg (fun value => context.restrict value sub) assignment.compile.canonical.property).symm

def compileVariable {context : Presheaf.{0}} {telescope : Telescope context count} {environment : context.At d}
    (assignment : Assignment telescope environment) (index : Fin count) :
    ReadyCuts.Rooted ((telescope.field index).inContext.family.total.At d) :=
  assignment.compile.map (fun actual => (telescope.field index).sectionMap.apply actual.val)

theorem compileVariable_canonical {context : Presheaf.{0}} {telescope : Telescope context count}
    {environment : context.At d} (assignment : Assignment telescope environment) (index : Fin count) :
    (assignment.compileVariable index).canonical = (telescope.field index).sectionMap.apply environment := by
  rw [compileVariable, ReadyCuts.Rooted.canonical_map, assignment.compile.canonical.property]

theorem compileVariable_pull {context : Presheaf.{0}} {telescope : Telescope context count}
    {environment : context.At d} (assignment : Assignment telescope environment) (index : Fin count)
    (sub : CubeSub d e) :
    ((assignment.pull sub).compileVariable index).canonical =
      (telescope.field index).inContext.family.total.restrict (assignment.compileVariable index).canonical sub := by
  rw [compileVariable_canonical, compileVariable_canonical, (telescope.field index).sectionMap_restrict]

/-- A scoped variable automatically supplies the input derivation used by
the typed judgment compiler, with its actual dependent type. -/
def termVariable {context : Presheaf.{0}} {telescope : Telescope context count} {environment : context.At d}
    (assignment : Assignment telescope environment) (index : Fin count) :
    JudgementCompiler.Value (telescope.field index).inContext.family.total
      ((telescope.field index).sectionMap.apply environment) :=
  .ready ((assignment.compileVariable index).certified.map fun chosen =>
    ⟨chosen.val, chosen.property.trans (assignment.compileVariable_canonical index)⟩)

theorem compileVariable_terminal {context : Presheaf.{0}} {telescope : Telescope context count}
    {environment : context.At d} (assignment : Assignment telescope environment) (index : Fin count)
    {state : ReadyCuts.State (assignment.compileVariable index).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (assignment.compileVariable index).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := assignment.compileVariable index
    (state.values graph.root).map (cast graph.resultType) =
      some ((telescope.field index).sectionMap.apply environment) := by
  apply ((assignment.compileVariable index).terminal_value reached terminal).trans
  apply congrArg some
  rw [compileVariable, ReadyCuts.Rooted.canonical_map, assignment.compile.canonical.property]

end Assignment

namespace Example

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open Russell.UATransport (intervalEndpoint)

private def initial : Telescope fibrantNat.family.total 1 :=
  .term (.empty terminal) fibrantNat

private abbrev withDimension := intervalProduct fibrantNat.family.total

private def viewedDimension : Map withDimension (representable 1) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

private def trueFace : Face withDimension :=
  (representableFace (.literal 0 true)).pull viewedDimension

private def earlier : Telescope trueFace.context 1 := .face (.dimension initial) trueFace

private def numberMap : Map trueFace.context naturals :=
  ((forgetFace trueFace).thenMap (forgetDimension fibrantNat.family.total)).thenMap
    ⟨Sigma.snd, fun _ _ => rfl⟩

private def vectorIndex : Fibrant.{0,0} trueFace.context :=
  (discreteMotive (fun n => Fin (n+1))).reindex numberMap

private def mixed : Telescope vectorIndex.family.total 2 := .term earlier vectorIndex

private def beforeDimension : fibrantNat.family.total.At 1 := ⟨(), (3 : Nat)⟩
private def afterDimension : withDimension.At 1 := (beforeDimension, intervalEndpoint true)
private theorem active : trueFace.holds afterDimension := rfl
private def onFace : trueFace.context.At 1 := ⟨afterDimension, active⟩
private def entry : vectorIndex.family.fibre onFace := ⟨2, by decide⟩

private def environment : vectorIndex.family.total.At 1 := ⟨onFace, entry⟩

private def initialFields : Assignment initial beforeDimension :=
  .term (type := fibrantNat) (.parameters (.atom ⟨(), rfl⟩)) (.atom ⟨(3 : Nat), rfl⟩)

private def dimensionFields : Assignment (.dimension initial) afterDimension :=
  .dimension initialFields (.atom ⟨intervalEndpoint true, rfl⟩)

private def faceFields : Assignment earlier onFace :=
  .face (guard := trueFace) dimensionFields active

private def inputs : Assignment mixed environment :=
  .term (type := vectorIndex) faceFields (.atom ⟨entry, rfl⟩)

private def newer : Fin 2 := 0
private def older : Fin 2 := 1

def chosenOlderNumeral : Nat := (inputs.compileVariable older).canonical.2

def chosenNewerIndexAndValue : Nat × Nat :=
  let selected := (inputs.compileVariable newer).canonical
  ((numberMap.apply selected.1.1) + 1, selected.2.val)

#guard chosenOlderNumeral == 3
#guard chosenNewerIndexAndValue == (4, 2)

#guard match (mixed.reflect environment older).read BoundSides.CubeSub.identity with
  | .inl shell => shell.head == 1 && shell.frames.isEmpty
  | .inr _ => false

private def upperTest : GeneratedGuard 1 := .equal (.literal 0 true) .top

def selectedAtUpper : Nat :=
  match ((mixed.field newer).guarded newer.val environment upperTest).read (CubeSub.close true) with
  | .inl _ => 0
  | .inr value => value.2.val

#guard selectedAtUpper == 2

end Example

end NatCubical.Glue.Sections.ReflectedTelescope
