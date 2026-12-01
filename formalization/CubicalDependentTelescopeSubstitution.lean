import CubicalMixedSubstitution
import CubicalRebuiltKanJudgement
import ReadyCutDependent

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub Dimension)
open Russell.UATransport (intervalProduct)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

open MixedSubstitution (Code TermField)

namespace Telescope

/-- Use a computed source environment to start the existing certified
mixed substitution compiler at its actual input. -/
def compileAfter {source target : Presheaf.{0}} {tel : Telescope target count} {map : Map source target}
    (written : Code source tel map) {d : Nat} {input : source.At d}
    (graph : ReadyCuts.Rooted (CertifiedEnv input)) : ReadyCuts.Rooted (CertifiedEnv (map.apply input)) :=
  graph.map fun actual =>
    let found := (written.compileAt actual.val).canonical
    ⟨found.val, found.property.trans (congrArg map.apply actual.property)⟩

/-- Lift a substitution by rebuilding an arbitrary formed dependent
head over it. Its map into the old total context is exactly the
Cartesian comparison returned by the formation compiler. -/
def liftFormedTerm {source target : Presheaf.{0}} {tel : Telescope target count} {map : Map source target}
    (written : Code source tel map) {type : Small target} (form : Derivation target type) :
    Code (form.rebuild map).value.family.total (.term tel type) (form.rebuild map).comparison.map.value :=
  let result := form.rebuild map
  .term (written.precompose result.value.family.projection)
    ⟨result.comparison.map.value, result.comparison.map.over⟩

/-- A formed suffix records a real derivation for each dependent type
declaration and keeps track of its exact projection to the base context. -/
inductive Formation {base : Presheaf.{0}} {initial : Nat} (root : Telescope base initial) :
    {target : Presheaf.{0}} → {count : Nat} → Telescope target count → Map target base → Type 1
  | root : Formation root root (Map.identityMap base)
  | term {context : Presheaf.{0}} {count : Nat} {earlier : Telescope context count}
      {drop : Map context base} {type : Small context} (before : Formation root earlier drop)
      (form : Derivation context type) : Formation root (.term earlier type) (type.family.projection.thenMap drop)
  | dimension {context : Presheaf.{0}} {count : Nat} {earlier : Telescope context count}
      {drop : Map context base} (before : Formation root earlier drop) :
      Formation root (.dimension earlier) ((forgetDimension context).thenMap drop)
  | face {context : Presheaf.{0}} {count : Nat} {earlier : Telescope context count}
      {drop : Map context base} (before : Formation root earlier drop) (guard : Face context) :
      Formation root (.face earlier guard) ((forgetFace guard).thenMap drop)

private def dimensionMap {new old : Presheaf.{0}} (change : Map new old) :
    FamilyMap (forgetDimension new) (forgetDimension old) change :=
  ⟨MixedSubstitution.liftDimension change, fun _ => rfl⟩

private def dimensionLift {new old : Presheaf.{0}} (change : Map new old) :
    (dimensionMap change).Lift where
  lift parameter value _ := (parameter, value.2)
  lift_parameter _ _ _ := rfl
  lift_value _ _ over := Prod.ext over.symm rfl
  ext {d _ _} earlier coordinate := by
    have equal := congrArg (fun point : (intervalProduct old).At d => point.2) coordinate
    exact Prod.ext earlier equal

private def faceMap {new old : Presheaf.{0}} (change : Map new old) (guard : Face old) :
    FamilyMap (forgetFace (guard.pull change)) (forgetFace guard) change :=
  ⟨guard.contextMap change, fun _ => rfl⟩

private def faceLift {new old : Presheaf.{0}} (change : Map new old) (guard : Face old) :
    (faceMap change guard).Lift where
  lift parameter value over := ⟨parameter, by
    change guard.holds (change.apply parameter)
    have equal : value.val = change.apply parameter := over
    exact equal ▸ value.property⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ over := Subtype.ext over.symm
  ext earlier _ := Subtype.ext earlier

/-- The rebuilt telescope, its exact comparison into the old telescope
and the pointwise universal property of the whole context square. -/
structure Reindexed {new old target : Presheaf.{0}} {initial oldCount : Nat}
    (root : Telescope new initial) (original : Telescope target oldCount)
    (drop : Map target old) (change : Map new old) where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  projection : Map context new
  formed : Formation root scope projection
  comparison : FamilyMap projection drop change
  lift : comparison.Lift
  substitute : Code context original comparison.value

namespace Formation

/-- Rebuild every required dependent tail over the actual earlier
comparison. All terms, dimensions and faces are included in one
Cartesian comparison with the original full context. -/
def reindex {old : Presheaf.{0}} {oldCount : Nat} {root : Telescope old oldCount}
    {new : Presheaf.{0}} (newRoot : Telescope new newCount) {change : Map new old}
    (base : Code new root change)
    {target : Presheaf.{0}} {count : Nat} {original : Telescope target count}
    {drop : Map target old} (written : Formation root original drop) :
    Reindexed newRoot original drop change :=
  match written with
  | .root =>
    let comparison : FamilyMap (Map.identityMap new) (Map.identityMap old) change :=
      ⟨change, fun _ => rfl⟩
    ⟨new, newCount, newRoot, Map.identityMap new, .root, comparison,
      ⟨fun parameter _ _ => parameter, fun _ _ _ => rfl, fun _ _ over => over.symm, fun equal _ => equal⟩, base⟩
  | .term before head =>
    let earlier := reindex newRoot base before
    let rebuilt := head.rebuild earlier.comparison.value
    let comparison := DependentSum.changeFamily earlier.comparison rebuilt.comparison.map
    ⟨rebuilt.value.family.total, earlier.count+1, .term earlier.scope rebuilt.value, _, .term earlier.formed rebuilt.tree,
      comparison, DependentSum.changeLift _ _ earlier.lift rebuilt.comparison.lift,
      liftFormedTerm earlier.substitute head⟩
  | .dimension before =>
    let earlier := reindex newRoot base before
    let next := dimensionMap earlier.comparison.value
    let comparison := DependentSum.changeFamily earlier.comparison next
    ⟨intervalProduct earlier.context, earlier.count, .dimension earlier.scope, _, .dimension earlier.formed,
      comparison, DependentSum.changeLift _ _ earlier.lift (dimensionLift earlier.comparison.value),
      earlier.substitute.underDimension⟩
  | .face before guard =>
    let earlier := reindex newRoot base before
    let next := faceMap earlier.comparison.value guard
    let comparison := DependentSum.changeFamily earlier.comparison next
    ⟨(guard.pull earlier.comparison.value).context, earlier.count, .face earlier.scope (guard.pull earlier.comparison.value), _,
      .face earlier.formed (guard.pull earlier.comparison.value),
      comparison, DependentSum.changeLift _ _ earlier.lift (faceLift earlier.comparison.value guard),
      earlier.substitute.underFace guard⟩
termination_by structural written

end Formation

namespace Reindexed

variable {new old target : Presheaf.{0}} {root : Telescope new initial} {original : Telescope target oldCount}
variable {drop : Map target old} {change : Map new old} (rebuilt : Reindexed root original drop change)

/-- The rebuilt context is isomorphic to the actual presheaf pullback
of the entire telescope projection, with its two literal projections. -/
def intoPullback : Map rebuilt.context (drop.pullback change) where
  apply value := ⟨(rebuilt.projection.apply value, rebuilt.comparison.value.apply value), rebuilt.comparison.over value⟩
  natural value sub := Subtype.ext (Prod.ext (rebuilt.projection.natural value sub)
    (rebuilt.comparison.value.natural value sub))

def fromPullback : Map (drop.pullback change) rebuilt.context where
  apply value := rebuilt.lift.lift value.val.1 value.val.2 value.property
  natural value sub := by
    let localValue := rebuilt.lift.lift value.val.1 value.val.2 value.property
    let next := (drop.pullback change).restrict value sub
    change rebuilt.context.restrict localValue sub = rebuilt.lift.lift next.val.1 next.val.2 next.property
    apply rebuilt.lift.ext
    · exact (rebuilt.projection.natural localValue sub).symm.trans
        ((congrArg (fun p => new.restrict p sub)
          (rebuilt.lift.lift_parameter value.val.1 value.val.2 value.property)).trans
          (rebuilt.lift.lift_parameter next.val.1 next.val.2 next.property).symm)
    · exact (rebuilt.comparison.value.natural localValue sub).symm.trans
        ((congrArg (fun t => target.restrict t sub)
          (rebuilt.lift.lift_value value.val.1 value.val.2 value.property)).trans
          (rebuilt.lift.lift_value next.val.1 next.val.2 next.property).symm)

theorem into_from (value : (drop.pullback change).At d) :
    rebuilt.intoPullback.apply (rebuilt.fromPullback.apply value) = value :=
  Subtype.ext (Prod.ext (rebuilt.lift.lift_parameter _ _ _) (rebuilt.lift.lift_value _ _ _))

theorem from_into (value : rebuilt.context.At d) :
    rebuilt.fromPullback.apply (rebuilt.intoPullback.apply value) = value :=
  rebuilt.lift.ext (rebuilt.lift.lift_parameter _ _ _) (rebuilt.lift.lift_value _ _ _)

/-- Composing two actual context rebuilds retains the final formed
scope and composes their Cartesian comparison and written substitution. -/
def thenDo {further : Presheaf.{0}} {newRoot : Telescope further extraCount} {next : Map further new}
    (later : Reindexed newRoot rebuilt.scope rebuilt.projection next) :
    Reindexed newRoot original drop (next.thenMap change) where
  context := later.context
  count := later.count
  scope := later.scope
  projection := later.projection
  formed := later.formed
  comparison := later.comparison.thenFamily rebuilt.comparison
  lift := later.lift.thenLift rebuilt.lift
  substitute := rebuilt.substitute.precompose later.comparison.value

/-- Any direct and composed rebuild over the same external map gives
the same context up to a unique map preserving both actual coordinates. -/
def compare (other : Reindexed root original drop change) : Map rebuilt.context other.context :=
  rebuilt.intoPullback.thenMap other.fromPullback

theorem compare_projects (other : Reindexed root original drop change) (value : rebuilt.context.At d) :
    other.projection.apply ((rebuilt.compare other).apply value) = rebuilt.projection.apply value ∧
    other.comparison.value.apply ((rebuilt.compare other).apply value) = rebuilt.comparison.value.apply value :=
  ⟨other.lift.lift_parameter _ _ _, other.lift.lift_value _ _ _⟩

theorem compare_unique (other : Reindexed root original drop change) (candidate : Map rebuilt.context other.context)
    (atBase : ∀ {d} (value : rebuilt.context.At d), other.projection.apply (candidate.apply value) =
      rebuilt.projection.apply value)
    (atOld : ∀ {d} (value : rebuilt.context.At d), other.comparison.value.apply (candidate.apply value) =
      rebuilt.comparison.value.apply value) :
    candidate = rebuilt.compare other := by
  apply Map.equal_of_apply_eq
  intro d value
  exact other.lift.ext ((atBase value).trans (rebuilt.compare_projects other value).1.symm)
    ((atOld value).trans (rebuilt.compare_projects other value).2.symm)

theorem compare_inverse (other : Reindexed root original drop change) (value : rebuilt.context.At d) :
    (other.compare rebuilt).apply ((rebuilt.compare other).apply value) = value := by
  apply rebuilt.lift.ext
  · exact ((other.compare_projects rebuilt _).1).trans (rebuilt.compare_projects other value).1
  · exact ((other.compare_projects rebuilt _).2).trans (rebuilt.compare_projects other value).2

end Reindexed
end Telescope

namespace DependentHead

open ReadyCuts
open FormationCompiler (Comparison)

variable {context : Presheaf.{0}} {domain : Small context}
variable {type : Small domain.family.total}
variable (form : Derivation domain.family.total type)
variable (body : TermField type (Map.identityMap domain.family.total))

abbrev SelectedType {d : Nat} (actual : domain.family.total.At d) :=
  form.rebuild (nameMap actual)

/-- The cut conclusion lies in the rebuilt body fibre at the actual
argument. Both its generic parameter and its original member are certified. -/
structure Result {d : Nat} (actual : domain.family.total.At d) where
  member : (SelectedType form actual).value.family.total.At d
  atGeneric : (SelectedType form actual).value.family.projection.apply member = genericCube d
  projects : (SelectedType form actual).comparison.map.value.apply member = body.member.apply actual

def select {d : Nat} (actual : domain.family.total.At d) : Result form body actual :=
  let comparison := (SelectedType form actual).comparison
  let written := body.member.apply actual
  let over : type.family.projection.apply written = (nameMap actual).apply (genericCube d) :=
    (body.indexed actual).trans (nameMap_generic actual).symm
  ⟨comparison.lift.lift (genericCube d) written over,
    comparison.lift.lift_parameter _ _ _,
    comparison.lift.lift_value _ _ _⟩

theorem result_unique {d : Nat} {actual : domain.family.total.At d} (first next : Result form body actual) :
    first.member = next.member :=
  (SelectedType form actual).comparison.lift.ext (first.atGeneric.trans next.atGeneric.symm)
    (first.projects.trans next.projects.symm)

def template {d : Nat} {expected : domain.family.total.At d} :
    DependentTemplate (CertifiedEnv expected) (fun found => Result form body found.val) :=
  DependentTemplate.single (fun actual => select form body actual.val)

/-- Compile a genuine heterogeneous head cut. The argument graph
uses the explicit dependent telescope substitution. The continuation
executes once, after the actual argument root has been read. -/
def compile
    {source : Presheaf.{0}} {earlier : Telescope context count} {map : Map source domain.family.total}
    (head : Code source (.term earlier domain) map)
    {d : Nat} {parameter : source.At d} (graph : Rooted (CertifiedEnv parameter)) :
    Rooted (Result form body (Telescope.compileAfter head graph).canonical.val) :=
  GatedGraph.rooted (Telescope.compileAfter head graph) (template form body)

theorem compile_count
    {source : Presheaf.{0}} {earlier : Telescope context count} {map : Map source domain.family.total}
    (head : Code source (.term earlier domain) map)
    {d : Nat} {parameter : source.At d} (graph : Rooted (CertifiedEnv parameter)) :
    (compile form body head graph).program.count = (Telescope.compileAfter head graph).program.count + 1 :=
  GatedGraph.rooted_count _ _

theorem compile_terminal
    {source : Presheaf.{0}} {earlier : Telescope context count} {map : Map source domain.family.total}
    (head : Code source (.term earlier domain) map)
    {d : Nat} {parameter : source.At d} (graph : Rooted (CertifiedEnv parameter))
    {state : ReadyCuts.State (compile form body head graph).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (compile form body head graph).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let cut := compile form body head graph
    (state.values cut.root).map (cast cut.resultType) =
      some (select form body (Telescope.compileAfter head graph).canonical.val) := by
  intro cut
  exact (GatedGraph.rooted_terminal (Telescope.compileAfter head graph) (template form body) reachable terminal).trans
    (congrArg some (DependentTemplate.single_canonical
      (fun actual : CertifiedEnv (map.apply parameter) => select form body actual.val) (Telescope.compileAfter head graph).canonical))

theorem compile_beta
    {source : Presheaf.{0}} {earlier : Telescope context count} {map : Map source domain.family.total}
    (head : Code source (.term earlier domain) map)
    {d : Nat} {parameter : source.At d} (graph : Rooted (CertifiedEnv parameter))
    {state : ReadyCuts.State (compile form body head graph).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (compile form body head graph).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let cut := compile form body head graph
    let read := fun (result : Result form body (Telescope.compileAfter head graph).canonical.val) =>
      (SelectedType form (Telescope.compileAfter head graph).canonical.val).comparison.map.value.apply result.member
    ((state.values cut.root).map (cast cut.resultType)).map read = some (body.member.apply (map.apply parameter)) := by
  intro cut read
  rw [compile_terminal form body head graph reachable terminal, Option.map_some]
  exact congrArg some ((select form body (Telescope.compileAfter head graph).canonical.val).projects.trans
    (congrArg body.member.apply (Telescope.compileAfter head graph).canonical.property))

private def comparisonAfterPull {d : Nat} (actual : domain.family.total.At d) (sub : CubeSub d e) :
    Comparison ((SelectedType form actual).value.reindex (cubeMap sub)) type
      (nameMap (domain.family.total.restrict actual sub)) := by
  let earlier := (SelectedType form actual).comparison
  let later := Comparison.canonical (SelectedType form actual).value (cubeMap sub)
  have equation := (nameMap_restrict actual sub).symm
  exact equation ▸ (⟨later.map.thenFamily earlier.map, later.lift.thenLift earlier.lift,
    FamilyMap.Preserves.thenFamily later.preserves earlier.preserves⟩ :
      Comparison ((SelectedType form actual).value.reindex (cubeMap sub)) type
        ((cubeMap sub).thenMap (nameMap actual)))

private theorem castComparison_value {old new : Presheaf.{0}} {original : Small old} {localType : Small new}
    {before after : Map new old} (equality : before = after)
    (comparison : Comparison localType original before) (member : localType.family.total.At e) :
    (equality ▸ comparison : Comparison localType original after).map.value.apply member =
      comparison.map.value.apply member := by
  subst after
  rfl

private theorem comparisonAfterPull_value {d : Nat} (actual : domain.family.total.At d) (sub : CubeSub d e)
    (member : ((SelectedType form actual).value.reindex (cubeMap sub)).family.total.At e) :
    (comparisonAfterPull form actual sub).map.value.apply member =
      (SelectedType form actual).comparison.map.value.apply
        (((SelectedType form actual).value.family.reindexFamilyMap (cubeMap sub)).value.apply member) := by
  exact castComparison_value (nameMap_restrict actual sub).symm _ member

/-- The heterogeneous conversion used after further signed
substitution is the isomorphism between the actual chosen rebuilt
presheaves, and it preserves the selected Kan operations. -/
def recheckIso {d : Nat} (actual : domain.family.total.At d) (sub : CubeSub d e) :
    FibrantIso ((SelectedType form actual).value.reindex (cubeMap sub))
      (SelectedType form (domain.family.total.restrict actual sub)).value :=
  RebuiltKanJudgement.convert (comparisonAfterPull form actual sub)
    (SelectedType form (domain.family.total.restrict actual sub)).comparison

private theorem pulledOver {d : Nat} {actual : domain.family.total.At d}
    (result : Result form body actual) (sub : CubeSub d e) :
    (SelectedType form actual).value.family.projection.apply
      ((SelectedType form actual).value.family.total.restrict result.member sub) =
        (cubeMap sub).apply (genericCube e) := by
  rw [← (SelectedType form actual).value.family.projection.natural,
    result.atGeneric, Russell.generic_restrict]

def pullMember {d : Nat} {actual : domain.family.total.At d}
    (result : Result form body actual) (sub : CubeSub d e) :
    ((SelectedType form actual).value.reindex (cubeMap sub)).family.total.At e :=
  ((SelectedType form actual).value.family.reindexLift (cubeMap sub)).lift (genericCube e)
    ((SelectedType form actual).value.family.total.restrict result.member sub) (pulledOver form body result sub)

/-- Signed rechecking agrees in the actual fibre, after the strict
Kan-preserving conversion between successive and direct rebuilds. -/
theorem signed_beta {d : Nat} {actual : domain.family.total.At d}
    (before : Result form body actual) (sub : CubeSub d e) :
    (recheckIso form actual sub).forward.value.apply (pullMember form body before sub) =
      (select form body (domain.family.total.restrict actual sub)).member := by
  let fresh := select form body (domain.family.total.restrict actual sub)
  apply (RebuiltKanJudgement.convert_eq_iff (comparisonAfterPull form actual sub)
    (SelectedType form _).comparison _ _).mpr
  constructor
  · exact (((SelectedType form actual).value.family.reindexLift (cubeMap sub)).lift_parameter _ _ _).trans
      fresh.atGeneric.symm
  · rw [comparisonAfterPull_value, fresh.projects]
    unfold pullMember
    rw [((SelectedType form actual).value.family.reindexLift (cubeMap sub)).lift_value]
    rw [← (SelectedType form actual).comparison.map.value.natural, before.projects]
    exact body.member.natural actual sub

end DependentHead

namespace DependentHeadExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)

private abbrev NaturalContext := fibrantNat.family.total

private def naturalIndex : Map NaturalContext naturals :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

private def indexedType : Small NaturalContext :=
  (discreteMotive (fun n => Fin (n+1))).reindex naturalIndex

private def indexedBody : TermField indexedType (Map.identityMap NaturalContext) where
  member := ⟨fun value => ⟨value, ⟨value.2, Nat.lt_succ_self value.2⟩⟩, fun _ _ => rfl⟩
  indexed _ := rfl

private def headComponent (n : Nat) : TermField fibrantNat (Map.identityMap terminal) where
  member := ⟨fun parameter => ⟨parameter, n⟩, fun _ _ => rfl⟩
  indexed _ := rfl

private def head (n : Nat) :
    Code terminal (.term (.empty terminal) fibrantNat) (headComponent n).member :=
  .term (.parameters (Map.identityMap terminal)) (headComponent n)

private def parameterGraph (d : Nat) :
    ReadyCuts.Rooted (CertifiedEnv (context := terminal) (d := d) ()) :=
  .atom ⟨(), rfl⟩

private def observed (d n : Nat) : Option Nat :=
  let argument := head n
  let parameters := parameterGraph d
  let formation := FormationCompiler.Derivation.given indexedType
  let compiled := DependentHead.compile formation indexedBody argument parameters
  let run := ReadyCuts.run (ReadyCuts.initial compiled.program)
  let read := fun (result : DependentHead.Result formation indexedBody (Telescope.compileAfter argument parameters).canonical.val) =>
    ((DependentHead.SelectedType formation (Telescope.compileAfter argument parameters).canonical.val).comparison.map.value.apply
      result.member).2.val
  ((run.target.values compiled.root).map (cast compiled.resultType)).map read

#guard observed 1 3 == some 3
#guard observed 1 5 == some 5
#guard observed 0 7 == some 7

end DependentHeadExample

end NatCubical.Glue.Sections.ReflectedTelescope
