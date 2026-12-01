import CubicalFormationCompiler
import CubicalPresheafPathBaseChangeCoherence
import CubicalDisplayedGlueBaseChangeCoherence

namespace NatCubical.Glue.Sections.FormationCompiler

open ScheduledRussellProducts (Small)
open Russell (decodeFibrant)
open BoundSides (Dimension)

namespace Derivation

/-- All remaining explicit pulls are on supplied leaves. -/
def leafPulls : Derivation context type → Prop
  | .given _ | .universeTerm _ => True
  | .pi first next | .sigma first next => first.leafPulls ∧ next.leafPulls
  | .path family _ => family.leafPulls
  | .glue base part _ => base.leafPulls ∧ part.leafPulls
  | .pull (.given _) _ => True
  | .pull _ _ => False

end Derivation

/-- An exact Cartesian comparison together with its chosen Kan law.
Its map is also the context change for all subsequent dependent premises. -/
structure Comparison {context new : Presheaf.{0}} (localType : Small.{0} new) (original : Small.{0} context)
    (change : Map new context) where
  map : FamilyMap localType.family.projection original.family.projection change
  lift : map.Lift
  preserves : map.Preserves localType.kan original.kan

namespace Comparison

variable {old middle new : Presheaf.{0}}
  {original : Small.{0} old} {localType : Small.{0} new}
  {change : Map new old}

def canonical (type : Small.{0} old) (change : Map new old) : Comparison (type.reindex change) type change :=
  ⟨type.family.reindexFamilyMap change, type.family.reindexLift change, type.reindex_preserves change⟩

def iso (comparison : Comparison localType original change) : FibrantIso localType (original.reindex change) :=
  Fibrant.reindexIso comparison.map comparison.lift comparison.preserves

section Factor

variable (outer : Map middle old) (inner : Map new middle)
  (comparison : Comparison localType original (inner.thenMap outer))

private abbrev middleType (original : Small.{0} old) := original.reindex outer
private abbrev project (original : Small.{0} old) := original.family.reindexFamilyMap outer
private abbrev projectLift (original : Small.{0} old) := original.family.reindexLift outer

private def factoredValue {d : Nat} (value : localType.family.total.At d) : (middleType outer original).family.total.At d :=
  (projectLift outer original).lift (inner.apply value.1) (comparison.map.value.apply value) (comparison.map.over value)

private theorem factoredValue_projects {d : Nat} (value : localType.family.total.At d) :
    (project outer original).value.apply (factoredValue outer inner comparison value) =
      comparison.map.value.apply value :=
  (projectLift outer original).lift_value _ _ _

private def factorMap : FamilyMap localType.family.projection (middleType outer original).family.projection inner where
  value :=
    { apply := factoredValue outer inner comparison
      natural value sub := by
        apply (projectLift outer original).ext
        · exact inner.natural value.1 sub
        · exact ((project outer original).value.natural (factoredValue outer inner comparison value) sub).symm.trans
            ((congrArg (fun item => original.family.total.restrict item sub)
              (factoredValue_projects outer inner comparison value)).trans
              ((comparison.map.value.natural value sub).trans
                (factoredValue_projects outer inner comparison (localType.family.total.restrict value sub)).symm)) }
  over _ := rfl

private theorem factorBox {d : Nat} (box : Box localType.family.projection d) :
    (project outer original).mapBox ((factorMap outer inner comparison).mapBox box) = comparison.map.mapBox box := by
  refine Box.ext_components ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact factoredValue_projects outer inner comparison box.cap
  · intro e sub before after
    exact factoredValue_projects outer inner comparison (box.side.value sub before)

private def factorLift : (factorMap outer inner comparison).Lift where
  lift parameter value named := comparison.lift.lift parameter ((project outer original).value.apply value)
    (((project outer original).over value).trans (congrArg outer.apply named))
  lift_parameter _ _ _ := comparison.lift.lift_parameter _ _ _
  lift_value parameter value named := by
    let lifted := comparison.lift.lift parameter ((project outer original).value.apply value)
      (((project outer original).over value).trans (congrArg outer.apply named))
    apply (projectLift outer original).ext
    · exact (congrArg inner.apply (comparison.lift.lift_parameter _ _ _)).trans named.symm
    · exact (factoredValue_projects outer inner comparison lifted).trans (comparison.lift.lift_value _ _ _)
  ext bases values := comparison.lift.ext bases
    ((factoredValue_projects outer inner comparison _).symm.trans
      ((congrArg (project outer original).value.apply values).trans (factoredValue_projects outer inner comparison _)))

/-- Remove an existing pull by factoring the rebuilt comparison through
the intermediate pullback. The full projected box is unchanged. -/
def factor : Comparison localType (original.reindex outer) inner where
  map := factorMap outer inner comparison
  lift := factorLift outer inner comparison
  preserves box allowed := by
    apply (projectLift outer original).ext
    · exact ((congrArg inner.apply (localType.kan.atUpper box allowed)).trans
        ((factorMap outer inner comparison).mapBox_upper box)).trans
          (((middleType outer original).kan.atUpper ((factorMap outer inner comparison).mapBox box) allowed).symm)
    · exact (factoredValue_projects outer inner comparison (localType.kan.compose box allowed)).trans
        ((comparison.preserves box allowed).trans
          ((original.kan.compose_equal (factorBox outer inner comparison box).symm allowed allowed).trans
            (original.reindex_preserves outer ((factorMap outer inner comparison).mapBox box) allowed).symm))

end Factor

section Binders

variable {domain : Small.{0} old} {body : Small.{0} domain.family.total}
  {pulledDomain : Small.{0} new} {pulledBody : Small.{0} pulledDomain.family.total}
  (head : Comparison pulledDomain domain change) (tail : Comparison pulledBody body head.map.value)

def pi : Comparison (pulledDomain.pi pulledBody) (domain.pi body) change where
  map := DependentProduct.productMap head.map tail.map head.lift
  lift := DependentProduct.productLift head.map tail.map head.lift tail.lift
  preserves := DependentProduct.productMap_preserves head.map tail.map head.lift head.preserves tail.preserves

private def unpackSum (first : Small.{0} old) (second : Small.{0} first.family.total) :
    FamilyMap.Presentation (second.family.projection.thenMap first.family.projection)
      (first.sigma second).family.projection where
  encode := first.family.sigmaNested second.family
  decode :=
    { value :=
        { apply := fun pair => ⟨pair.1.1, ⟨pair.1.2, pair.2⟩⟩
          natural _ _ := rfl }
      over := fun _ => rfl }
  encode_decode _ := rfl
  decode_encode _ := rfl

private def packSum (first : Small.{0} old) (second : Small.{0} first.family.total) :
    FamilyMap.Presentation (first.sigma second).family.projection
      (second.family.projection.thenMap first.family.projection) where
  encode := (unpackSum first second).decode
  decode := (unpackSum first second).encode
  encode_decode _ := rfl
  decode_encode _ := rfl

private theorem packSum_preserves (first : Small.{0} old) (second : Small.{0} first.family.total) :
    (packSum first second).encode.Preserves (DependentSum.composedKan first.kan second.kan) (first.sigma second).kan := by
  intro d box allowed
  let oldKan := DependentSum.composedKan first.kan second.kan
  let unpack := unpackSum first second
  let pack := packSum first second
  have left := (first.family.sigmaNestedLift second.family).liftKan_preserves oldKan (pack.encode.mapBox box) allowed
  have sameBox : unpack.encode.mapBox (pack.encode.mapBox box) = box := by
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  have observed := left.trans (oldKan.compose_equal sameBox allowed allowed)
  exact congrArg pack.encode.value.apply observed.symm

def sigma : Comparison (pulledDomain.sigma pulledBody) (domain.sigma body) change where
  map := ((unpackSum pulledDomain pulledBody).encode.thenFamily (DependentSum.changeFamily head.map tail.map)).thenFamily
    (packSum domain body).encode
  lift := (((unpackSum pulledDomain pulledBody).exactLift).thenLift
    (DependentSum.changeLift head.map tail.map head.lift tail.lift)).thenLift (packSum domain body).exactLift
  preserves := FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((pulledDomain.family.sigmaNestedLift pulledBody.family).liftKan_preserves
        (DependentSum.composedKan pulledDomain.kan pulledBody.kan))
      (DependentSum.change_preserves head.map tail.map head.preserves tail.preserves))
    (packSum_preserves domain body)

end Binders

section Path

variable {base newBase : Presheaf.{0}} {ambient rebuilt : Small.{0} old}
  (comparison : Comparison rebuilt ambient (Map.identityMap old))
  (line : PathLine base ambient.family.projection) (change : Map newBase base)

def pathShape : PathLine.LinePull line change (Map.identityMap old) where
  line parameter := line.line (change.apply parameter)
  natural parameter sub := (line.natural (change.apply parameter) sub).trans
    (congrArg line.line (change.natural parameter sub))
  over _ := rfl

def path : Comparison
    (((pathShape line change).path comparison.map comparison.lift).fibrant rebuilt.kan)
    (line.fibrant ambient.kan) change where
  map := (pathShape line change).pathMap comparison.map comparison.lift
  lift := (pathShape line change).pathLift comparison.map comparison.lift
  preserves := (pathShape line change).pathMap_preserves comparison.map comparison.lift comparison.preserves

theorem path_endpoint {d : Nat} (side : Bool) (parameter : newBase.At d) :
    comparison.map.value.apply ((((pathShape line change).path comparison.map comparison.lift).endpoint side).apply
      parameter) = (line.endpoint side).apply (change.apply parameter) :=
  (pathShape line change).endpoint_maps comparison.map comparison.lift side parameter

theorem path_evaluate {d : Nat}
    (value : ((pathShape line change).path comparison.map comparison.lift).displayed.total.At d)
    (position : Dimension d) :
    ((comparison.path line change).map.value.apply value).2.evaluate position =
      comparison.map.value.apply (value.2.evaluate position) :=
  (pathShape line change).mapMember_evaluate comparison.map comparison.lift value.2 position

end Path

section Glue

variable (input : DisplayedGlueInput.{0} old) (change : Map new old)
  {base : Small.{0} new} {part : Small.{0} (input.face.pull change).context}
  (baseComparison : Comparison base input.base change)
  (partComparison : Comparison part input.part (input.face.contextMap change))

private abbrev oldForward := partComparison.map.value.thenMap input.forward

private theorem namedForward {d : Nat} (value : part.family.total.At d) :
    input.base.family.projection.apply ((oldForward input change partComparison).apply value) =
      change.apply value.1.val :=
  (input.over (partComparison.map.value.apply value)).trans
    (congrArg Subtype.val (partComparison.map.over value))

private def forwardValue {d : Nat} (value : part.family.total.At d) : base.family.total.At d :=
  baseComparison.lift.lift value.1.val ((oldForward input change partComparison).apply value)
    (namedForward input change partComparison value)

private theorem forwardValue_projects {d : Nat} (value : part.family.total.At d) :
    baseComparison.map.value.apply (forwardValue input change baseComparison partComparison value) =
      (oldForward input change partComparison).apply value :=
  baseComparison.lift.lift_value _ _ _

def glueInput : DisplayedGlueInput.{0} new where
  face := input.face.pull change
  base := base
  part := part
  forward :=
    { apply := forwardValue input change baseComparison partComparison
      natural value sub := by
        let root := forwardValue input change baseComparison partComparison value
        let moved := part.family.total.restrict value sub
        apply baseComparison.lift.ext
        · exact (base.family.projection.natural root sub).symm.trans
            ((congrArg (fun parameter => new.restrict parameter sub) (baseComparison.lift.lift_parameter _ _ _)).trans
              (baseComparison.lift.lift_parameter moved.1.val _ _).symm)
        · exact (baseComparison.map.value.natural root sub).symm.trans
            ((congrArg (fun value => input.base.family.total.restrict value sub)
              (forwardValue_projects input change baseComparison partComparison value)).trans
              (((oldForward input change partComparison).natural value sub).trans
                (forwardValue_projects input change baseComparison partComparison moved).symm)) }
  over _ := baseComparison.lift.lift_parameter _ _ _
  test := (input.reindex change).test
  presented := (input.reindex change).presented

private abbrev spec := glueInput input change baseComparison partComparison

def glueRawComparison : Data.GlueComparison (spec input change baseComparison partComparison).glueData
    input.glueData change where
  face _ := Iff.rfl
  base := baseComparison.map
  part := ⟨partComparison.map.value, fun value => congrArg Subtype.val (partComparison.map.over value)⟩
  forward := forwardValue_projects input change baseComparison partComparison

private theorem partVisible {d : Nat} (parameter : new.At d) (value : input.part.family.total.At d)
    (same : value.1.val = change.apply parameter) : (input.face.pull change).holds parameter := by
  change input.face.holds (change.apply parameter)
  exact same ▸ value.1.property

private def actualPartLift : (glueRawComparison input change baseComparison partComparison).part.Lift where
  lift parameter value same :=
    partComparison.lift.lift ⟨parameter, partVisible input change parameter value same⟩ value (Subtype.ext same)
  lift_parameter _ _ _ := congrArg Subtype.val (partComparison.lift.lift_parameter _ _ _)
  lift_value _ _ _ := partComparison.lift.lift_value _ _ _
  ext names values := partComparison.lift.ext (Subtype.ext names) values

def glueExtension (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    Data.FibreExtension (data := (spec input change baseComparison partComparison).glueData)
      (cof := Cofibrations.original) :=
  (glueRawComparison input change baseComparison partComparison).liftExtension baseComparison.lift
    (actualPartLift input change baseComparison partComparison) extension

theorem glueExtension_preserves
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    (glueRawComparison input change baseComparison partComparison).PreservesFibreExtension
      (glueExtension input change baseComparison partComparison extension) extension :=
  (glueRawComparison input change baseComparison partComparison).liftExtension_preserves baseComparison.lift
    (actualPartLift input change baseComparison partComparison) extension

private abbrev originalKan (input : DisplayedGlueInput.{0} old)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :=
  input.glueData.cchmGlueKan input.base.kan input.part.kan input.test input.presented extension

def glue (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    Comparison ((spec input change baseComparison partComparison).normalizedGlueCode
      (glueExtension input change baseComparison partComparison extension))
        (input.normalizedGlueCode extension) change := by
  let source := spec input change baseComparison partComparison
  let raw := glueRawComparison input change baseComparison partComparison
  let sourceExt := glueExtension input change baseComparison partComparison extension
  let partLift := actualPartLift input change baseComparison partComparison
  let fromOld : FamilyMap.Presentation input.normalizedGlueFamily.projection input.glueData.contextMap :=
    { encode := input.normalizedPresentation.decode
      decode := input.normalizedPresentation.encode
      encode_decode := input.normalizedPresentation.decode_encode
      decode_encode := input.normalizedPresentation.encode_decode }
  refine ⟨DisplayedGlueInput.normalizedComparison raw, ?_, ?_⟩
  · exact (source.normalizedPresentation.exactLift.thenLift (raw.familyLift baseComparison.lift partLift)).thenLift
      fromOld.exactLift
  · intro d box allowed
    have keeps : raw.familyMap.Preserves (originalKan source sourceExt) (originalKan input extension) :=
      raw.cchmGlueKan_preserves base.kan input.base.kan part.kan input.part.kan
        baseComparison.preserves partComparison.preserves source.test input.test source.presented input.presented
        sourceExt extension (glueExtension_preserves input change baseComparison partComparison extension)
    exact FamilyMap.Preserves.thenFamily
      (FamilyMap.Preserves.thenFamily (source.normalizedPresentation.encode_preserves (originalKan source sourceExt)) keeps)
      (input.normalizedPresentation.decode_preserves (originalKan input extension)) box allowed

end Glue

end Comparison

/-- A rebuilt derivation and its precise comparison with the original,
with a certificate locating every remaining explicit pull. -/
structure Rebuilt {old new : Presheaf.{0}} (original : Small.{0} old) (change : Map new old) where
  value : Small.{0} new
  tree : Derivation new value
  comparison : Comparison value original change
  leaves : tree.leafPulls

namespace Derivation

/-- Push a parameter map through every formation constructor. A binder
rebuilds its tail over the actual rebuilt head. Paths use the lifted
endpoint sections, and Glue lifts its actual forward map and extension. -/
def rebuild : {old : Presheaf.{0}} → {original : Small.{0} old} → Derivation old original →
    {new : Presheaf.{0}} → (change : Map new old) → Rebuilt original change
  | _, _, .given value, _, change =>
    ⟨value.reindex change, .pull (.given value) change, Comparison.canonical value change, True.intro⟩
  | _, _, .universeTerm value, _, change =>
    let comparison := cast (congrArg (fun candidate => Comparison candidate (decodeFibrant value) change)
      (Russell.decodeFibrant_reindex value change)) (Comparison.canonical (decodeFibrant value) change)
    ⟨decodeFibrant (change.thenMap value), .universeTerm (change.thenMap value), comparison, True.intro⟩
  | _, _, .pi first next, _, change =>
    let head := rebuild first change
    let tail := rebuild next head.comparison.map.value
    ⟨head.value.pi tail.value, .pi head.tree tail.tree, head.comparison.pi tail.comparison,
      ⟨head.leaves, tail.leaves⟩⟩
  | _, _, .sigma first next, _, change =>
    let head := rebuild first change
    let tail := rebuild next head.comparison.map.value
    ⟨head.value.sigma tail.value, .sigma head.tree tail.tree, head.comparison.sigma tail.comparison,
      ⟨head.leaves, tail.leaves⟩⟩
  | _, _, .path family line, _, change =>
    let ambient := rebuild family (Map.identityMap _)
    let input := (Comparison.pathShape line change).path ambient.comparison.map ambient.comparison.lift
    ⟨input.fibrant ambient.value.kan, .path ambient.tree input,
      ambient.comparison.path line change, ambient.leaves⟩
  | _, _, .glue (input := input) base part extension, _, change =>
    let baseResult := rebuild base change
    let partResult := rebuild part (input.face.contextMap change)
    let moved := Comparison.glueInput input change baseResult.comparison partResult.comparison
    let chosen := Comparison.glueExtension input change baseResult.comparison partResult.comparison extension
    ⟨moved.normalizedGlueCode chosen, .glue (input := moved) baseResult.tree partResult.tree chosen,
      Comparison.glue input change baseResult.comparison partResult.comparison extension,
      ⟨baseResult.leaves, partResult.leaves⟩⟩
  | _, _, .pull body outer, _, change =>
    let pulled := rebuild body (change.thenMap outer)
    ⟨pulled.value, pulled.tree, Comparison.factor outer change pulled.comparison, pulled.leaves⟩
termination_by structural _ _ tree => tree

/-- Formation with two supplied components uses the literal sum
reindexing law in the compiler's actual rebuilt presentation. -/
theorem rebuild_sigma_given {context new : Presheaf.{0}}
    (domain : Small.{0} context) (body : Small.{0} domain.family.total) (change : Map new context) :
    ((Derivation.sigma (.given domain) (.given body)).rebuild change).value =
      (domain.sigma body).reindex change :=
  domain.sigma_reindex body change

end Derivation

namespace Rebuilt

variable {context new : Presheaf.{0}} {original : Small.{0} context} {change : Map new context}
  (rebuilt : Rebuilt original change)

def iso : FibrantIso rebuilt.value (original.reindex change) :=
  rebuilt.comparison.iso

/-- Replay formation with the existing ready-cut graph. Every selected
type receives the comparison with the original type at its own index. -/
def comparisonGraph : ReadyCuts.Rooted (Σ actual : Small.{0} new, Comparison actual original change) :=
  rebuilt.tree.compile.map fun selected =>
    ⟨selected.val, selected.property.symm ▸ rebuilt.comparison⟩

private theorem attach_eq (selected : Selected rebuilt.value) :
    (⟨selected.val, selected.property.symm ▸ rebuilt.comparison⟩ :
      Σ actual : Small.{0} new, Comparison actual original change) =
      ⟨rebuilt.value, rebuilt.comparison⟩ := by
  obtain ⟨actual, rfl⟩ := selected
  rfl

theorem comparisonGraph_canonical :
    rebuilt.comparisonGraph.canonical = ⟨rebuilt.value, rebuilt.comparison⟩ := by
  rw [comparisonGraph, ReadyCuts.Rooted.canonical_map]
  exact rebuilt.attach_eq _

theorem comparisonGraph_terminal
    {state : ReadyCuts.State rebuilt.comparisonGraph.program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial rebuilt.comparisonGraph.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values rebuilt.comparisonGraph.root).map (cast rebuilt.comparisonGraph.resultType) =
      some ⟨rebuilt.value, rebuilt.comparison⟩ :=
  (rebuilt.comparisonGraph.terminal_value reachable terminal).trans
    (congrArg some rebuilt.comparisonGraph_canonical)

end Rebuilt

end NatCubical.Glue.Sections.FormationCompiler
