import CubicalSignatureNativeAlgebraExample
import CubicalVertexLabelKernel
import CubicalSignatureNativeCoherentFieldTrace
import CubicalSignatureNativeFieldTraceComposition
import CubicalSignatureCodeIdentityMapComposition

namespace NatCubical.Glue.Sections.SignatureNativeCoherentFieldExample

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex pre evaluate_subst)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open ConstructorIdentityIntegration
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (checkSignature)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph universeName MatchingLine codeIdentityLine codeIdentityLine_graph)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open SignatureCodeIdentityMapCubes (HomotopySquare Square nameZero readZero read_name)
open SignatureAlgebraMapCubes (asRelative)
open SignatureNativeAlgebraExample (parameter start afterFirst afterSecond firstCode secondCode pathType finish host written)

noncomputable section

private abbrev ambient : Fibrant.{0,0} Russell.terminalContext := VertexLabelKernel.family Bool

def vertexCode : Map parameter russellUniverse.{0} := MemberInput.typeCode ambient parameter

def firstGraph : Graph (TypeForm.universeType (Γ := start.total)) (Map.identityMap parameter) :=
  universeGraph (Map.identityMap parameter) vertexCode

def secondGraph : Graph (TypeForm.universeType (Γ := afterFirst.total)) firstGraph.lift :=
  universeGraph firstGraph.lift vertexCode

private def codeProjection (Γ : Context.{0}) : Map (TypeForm.universeType (Γ := Γ)).formed.total russellUniverse.{0} :=
  ⟨fun cube => cube.2, fun _ _ => rfl⟩

theorem first_named : secondGraph.lift.thenMap firstCode.name = vertexCode := by
  have chart : secondGraph.lift.thenMap (baseProjection (scope := afterFirst) .universeType) = firstGraph.lift :=
    secondGraph.lift_over
  have original := firstGraph.lift_value
  exact (congrArg (fun map : Map parameter afterFirst.total =>
    map.thenMap ((Graph.generic (TypeForm.universeType (Γ := start.total))).value.thenMap (codeProjection start.total)))
    chart).trans (congrArg (fun map => map.thenMap (codeProjection start.total)) original)

theorem second_named : secondGraph.lift.thenMap secondCode.name = vertexCode :=
  congrArg (fun map => map.thenMap (codeProjection afterFirst.total)) secondGraph.lift_value

def vertexLine : NamedLine parameter russellUniverse.{0} where
  value point := russellUniverse.restrict (vertexCode.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift _ (vertexCode.apply point) sub).trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) (vertexCode.natural point sub))
  endpoint _ := vertexCode
  end_at point side := restrict_weaken_close _ (vertexCode.apply point) side

def signedLine : MatchingLine firstCode secondCode secondGraph.lift :=
  ⟨vertexLine, first_named.symm, second_named.symm⟩

def pathGraph : Graph pathType secondGraph.lift := signedLine.graph

/-- The chosen Boolean-vertex interpretation is a chart of the same
native scope reached by checking the three original declarations. -/
def model : Map parameter finish.total := pathGraph.lift

theorem native_checks : checkSignature host start written = some finish :=
  SignatureNativeAlgebraExample.native_checks

theorem model_path : model.thenMap (Graph.generic pathType).value = pathGraph.value :=
  pathGraph.lift_value

theorem model_line : (codeIdentityLine firstCode secondCode pathGraph).line = vertexLine :=
  congrArg MatchingLine.line (codeIdentityLine_graph firstCode secondCode signedLine)

def identityField : IdentityField.{0} := ⟨parameter, vertexLine⟩

def firstUniverse : UniverseField.{0} := ⟨parameter, universeName firstGraph⟩

def secondUniverse : UniverseField.{0} := ⟨parameter, universeName secondGraph⟩

theorem signedFields (side : Bool) :
    identityField.endpoint side = if side then secondUniverse else firstUniverse := by
  cases side <;> rfl

private abbrev decoded := (Russell.decodeFibrant vertexCode).family
private abbrev projection := MemberInput.realized (Γ := parameter) ambient
private abbrev lift := MemberInput.lifts (Γ := parameter) ambient

private def labels {d : Nat} (point : decoded.total.At d) : Vertex d → Bool :=
  (projection.value.apply point).2

private def cubeAt {d : Nat} (base : parameter.At d) (named : Vertex d → Bool) : decoded.total.At d :=
  lift.lift base ⟨(), named⟩ (Unit.ext _ _)

private theorem cubeAt_base {d : Nat} (base : parameter.At d) (named : Vertex d → Bool) :
    (cubeAt base named).1 = base :=
  lift.lift_parameter base ⟨(), named⟩ (Unit.ext _ _)

private theorem cubeAt_labels {d : Nat} (base : parameter.At d) (named : Vertex d → Bool) :
    labels (cubeAt base named) = named :=
  congrArg (fun value : ambient.family.total.At d => value.2)
    (lift.lift_value base ⟨(), named⟩ (Unit.ext _ _))

private theorem cube_ext {d : Nat} {first next : decoded.total.At d}
    (base : first.1 = next.1) (observed : labels first = labels next) : first = next :=
  lift.ext base (Sigma.ext (Unit.ext _ _) (heq_of_eq observed))

private theorem label_restrict {d e : Nat} (point : decoded.total.At d) (sub : CubeSub d e) :
    labels (decoded.total.restrict point sub) = fun v => labels point (pre sub v) :=
  (congrArg (fun value : ambient.family.total.At e => value.2) (projection.value.natural point sub)).symm

private def tail {d : Nat} (v : Vertex (d+1)) : Vertex d := fun i => v i.succ

private theorem tail_pre {d e : Nat} (sub : CubeSub d e) (v : Vertex (e+1)) :
    tail (pre sub.lift v) = pre sub (tail v) := by
  funext i
  exact evaluate_subst (sub i) CubeSub.weaken v

private def mix {d : Nat} (first next : Vertex d → Bool) (v : Vertex (d+1)) : Bool :=
  if v 0 then next (tail v) else first (tail v)

private theorem mix_restrict {d e : Nat} (first next : Vertex d → Bool) (sub : CubeSub d e) (v : Vertex (e+1)) :
    mix first next (pre sub.lift v) =
      mix (fun x => first (pre sub x)) (fun x => next (pre sub x)) v := by
  unfold mix
  rw [tail_pre]
  rfl

private theorem mix_close {d : Nat} (first next : Vertex d → Bool) (side : Bool) :
    (fun v => mix first next (pre (CubeSub.close side) v)) = if side then next else first := by
  funext v
  cases side <;> rfl

private abbrev NativeMap :=
  UniverseField.MapOver (identityField.endpoint false) (identityField.endpoint true) (Map.identityMap parameter)

private def constantLabel (label : Bool) : NativeMap where
  value := {
    apply point := cubeAt point.1 (fun _ => label)
    natural point sub := by
      apply cube_ext
      · exact Subsingleton.elim (α := PUnit.{2}) _ _
      · exact (label_restrict (cubeAt point.1 (fun _ => label)) sub).trans
          ((congrArg (fun named => fun v => named (pre sub v)) (cubeAt_labels point.1 (fun _ => label))).trans
            (cubeAt_labels _ _).symm) }
  over point := cubeAt_base point.1 (fun _ => label)

def lower : UniverseField.MapOver (identityField.endpoint false) (identityField.endpoint false)
    (Map.identityMap parameter) := constantLabel false

private def sample : decoded.total.At 0 := cubeAt PUnit.unit (fun _ => false)

def lowerComposite : NativeMap := lower.thenFamily identityField.transport.forward

/-- Pick the upper constant from the actual observed output at the
sample, so distinguishing the two composites requires no assumption
on the regularity of the chosen transport. -/
def observedBit : Bool := labels (lowerComposite.value.apply sample) Fin.elim0

def upper : UniverseField.MapOver (identityField.endpoint true) (identityField.endpoint true)
    (Map.identityMap parameter) := constantLabel (!observedBit)

def upperComposite : NativeMap := identityField.transport.forward.thenFamily upper

private def lineFor (first next : NativeMap) :
    RelativeMapHomotopy ((identityField.endpoint false).over.thenMap (Map.identityMap parameter))
      (identityField.endpoint true).over where
  line point := cubeAt (parameter.restrict point.1 CubeSub.weaken)
    (mix (labels (first.value.apply point)) (labels (next.value.apply point)))
  lineAt point := cubeAt_base (parameter.restrict point.1 CubeSub.weaken)
    (mix (labels (first.value.apply point)) (labels (next.value.apply point)))
  natural {d e} point sub := by
    apply cube_ext
    · exact Subsingleton.elim (α := PUnit.{2}) _ _
    · have sourceLabels (map : NativeMap) :
          labels (map.value.apply (decoded.total.restrict point sub)) =
            fun v => labels (map.value.apply point) (pre sub v) :=
        (congrArg labels (map.value.natural point sub)).symm.trans
          (label_restrict (map.value.apply point) sub)
      let lower := labels (first.value.apply point)
      let upper := labels (next.value.apply point)
      have renamed : (fun v => mix lower upper (pre sub.lift v)) =
          mix (labels (first.value.apply (decoded.total.restrict point sub)))
            (labels (next.value.apply (decoded.total.restrict point sub))) :=
        (funext (mix_restrict lower upper sub)).trans (by
          dsimp [lower, upper]
          rw [sourceLabels first, sourceLabels next])
      exact (label_restrict _ sub.lift).trans
        ((congrArg (fun name => fun v => name (pre sub.lift v)) (cubeAt_labels _ _)).trans
          (renamed.trans (cubeAt_labels _ _).symm))

private theorem lineFor_end (first next : NativeMap) (side : Bool) :
    (lineFor first next).atEnd side = if side then asRelative next else asRelative first := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let firstNames := labels (first.value.apply point)
  let nextNames := labels (next.value.apply point)
  let base := parameter.restrict point.1 CubeSub.weaken
  have observed := (label_restrict (cubeAt base (mix firstNames nextNames)) (CubeSub.close side)).trans
    ((congrArg (fun name => fun v => name (pre (CubeSub.close side) v))
      (cubeAt_labels base (mix firstNames nextNames))).trans (mix_close firstNames nextNames side))
  cases side with
  | false =>
    apply cube_ext
    · exact Subsingleton.elim (α := PUnit.{2}) _ _
    · simp only [ite_eq_right (by decide : false ≠ true), RelativeMapHomotopy.atEnd, lineFor, asRelative]
      exact observed
  | true =>
    apply cube_ext
    · exact Subsingleton.elim (α := PUnit.{2}) _ _
    · simp only [RelativeMapHomotopy.atEnd, lineFor, asRelative]
      exact observed

/-- The whole homotopy compares the actual two composites with the
checked code line's transport. -/
def homotopyComparison : HomotopySquare identityField identityField (Map.identityMap parameter) where
  lower := lower
  upper := upper
  line := lineFor lowerComposite upperComposite
  atFalse := lineFor_end lowerComposite upperComposite false
  atTrue := lineFor_end lowerComposite upperComposite true

def cube : Square (source := identityField) (target := identityField) (Map.identityMap parameter) 0 :=
  nameZero homotopyComparison

theorem cube_reads : readZero cube = homotopyComparison := read_name homotopyComparison

/-- The two composites differ at the actual degree-zero native
member, so the comparison cannot be a strict square. -/
theorem composites_differ : lowerComposite.value ≠ upperComposite.value := by
  intro same
  have atSample : observedBit = !observedBit := by
    have read := congrArg (fun map : Map decoded.total decoded.total =>
      labels (map.apply (d := 0) sample) Fin.elim0) same
    exact read.trans (congrFun (cubeAt_labels _ _) Fin.elim0)
  cases bit : observedBit <;> simp [bit] at atSample

theorem no_strict_comparison :
    ¬ ∃ strict : IdentityField.Square identityField identityField (Map.identityMap parameter),
      strict.lower = homotopyComparison.lower ∧ strict.upper = homotopyComparison.upper := by
  rintro ⟨strict, lowerEq, upperEq⟩
  apply composites_differ
  exact (congrArg (fun endpoint => endpoint.value.thenMap identityField.transport.forward.value) lowerEq).symm.trans
    (strict.commutes.trans (congrArg (fun endpoint => identityField.transport.forward.value.thenMap endpoint.value) upperEq))

section RecursiveComparison

open SignatureNativeAlgebraFieldMaps (Anchor Environment identityAt pointFibre UniverseMaps)
open SignatureNativeCoherentFieldTrace (CodeSite Reader SelectedStep)
open SignatureKaposiKovacsSyntax (RawType)
open SignatureNativeAlgebraExample (writtenPath checkedFirstCode checkedSecondCode checkedPath)

set_option hygiene false in
local notation "Id" => Map.identityMap parameter

private def initialEnvironment : Environment (first := start) (next := start) (Id) (Id) (Id) := fun _ => none

private def firstStep :
    SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
      initialEnvironment .typeUniverse firstGraph firstGraph :=
  .ordinary True.intro (.universe lower)

private def afterFirstEnvironment :=
  SignatureNativeCoherentFieldTrace.Step.nextEnvironment initialEnvironment firstStep

private def secondStep :
    SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
      afterFirstEnvironment .typeUniverse secondGraph secondGraph :=
  .ordinary True.intro (.universe upper)

private def afterSecondEnvironment :=
  SignatureNativeCoherentFieldTrace.Step.nextEnvironment afterFirstEnvironment secondStep

private def lowAnchor : Anchor (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) 1 :=
  (Anchor.fresh (first := start) (next := start) firstGraph firstGraph lower).weaken secondGraph secondGraph

private def highAnchor : Anchor (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) 0 :=
  Anchor.fresh (first := afterFirst) (next := afterFirst) secondGraph secondGraph upper

def codeSite : CodeSite (sourceHost := host) (targetHost := host) afterSecondEnvironment pathGraph pathGraph 1 0 :=
  ⟨lowAnchor, highAnchor, rfl, rfl, checkedFirstCode, checkedFirstCode, checkedSecondCode, checkedSecondCode⟩

theorem identityAt_path : identityAt pathGraph = identityField :=
  congrArg (IdentityField.mk parameter) model_line

private theorem pointFibre_heq {slot : Nat}
    (anchor : Anchor (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) slot)
    {domain : Term afterSecond.total russellUniverse.{0}}
    (reads : SignatureKaposiKovacsSyntax.RawTerm.code host afterSecond (.variable slot) = some domain) :
    HEq (pointFibre anchor reads reads) anchor.fibres := by
  unfold pointFibre Anchor.atCodes
  exact (cast_heq _ _).trans (cast_heq _ _)

private def originalSquare : HomotopySquare (identityAt pathGraph) (identityAt pathGraph) (Id) :=
  cast (congrArg (fun field => HomotopySquare field field (Map.identityMap field.base)) identityAt_path.symm)
    homotopyComparison

private theorem cast_lower {first next : IdentityField.{0}} (same : first = next)
    (comparison : HomotopySquare next next (Map.identityMap next.base)) :
    HEq ((cast (congrArg (fun field => HomotopySquare field field (Map.identityMap field.base))
      same.symm) comparison).lower) comparison.lower := by
  cases same
  rfl

private theorem cast_upper {first next : IdentityField.{0}} (same : first = next)
    (comparison : HomotopySquare next next (Map.identityMap next.base)) :
    HEq ((cast (congrArg (fun field => HomotopySquare field field (Map.identityMap field.base))
      same.symm) comparison).upper) comparison.upper := by
  cases same
  rfl

/-- Use the fixture's actual coherence at the selected native ordinal.
Both endpoint names are the maps in the threaded variable environment. -/
def selectedPath : codeSite.Accepted :=
  ⟨originalSquare,
    eq_of_heq ((cast_lower identityAt_path homotopyComparison).trans (pointFibre_heq lowAnchor checkedFirstCode).symm),
    eq_of_heq ((cast_upper identityAt_path homotopyComparison).trans (pointFibre_heq highAnchor checkedSecondCode).symm)⟩


private def recode {a b : Map parameter russellUniverse.{0}}
    (first : a = vertexCode) (next : b = vertexCode) (map : NativeMap) :
    UniverseField.MapOver ⟨parameter, a⟩ ⟨parameter, b⟩ (Id) := by
  cases first
  cases next
  exact map

private def universes : UniverseMaps (Id) :=
  fun environment source target => by
    classical
    exact if s : universeName source = vertexCode then
      if t : universeName target = vertexCode then
        some (recode s t (if (environment 0).isSome then upper else lower))
      else none
    else none

private theorem first_universe : universes initialEnvironment firstGraph firstGraph = some lower := by
  have names : universeName firstGraph = vertexCode := rfl
  exact (dite_eq_left names).trans ((dite_eq_left names).trans rfl)

private theorem second_universe : universes afterFirstEnvironment secondGraph secondGraph = some upper := by
  have names : universeName secondGraph = vertexCode := rfl
  exact (dite_eq_left names).trans ((dite_eq_left names).trans rfl)

private def reader : Reader host host (Id) := Reader.ofUniverses host host (Id) universes

private theorem reader_universe {scope : SignatureKaposiKovacsSyntax.Scope.{0}} {p : Map parameter scope.total}
    (environment : Environment (first := scope) (next := scope) p p (Id))
    (graph : Graph .universeType p)
    (map : UniverseField.MapOver ⟨parameter, universeName graph⟩ ⟨parameter, universeName graph⟩ (Id))
    (chosen : universes environment graph graph = some map) :
    reader (RawType.Derives.typeUniverse scope) (RawType.Derives.typeUniverse scope) environment graph graph =
      some (.ordinary True.intro (.universe map)) := by
  have unique (step : SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
      environment .typeUniverse graph graph) (found : SelectedStep host host (Id) universes step) :
      step = .ordinary True.intro (.universe map) := by
    cases step with
    | ordinary isUniverse strict =>
      cases strict with
      | «universe» fibres =>
        have found : universes environment graph graph = some fibres := found
        cases Option.some.inj (found.symm.trans chosen)
        rfl
  let available : Nonempty {step : SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
      environment .typeUniverse graph graph // SelectedStep host host (Id) universes step} :=
    ⟨⟨.ordinary True.intro (.universe map), chosen⟩⟩
  unfold reader Reader.ofUniverses
  rw [dite_eq_left available]
  exact congrArg some (unique (Classical.choice available).val (Classical.choice available).property)

private theorem pathReads : RawType.Derives host afterSecond writtenPath pathType :=
  (RawType.elaborate_iff host).mp checkedPath

theorem selected_path_available : (reader pathReads pathReads afterSecondEnvironment pathGraph pathGraph).isSome :=
  Reader.ofUniverses_codeIdentity host host (Id) universes pathReads pathReads codeSite selectedPath

open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureMixedDependentChoices (OverMap join split split_join)
open SignatureNativeCoherentFieldTrace (Trace)

set_option hygiene false in
local notation "Run" => Trace host host (Id) reader

private def finalFields : Fields host finish [] := .empty finish
private def pathFields : Fields host afterSecond [writtenPath] :=
  .extend pathType pathReads finalFields
private def secondFields : Fields host afterFirst [.typeUniverse, writtenPath] :=
  .extend .universeType (.typeUniverse afterFirst) pathFields
private def firstFields : Fields host start written :=
  .extend .universeType (.typeUniverse start) secondFields

private def finalChart : OverMap (basePrefix finalFields) pathGraph.lift := ⟨model, rfl⟩
private def pathChart : OverMap (basePrefix pathFields) secondGraph.lift :=
  join (basePrefix finalFields) pathGraph finalChart
private def secondChart : OverMap (basePrefix secondFields) firstGraph.lift :=
  join (basePrefix pathFields) secondGraph pathChart

def chosenChart : OverMap (basePrefix firstFields) (Id) :=
  join (basePrefix secondFields) firstGraph secondChart

theorem chosenChart_model : chosenChart.val = model := rfl

private def joinTrace {scope : SignatureKaposiKovacsSyntax.Scope.{0}} {form : TypeForm scope.total}
    {raw : RawType} {rest : SignatureKaposiKovacsSyntax.RawSignature}
    {p : Map parameter scope.total} {graph : Graph form p} {native : RawType.Derives host scope raw form}
    {fields : Fields host (scope.bind form) rest}
    {suffix : OverMap (basePrefix fields) graph.lift} {environment : Environment p p (Id)}
    (step : SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
      environment raw graph graph)
    (found : reader native native environment graph graph = some step)
    (accepted : Run fields fields suffix suffix (SignatureNativeCoherentFieldTrace.Step.nextEnvironment environment step)) :
    Run (.extend form native fields) (.extend form native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment := by
  let Ready (parts : (selected : Graph form p) × OverMap (basePrefix fields) selected.lift) :=
    (morphism : SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
        environment raw parts.1 parts.1) ×
      { rest : Run fields fields parts.2 parts.2
          (SignatureNativeCoherentFieldTrace.Step.nextEnvironment environment morphism) //
        reader native native environment parts.1 parts.1 = some morphism }
  let chosen : Ready ⟨graph, suffix⟩ := ⟨step, ⟨accepted, found⟩⟩
  let actual : Ready (split (basePrefix fields) (join (basePrefix fields) graph suffix)) :=
    (split_join (basePrefix fields) graph suffix).symm ▸ chosen
  exact .extend actual.1 actual.2.property actual.2.val

private def pathStep :=
  (reader pathReads pathReads afterSecondEnvironment pathGraph pathGraph).get selected_path_available

private theorem pathStep_read : reader pathReads pathReads afterSecondEnvironment pathGraph pathGraph = some pathStep :=
  (Option.some_get selected_path_available).symm

/-- The actual default coherent reader compares all three checked
native declarations at their model restrictions. -/
def comparisonTrace : Run firstFields firstFields chosenChart chosenChart initialEnvironment :=
  joinTrace (native := RawType.Derives.typeUniverse start) firstStep
    (reader_universe initialEnvironment firstGraph lower first_universe)
    (joinTrace (native := RawType.Derives.typeUniverse afterFirst) secondStep
      (reader_universe afterFirstEnvironment secondGraph upper second_universe)
      (joinTrace (native := pathReads) pathStep pathStep_read (.empty finalChart finalChart _)))

theorem comparison_compiles :
    SignatureNativeCoherentFieldTrace.compile host host (Id) reader
      firstFields firstFields chosenChart chosenChart initialEnvironment = some comparisonTrace :=
  SignatureNativeCoherentFieldTrace.compile_replays _ _ _ _ comparisonTrace


private theorem site_ext
    {left right : CodeSite (sourceHost := host) (targetHost := host) afterSecondEnvironment pathGraph pathGraph 1 0}
    (low : left.low = right.low) (high : left.high = right.high) : left = right := by
  cases left
  cases right
  cases low
  cases high
  rfl

private def thirdOutcome (actual : SignatureNativeCoherentFieldTrace.Step (sourceHost := host) (targetHost := host)
    afterSecondEnvironment writtenPath pathGraph pathGraph) :
    {witness : codeSite.Accepted // actual = .codeIdentity codeSite witness} := by
  cases actual with
  | ordinary impossible _ => exact impossible.elim
  | codeIdentity selected coherent =>
    have same : selected = codeSite := site_ext
      (Option.some.inj (selected.lowFound.symm.trans codeSite.lowFound))
      (Option.some.inj (selected.highFound.symm.trans codeSite.highFound))
    cases same
    exact ⟨coherent, rfl⟩

/-- The comparison chosen by the actual reader keeps both originally
selected endpoint maps. Its path is the reader's returned witness. -/
def compiledPath : codeSite.Accepted := (thirdOutcome pathStep).val

theorem compiledPath_read :
    reader pathReads pathReads afterSecondEnvironment pathGraph pathGraph =
      some (.codeIdentity codeSite compiledPath) :=
  pathStep_read.trans (congrArg some (thirdOutcome pathStep).property)

private theorem cast_no_strict {first next : IdentityField.{0}} (same : first = next)
    (comparison : HomotopySquare next next (Map.identityMap next.base))
    (obstructed : ¬ ∃ strict : IdentityField.Square next next (Map.identityMap next.base),
      strict.lower = comparison.lower ∧ strict.upper = comparison.upper) :
    ¬ ∃ strict : IdentityField.Square first first (Map.identityMap first.base),
      let casted := cast (congrArg (fun field => HomotopySquare field field (Map.identityMap field.base))
        same.symm) comparison
      strict.lower = casted.lower ∧ strict.upper = casted.upper := by
  cases same
  exact obstructed

/-- The actual recursive compiler accepts a coherent comparison whose
chosen endpoint maps admit no strict square. -/
theorem compiledPath_not_strict :
    ¬ ∃ strict : IdentityField.Square (identityAt pathGraph) (identityAt pathGraph) (Id),
      strict.lower = compiledPath.square.lower ∧ strict.upper = compiledPath.square.upper := by
  rintro ⟨strict, low, high⟩
  apply cast_no_strict identityAt_path homotopyComparison no_strict_comparison
  exact ⟨strict, low.trans (compiledPath.lower_exact.trans selectedPath.lower_exact.symm),
    high.trans (compiledPath.upper_exact.trans selectedPath.upper_exact.symm)⟩


section CubicalComparison

open SignatureAlgebraMapCubes (At constant atZero atZero_constant constant_atZero)
open SignatureNativeFieldCubes (CodeComparison readMap)

abbrev UniverseCube (rank : Nat) :=
  At (source := ⟨parameter, vertexCode⟩) (target := ⟨parameter, vertexCode⟩) (Id) rank

abbrev CodeCube (rank : Nat) :=
  Square (source := identityAt pathGraph) (target := identityAt pathGraph) (Id) rank

private def initialCubes (rank : Nat) :
    SignatureNativeFieldAnchors.Environment (first := start) (next := start) (Id) (Id) (Id) rank :=
  fun _ => none

variable {rank : Nat} (firstMap nextMap : UniverseCube rank)

private def firstCubeStep : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
    (initialCubes rank) .typeUniverse firstGraph firstGraph :=
  .universe firstMap

private def afterFirstCubes := (firstCubeStep firstMap).nextEnvironment

private def secondCubeStep : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
    (afterFirstCubes firstMap) .typeUniverse secondGraph secondGraph :=
  .universe nextMap

private def afterSecondCubes := (secondCubeStep firstMap nextMap).nextEnvironment

private def lowCubeAnchor : SignatureNativeFieldAnchors.Anchor (first := afterSecond) (next := afterSecond)
    secondGraph.lift secondGraph.lift (Id) rank 1 :=
  (SignatureNativeFieldAnchors.Anchor.fresh (first := start) (next := start) firstGraph firstGraph firstMap).weaken
    secondGraph secondGraph

private def highCubeAnchor : SignatureNativeFieldAnchors.Anchor (first := afterSecond) (next := afterSecond)
    secondGraph.lift secondGraph.lift (Id) rank 0 :=
  SignatureNativeFieldAnchors.Anchor.fresh (first := afterFirst) (next := afterFirst) secondGraph secondGraph nextMap

def readLowCube : At (source := (identityAt pathGraph).endpoint false)
    (target := (identityAt pathGraph).endpoint false) (Id) rank :=
  readMap (lowCubeAnchor firstMap) checkedFirstCode checkedFirstCode

def readHighCube : At (source := (identityAt pathGraph).endpoint true)
    (target := (identityAt pathGraph).endpoint true) (Id) rank :=
  readMap (highCubeAnchor nextMap) checkedSecondCode checkedSecondCode

private def compareCodeCube (whole : CodeCube rank)
    (atLow : whole.lower = readLowCube firstMap) (atHigh : whole.upper = readHighCube nextMap) :
    CodeComparison (sourceHost := host) (targetHost := host) (afterSecondCubes firstMap nextMap)
      pathGraph pathGraph 1 0 :=
  ⟨lowCubeAnchor firstMap, highCubeAnchor nextMap, rfl, rfl,
    checkedFirstCode, checkedFirstCode, checkedSecondCode, checkedSecondCode, whole, atLow, atHigh⟩

private def joinCubeTrace {scope : SignatureKaposiKovacsSyntax.Scope.{0}} {form : TypeForm scope.total}
    {raw : RawType} {rest : SignatureKaposiKovacsSyntax.RawSignature}
    {p : Map parameter scope.total} {graph : Graph form p} {native : RawType.Derives host scope raw form}
    {fields : Fields host (scope.bind form) rest}
    {suffix : OverMap (basePrefix fields) graph.lift}
    {environment : SignatureNativeFieldAnchors.Environment p p (Id) rank}
    (step : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment raw graph graph)
    (accepted : SignatureNativeFieldCubes.Trace fields fields suffix suffix step.nextEnvironment) :
    SignatureNativeFieldCubes.Trace (.extend form native fields) (.extend form native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment := by
  let Ready (parts : (selected : Graph form p) × OverMap (basePrefix fields) selected.lift) :=
    (morphism : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
        environment raw parts.1 parts.1) ×
      SignatureNativeFieldCubes.Trace fields fields parts.2 parts.2 morphism.nextEnvironment
  let chosen : Ready ⟨graph, suffix⟩ := ⟨step, accepted⟩
  let actual : Ready (split (basePrefix fields) (join (basePrefix fields) graph suffix)) :=
    (split_join (basePrefix fields) graph suffix).symm ▸ chosen
  exact .extend actual.1 actual.2

/-- The whole-field presheaf of the two actual selected native model
charts. The original syntax and both original derivations are fixed. -/
def comparisonSpace : Presheaf.{2} :=
  SignatureNativeFieldCubes.traces chosenChart chosenChart (Id)

/-- Compare the three checked fields in every rank, using arbitrary
universe-map cubes and the whole coherent square over their actual reads. -/
def traceCube (whole : CodeCube rank)
    (atLow : whole.lower = readLowCube firstMap) (atHigh : whole.upper = readHighCube nextMap) :
    comparisonSpace.At rank :=
  ⟨initialCubes rank, joinCubeTrace (native := RawType.Derives.typeUniverse start) (firstCubeStep firstMap)
    (joinCubeTrace (native := RawType.Derives.typeUniverse afterFirst) (secondCubeStep firstMap nextMap)
      (joinCubeTrace (native := pathReads) (.codeIdentity (compareCodeCube firstMap nextMap whole atLow atHigh))
        (.empty finalChart finalChart _)))⟩

private theorem readVertex {index : Nat}
    (anchor : Anchor (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) index)
    {domain : Term afterSecond.total russellUniverse.{0}}
    (reads : SignatureKaposiKovacsSyntax.RawTerm.code host afterSecond (.variable index) = some domain) :
    readMap (SignatureNativeFieldAnchors.Anchor.ofVertex anchor) reads reads =
      constant (source := ⟨parameter, secondGraph.lift.thenMap domain.name⟩)
        (target := ⟨parameter, secondGraph.lift.thenMap domain.name⟩) (base := Id)
        (pointFibre anchor reads reads) := by
  let rooted := SignatureNativeFieldAnchors.Anchor.ofVertex anchor
  have same := rooted.atCodes_vertex
    (Option.some.inj (reads.symm.trans (rooted.names.first.read host)))
    (Option.some.inj (reads.symm.trans (rooted.names.next.read host)))
  have found : atZero (readMap rooted reads reads) = pointFibre rooted.vertex reads reads := same
  have native : atZero (readMap rooted reads reads) = pointFibre anchor reads reads :=
    found.trans (congrArg (fun actual => pointFibre actual reads reads)
      (SignatureNativeFieldAnchors.Anchor.vertex_ofVertex anchor))
  exact (constant_atZero _).symm.trans (congrArg
    (constant (source := ⟨parameter, secondGraph.lift.thenMap domain.name⟩)
      (target := ⟨parameter, secondGraph.lift.thenMap domain.name⟩) (base := Id)) native)

private theorem compiledLow : compiledPath.cube.lower = readLowCube (constant lower) :=
  compiledPath.cube_lower.trans (readVertex lowAnchor checkedFirstCode).symm

private theorem compiledHigh : compiledPath.cube.upper = readHighCube (constant upper) :=
  compiledPath.cube_upper.trans (readVertex highAnchor checkedSecondCode).symm

def compiledCodeCube :=
  compareCodeCube (constant lower) (constant upper) compiledPath.cube compiledLow compiledHigh

theorem compiledCodeCube_reads : readZero compiledCodeCube.square = compiledPath.square :=
  compiledPath.cube_reads

/-- At rank zero the recursive cube uses precisely the path and both
anchor maps returned by the admitted comparison reader. -/
def compiledTraceCube : comparisonSpace.At 0 :=
  traceCube (constant lower) (constant upper) compiledCodeCube.square compiledCodeCube.atLow compiledCodeCube.atHigh

/-- The single selected comparison gives a degenerate cube at every
rank of the genuine recursive presheaf. -/
def degenerateTraceCube (rank : Nat) : comparisonSpace.At rank :=
  comparisonSpace.restrict compiledTraceCube (fun index => index.elim0)

private theorem constantLabel_idempotent (label : Bool) :
    (constantLabel label).thenFamily (constantLabel label) = constantLabel label := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun site => cubeAt site (fun _ => label)) ((constantLabel label).over point)

private theorem transport_idempotent {before after : IdentityField.{0}} (same : before = after) (side : Bool)
    {fibre : UniverseField.MapOver (before.endpoint side) (before.endpoint side) (Map.identityMap before.base)}
    {original : UniverseField.MapOver (after.endpoint side) (after.endpoint side) (Map.identityMap after.base)}
    (agrees : HEq fibre original) (idempotent : original.thenFamily original = original) :
    fibre.thenFamily fibre = fibre := by
  cases same
  exact (eq_of_heq agrees).symm ▸ idempotent

private theorem compiledLower_idempotent :
    compiledPath.square.lower.thenFamily compiledPath.square.lower = compiledPath.square.lower :=
  transport_idempotent identityAt_path false
    ((heq_of_eq compiledPath.lower_exact).trans (pointFibre_heq lowAnchor checkedFirstCode))
    (constantLabel_idempotent false)

private theorem compiledUpper_idempotent :
    compiledPath.square.upper.thenFamily compiledPath.square.upper = compiledPath.square.upper :=
  transport_idempotent identityAt_path true
    ((heq_of_eq compiledPath.upper_exact).trans (pointFibre_heq highAnchor checkedSecondCode))
    (constantLabel_idempotent (!observedBit))

/-- Compose the original nonstrict whole square with itself. This
performs the chosen Kan concatenation, keeping both original maps. -/
def composedCodeCube : CodeCube 0 :=
  SignatureCodeIdentityMapCubes.compose compiledCodeCube.square compiledCodeCube.square

theorem composedCodeCube_lower : composedCodeCube.lower = compiledCodeCube.square.lower :=
  (SignatureAlgebraMapCubes.thenMap_constant compiledPath.square.lower compiledPath.square.lower).trans
    (congrArg constant compiledLower_idempotent)

theorem composedCodeCube_upper : composedCodeCube.upper = compiledCodeCube.square.upper :=
  (SignatureAlgebraMapCubes.thenMap_constant compiledPath.square.upper compiledPath.square.upper).trans
    (congrArg constant compiledUpper_idempotent)

def composedTraceCube : comparisonSpace.At 0 :=
  traceCube (constant lower) (constant upper) composedCodeCube (composedCodeCube_lower.trans compiledLow)
    (composedCodeCube_upper.trans compiledHigh)

/-- The composed whole code cube still has no strict comparison with
the two actual endpoint maps. -/
theorem composedCodeCube_not_strict :
    ¬ ∃ strict : IdentityField.Square (identityAt pathGraph) (identityAt pathGraph) (Id),
      strict.lower = (readZero composedCodeCube).lower ∧ strict.upper = (readZero composedCodeCube).upper := by
  rintro ⟨strict, first, next⟩
  apply compiledPath_not_strict
  refine ⟨strict, first.trans ?_, next.trans ?_⟩
  · exact (congrArg atZero composedCodeCube_lower).trans (atZero_constant _)
  · exact (congrArg atZero composedCodeCube_upper).trans (atZero_constant _)

private theorem joinCubeTrace_thenMap {scope : SignatureKaposiKovacsSyntax.Scope.{0}}
    {form : TypeForm scope.total} {raw : RawType} {rest : SignatureKaposiKovacsSyntax.RawSignature}
    {p : Map parameter scope.total} {graph : Graph form p} {native : RawType.Derives host scope raw form}
    {fields : Fields host (scope.bind form) rest}
    {suffix : OverMap (basePrefix fields) graph.lift}
    {environment other : SignatureNativeFieldAnchors.Environment p p (Id) rank}
    (first : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment raw graph graph)
    (next : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      other raw graph graph)
    (left : SignatureNativeFieldCubes.Trace fields fields suffix suffix first.nextEnvironment)
    (right : SignatureNativeFieldCubes.Trace fields fields suffix suffix next.nextEnvironment) :
    (joinCubeTrace (native := native) first left).thenMap (joinCubeTrace (native := native) next right) =
      joinCubeTrace (native := native) (first.thenMap next)
        ((first.nextEnvironment_thenMap next).symm ▸ left.thenMap right) := by
  let Parts := (selected : Graph form p) × OverMap (basePrefix fields) selected.lift
  let Ready (part : Parts) (env : SignatureNativeFieldAnchors.Environment p p (Id) rank) :=
    (head : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host) env raw part.1 part.1) ×
      SignatureNativeFieldCubes.Trace fields fields part.2 part.2 head.nextEnvironment
  let merge (part : Parts) (one : Ready part environment) (two : Ready part other) :
      Ready part (environment.thenMap other host) :=
    ⟨one.1.thenMap two.1, (one.1.nextEnvironment_thenMap two.1).symm ▸ one.2.thenMap two.2⟩
  have preserve {before after : Parts} (same : before = after)
      (one : Ready before environment) (two : Ready before other) :
      merge after (same ▸ one) (same ▸ two) = same ▸ merge before one two := by
    cases same
    rfl
  let joined := join (basePrefix fields) graph suffix
  let parts := split (basePrefix fields) joined
  let exactParts : (⟨graph, suffix⟩ : Parts) = parts := (split_join (basePrefix fields) graph suffix).symm
  exact congrArg (fun chosen : Ready parts (environment.thenMap other host) =>
    (SignatureNativeFieldCubes.Trace.extend chosen.1 chosen.2 :
      SignatureNativeFieldCubes.Trace (.extend form native fields) (.extend form native fields)
        joined joined (environment.thenMap other host)))
    (preserve exactParts ⟨first, left⟩ ⟨next, right⟩)

/-- Recursive composition on the same admitted native model, at every
rank of its actual comparison presheaf. -/
def comparisonComposition :
    Map (SignatureNativeFieldCubes.composableTraces chosenChart chosenChart chosenChart (Id) (Id)) comparisonSpace :=
  SignatureNativeFieldCubes.composeTraces chosenChart chosenChart chosenChart (Id) (Id)

/-- Compose two copies of the actual nonstrict compiler witness using
the complete recursive presheaf operation. -/
def recursiveComposite : comparisonSpace.At 0 :=
  comparisonComposition.apply (compiledTraceCube, compiledTraceCube)

theorem recursiveComposite_finalEnvironment :
    recursiveComposite.2.finalEnvironment =
      compiledTraceCube.2.finalEnvironment.thenMap compiledTraceCube.2.finalEnvironment host :=
  compiledTraceCube.2.finalEnvironment_thenMap compiledTraceCube.2


private def unjoinCubeTrace {scope : SignatureKaposiKovacsSyntax.Scope.{0}}
    {form : TypeForm scope.total} {raw : RawType} {rest : SignatureKaposiKovacsSyntax.RawSignature}
    {p : Map parameter scope.total} (graph : Graph form p) {native : RawType.Derives host scope raw form}
    {fields : Fields host (scope.bind form) rest}
    (suffix : OverMap (basePrefix fields) graph.lift)
    {environment : SignatureNativeFieldAnchors.Environment p p (Id) rank}
    (trace : SignatureNativeFieldCubes.Trace (.extend form native fields) (.extend form native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment) :
    (head : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host) environment raw graph graph) ×
      SignatureNativeFieldCubes.Trace fields fields suffix suffix head.nextEnvironment := by
  let parts := split (basePrefix fields) (join (basePrefix fields) graph suffix)
  let Ready (part : (selected : Graph form p) × OverMap (basePrefix fields) selected.lift) :=
    (head : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment raw part.1 part.1) ×
      SignatureNativeFieldCubes.Trace fields fields part.2 part.2 head.nextEnvironment
  have chosen : Ready parts := by
    cases trace with
    | extend head tail => exact ⟨head, tail⟩
  exact cast (congrArg Ready (split_join (basePrefix fields) graph suffix)) chosen

private theorem unjoinCubeTrace_join {scope : SignatureKaposiKovacsSyntax.Scope.{0}}
    {form : TypeForm scope.total} {raw : RawType} {rest : SignatureKaposiKovacsSyntax.RawSignature}
    {p : Map parameter scope.total} {graph : Graph form p} {native : RawType.Derives host scope raw form}
    {fields : Fields host (scope.bind form) rest}
    {suffix : OverMap (basePrefix fields) graph.lift}
    {environment : SignatureNativeFieldAnchors.Environment p p (Id) rank}
    (step : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment raw graph graph)
    (tail : SignatureNativeFieldCubes.Trace fields fields suffix suffix step.nextEnvironment) :
    unjoinCubeTrace graph suffix (joinCubeTrace (native := native) step tail) = ⟨step, tail⟩ := by
  have cancellation {ι : Type 1} (family : ι → Type 2) {a b : ι} (same : b = a) (chosen : family a) :
      cast (congrArg family same) (same.symm ▸ chosen : family b) = chosen := by
    cases same
    rfl
  let Ready (part : (selected : Graph form p) × OverMap (basePrefix fields) selected.lift) :=
    (head : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment raw part.1 part.1) ×
      SignatureNativeFieldCubes.Trace fields fields part.2 part.2 head.nextEnvironment
  exact cancellation Ready (split_join (basePrefix fields) graph suffix) ⟨step, tail⟩

private def codeOfSelectedStep {environment : SignatureNativeFieldAnchors.Environment
    (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) rank}
    (compared : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
      environment writtenPath pathGraph pathGraph) : CodeCube rank := by
  cases compared with
  | codeIdentity value => exact value.square

private def codeAtPath {environment : SignatureNativeFieldAnchors.Environment
    (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) rank}
    (trace : SignatureNativeFieldCubes.Trace pathFields pathFields pathChart pathChart environment) : CodeCube rank :=
  codeOfSelectedStep (unjoinCubeTrace pathGraph finalChart trace).1

private def codeAtSecond {environment : SignatureNativeFieldAnchors.Environment
    (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank}
    (trace : SignatureNativeFieldCubes.Trace secondFields secondFields secondChart secondChart environment) : CodeCube rank :=
  codeAtPath (unjoinCubeTrace secondGraph pathChart trace).2

/-- Read the code comparison at its actual written location. -/
def codeAtTrace (trace : comparisonSpace.At rank) : CodeCube rank :=
  codeAtSecond (unjoinCubeTrace firstGraph secondChart trace.2).2

private theorem codeAtPath_cast {before after : SignatureNativeFieldAnchors.Environment
    (first := afterSecond) (next := afterSecond) secondGraph.lift secondGraph.lift (Id) rank} (same : before = after)
    (trace : SignatureNativeFieldCubes.Trace pathFields pathFields pathChart pathChart before) :
    codeAtPath (same ▸ trace : SignatureNativeFieldCubes.Trace pathFields pathFields pathChart pathChart after) =
      codeAtPath trace := by
  cases same
  rfl

private theorem codeAtSecond_cast {before after : SignatureNativeFieldAnchors.Environment
    (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank} (same : before = after)
    (trace : SignatureNativeFieldCubes.Trace secondFields secondFields secondChart secondChart before) :
    codeAtSecond (same ▸ trace : SignatureNativeFieldCubes.Trace secondFields secondFields secondChart secondChart after) =
      codeAtSecond trace := by
  cases same
  rfl


/-- Recursive composition computes the same whole code-identity cube
that was obtained by composing the selected local witness. -/
theorem recursiveComposite_code :
    codeAtTrace recursiveComposite = composedCodeCube := by
  change codeAtSecond (unjoinCubeTrace firstGraph secondChart
    (compiledTraceCube.2.thenMap compiledTraceCube.2)).2 = composedCodeCube
  simp only [compiledTraceCube, traceCube]
  rw (config := {transparency := .default}) [joinCubeTrace_thenMap, unjoinCubeTrace_join, codeAtSecond_cast]
  unfold codeAtSecond
  rw (config := {transparency := .default}) [joinCubeTrace_thenMap, unjoinCubeTrace_join, codeAtPath_cast, joinCubeTrace_thenMap]
  unfold codeAtPath
  rw (config := {transparency := .default}) [unjoinCubeTrace_join]
  rfl

/-- The whole recursive operation preserves the obstruction to a
strict comparison at the code-identity field. -/
theorem recursiveComposite_code_not_strict :
    ¬ ∃ strict : IdentityField.Square (identityAt pathGraph) (identityAt pathGraph) (Id),
      strict.lower = (readZero (codeAtTrace recursiveComposite)).lower ∧
        strict.upper = (readZero (codeAtTrace recursiveComposite)).upper := by
  rw [recursiveComposite_code]
  exact composedCodeCube_not_strict

end CubicalComparison

end RecursiveComparison

end

end NatCubical.Glue.Sections.SignatureNativeCoherentFieldExample
