import CubicalLexicalDirectFusionFrameOverlap
import CubicalLexicalDirectScriptAscriptionPeaks
import CubicalLexicalDirectRankedWallMerges

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open SimpleFunctions (ReductionJoin)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n}
variable {decls : VariableDeclarations scope}

section ActualThreeCuts

variable {first : SubstitutionContext} {mid : Presheaf.{0}} {middle : Telescope mid m}
variable (midDecls : VariableDeclarations middle)
variable {firstWrite : LexicalSubstitution first.m first.target.dimensionCount m middle.dimensionCount}
variable (move : Geometry first.target middle firstWrite)
variable {lastWrite : LexicalSubstitution m middle.dimensionCount n scope.dimensionCount}
variable (last : Geometry middle scope lastWrite)
variable {body : CutSource first.source first.sourceDecls} {goal : ExpectedType context}
variable {read : SurfaceReading first.source}

local notation "CombinedLine" => Geometry.thenDo move last

private def alignFirstPullIso (original : SurfaceReading first.target)
    (choice : FibrantIso ((original.type.reindex move.map).reindex last.map) goal.type)
    (same : original = read.pull first.target first.geometry.map) :
    FibrantIso (((read.type.reindex first.geometry.map).reindex move.map).reindex last.map) goal.type :=
  cast (congrArg (fun reading : SurfaceReading first.target =>
    FibrantIso ((reading.type.reindex move.map).reindex last.map) goal.type) same) choice

private theorem reuseOuterOffer (original : SurfaceReading first.target)
    (choice : FibrantIso ((original.type.reindex move.map).reindex last.map) goal.type)
    (same : original = read.pull first.target first.geometry.map)
    (offered : host.lexical.conversions.query (.pull original.formation (last.map.thenMap move.map)) goal.form =
      some (fusedCutConversion move.map last.map choice)) :
    host.lexical.conversions.query
      (.pull (.pull read.formation first.geometry.map) (CombinedLine).map) goal.form =
      some (fusedCutConversion move.map last.map (alignFirstPullIso move last original choice same)) := by
  subst original
  rw [← ParameterDecorated.pull_formation read.term first.target first.geometry.map]
  unfold alignFirstPullIso
  exact offered

/-- The final query is determined by the actual original choice and
the two canonical comparisons of composed pullbacks. -/
def CutFusionPremises.requiredTotalIso
    (before : CutFusionPremises (first := first.next middle midDecls move) scope last host (.cut first body) goal)
    (accepted : Derives host body read) :
    FibrantIso (read.type.reindex ((CombinedLine).map.thenMap first.geometry.map)) goal.type :=
  let original := alignFirstPullIso move last before.initial before.stagedIso
    (CutSource.sameReading before.checked (Derives.cut (ctx := first) accepted))
  fusedCutConversion first.geometry.map (CombinedLine).map (fusedCutConversion move.map last.map original)

/-- After the two outer cuts have fused, the original successful
conversion is exactly the staged query for one further fusion.
The new query concerns only the final single-pull formation. -/
def CutFusionPremises.fuseRemaining
    (before : CutFusionPremises (first := first.next middle midDecls move) scope last host (.cut first body) goal)
    (accepted : Derives host body read)
    (fullOffer : host.lexical.conversions.query
      (.pull read.formation ((CombinedLine).map.thenMap first.geometry.map)) goal.form =
      some (CutFusionPremises.requiredTotalIso midDecls move last before accepted)) :
    CutFusionPremises scope (CombinedLine) host body goal := by
  have actual : before.initial = read.pull first.target first.geometry.map :=
    CutSource.sameReading before.checked (Derives.cut (ctx := first) accepted)
  let choice := alignFirstPullIso move last before.initial before.stagedIso actual
  refine ⟨read, accepted, fusedCutConversion move.map last.map choice, ?_, fullOffer⟩
  exact reuseOuterOffer move last before.initial before.stagedIso actual before.fusedOffered

end ActualThreeCuts

private theorem identityFusion_weight {first next : CutSource scope decls}
    (step : IdentityFusionRoot host first next) : first.reductionWeight = next.reductionWeight := by
  cases step with
  | bridge erased fused =>
    cases erased
    cases fused
    rfl

/-- A three-cut peak has two outer fusion steps or an inner identity
fusion under the remaining cut. Both type and code branches retain
their actual outer annotation. -/
inductive TripleCutFusionRepairRoot (host : Host) : {context : Presheaf.{0}} → {n : Nat} →
    {scope : Telescope context n} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | type {last : SubstitutionContext}
      {written : Expr .formation last.m last.target.dimensionCount}
      {staged moved : CutSource last.source last.sourceDecls}
      {left joined : CutSource last.target last.targetDecls}
      (outer : CutFusionRoot host (.ascribeBuilt written (.cut last staged)) left)
      (inner : IdentityFusionRoot host staged moved)
      (finish : CutFusionRoot host left joined) :
      TripleCutFusionRepairRoot host (.ascribeBuilt written (.cut last moved)) joined
  | code {last : SubstitutionContext}
      {written : Expr .code last.m last.target.dimensionCount}
      {staged moved : CutSource last.source last.sourceDecls}
      {left joined : CutSource last.target last.targetDecls}
      (outer : CutFusionRoot host (.ascribeBuiltCode written (.cut last staged)) left)
      (inner : IdentityFusionRoot host staged moved)
      (finish : CutFusionRoot host left joined) :
      TripleCutFusionRepairRoot host (.ascribeBuiltCode written (.cut last moved)) joined

theorem TripleCutFusionRepairRoot.checked {first next : CutSource scope decls}
    (edge : TripleCutFusionRepairRoot host first next) : Nonempty (PrincipalComputation host first next) := by
  have assemble {source left right changed : CutSource scope decls}
      (outer : CutFusionRoot host source left) (finish : CutFusionRoot host left right)
      (change : ContextualEquality host source changed) : Nonempty (PrincipalComputation host changed right) := by
    obtain ⟨head⟩ := outer.exact
    obtain ⟨tail⟩ := finish.exact
    let whole := head.thenRead tail
    obtain ⟨moved, accepted, reads⟩ := change.transport whole.sourceAt
    exact ⟨⟨moved, whole.after, accepted, whole.targetAt, reads.symm.trans whole.reads⟩⟩
  cases edge with
  | type outer inner finish =>
    obtain ⟨checked⟩ := inner.exact
    exact assemble outer finish (.ascribeBuilt _ (.principal (checked.underCut _)))
  | code outer inner finish =>
    obtain ⟨checked⟩ := inner.exact
    exact assemble outer finish (.ascribeBuiltCode _ (.principal (checked.underCut _)))

theorem TripleCutFusionRepairRoot.decreases {first next : CutSource scope decls}
    (edge : TripleCutFusionRepairRoot host first next) : next.reductionWeight < first.reductionWeight := by
  cases edge with
  | type outer inner finish | code outer inner finish =>
    have descent := Nat.lt_trans finish.decreases outer.decreases
    simp only [reductionWeight] at descent ⊢
    rwa [← identityFusion_weight inner]

/-- The repair expands through the original written triple source,
retaining both old fusion proofs as directed edges. -/
theorem TripleCutFusionRepairRoot.expands {base : RootRelation}
    {first next : CutSource scope decls} (edge : TripleCutFusionRepairRoot host first next)
    (fusion : IncludesCutFusion base host) (identity : IncludesIdentityFusion base host) :
    SourceConversion base first next := by
  cases edge with
  | type outer inner finish =>
    exact .more (.inr (.ascribeBuilt _ (.cut _ (.root (identity inner)))))
      (.more (.inl (.root (fusion outer))) (.single (.inl (.root (fusion finish)))))
  | code outer inner finish =>
    exact .more (.inr (.ascribeBuiltCode _ (.cut _ (.root (identity inner)))))
      (.more (.inl (.root (fusion outer))) (.single (.inl (.root (fusion finish)))))

def withTripleCutFusion (base : RootRelation) (host : Host) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ TripleCutFusionRepairRoot host first next⟩

theorem withTripleCutFusion_sound {base : RootRelation} (sound : RootSound base host) :
    RootSound (withTripleCutFusion base host) host := by
  intro _ _ _ _ _ _ edge
  rcases edge with old | repair
  · exact sound old
  · obtain ⟨checked⟩ := repair.checked
    exact .principal checked

theorem withTripleCutFusion_conversion_iff {base : RootRelation}
    (fusion : IncludesCutFusion base host) (identity : IncludesIdentityFusion base host)
    (first next : CutSource scope decls) :
    SourceConversion (withTripleCutFusion base host) first next ↔ SourceConversion base first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    exact edge.elim (fun old => .single (.inl (.root old))) (fun repair => repair.expands fusion identity)
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem withTripleCutFusion_stronglyNormalizing {base : RootRelation}
    (older : ∀ {first next : CutSource scope decls},
      ContextStep base first next → WallRankLt (fullWallResidualRank next) (fullWallResidualRank first)) :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (withTripleCutFusion base host) first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro next first step
  rcases ContextStep.splitRootUnion (left := base) (right := (⟨TripleCutFusionRepairRoot host⟩ : RootRelation)) step
    with old | new
  · exact older old
  · exact .left _ _ (new.decreases (fun edge => edge.decreases))

theorem TripleCutFusionRepairRoot.join {rule : RootRelation} {left nested joined : CutSource scope decls}
    (finish : CutFusionRoot host left joined) (repair : TripleCutFusionRepairRoot host nested joined)
    (fusion : IncludesCutFusion rule host)
    (includes : ∀ {first next : CutSource scope decls}, TripleCutFusionRepairRoot host first next → rule.moves first next) :
    ReductionJoin (ContextStep rule) left nested :=
  ⟨joined, .single (.root (fusion finish)), .single (.root (includes repair))⟩

section RecoverTriplePeak

variable {first : SubstitutionContext} {mid : Presheaf.{0}} {middle : Telescope mid m}
variable (midDecls : VariableDeclarations middle)
variable {firstWrite : LexicalSubstitution first.m first.target.dimensionCount m middle.dimensionCount}
variable (move : Geometry first.target middle firstWrite)
variable {lastWrite : LexicalSubstitution m middle.dimensionCount n scope.dimensionCount}
variable (last : Geometry middle scope lastWrite)
variable {body : CutSource first.source first.sourceDecls} {read : SurfaceReading first.source}

local notation "NextCut" => SubstitutionContext.next first middle midDecls move
local notation "LastCut" => SubstitutionContext.next NextCut scope decls last
local notation "CombinedLine" => Geometry.thenDo move last

/-- An actual inner identity bridge and a successful final conversion
suffice to replay both branches of a triple cut under a type ascription. -/
theorem CutFusionPremises.tripleTypeRepair {goal : ExpectedType context}
    (outer : CutFusionPremises (first := NextCut) scope last host (.cut first body) goal)
    (bodyAt : Derives host body read)
    (fullOffer : host.lexical.conversions.query
      (.pull read.formation ((CombinedLine).map.thenMap first.geometry.map)) goal.form =
      some (CutFusionPremises.requiredTotalIso midDecls move last outer bodyAt))
    {written : Expr .formation n scope.dimensionCount} {metadata}
    (formed : Forms host scope decls written ⟨goal, metadata⟩)
    {bridged : CutSource middle midDecls}
    (inner : IdentityFusionRoot host (stagedCuts middle midDecls move body) bridged) :
    CutFusionRoot host (.ascribeBuilt written (fusedCut (first := NextCut) scope decls last (.cut first body)))
      (.ascribeBuilt written (fusedCut scope decls (CombinedLine) body)) ∧
    TripleCutFusionRepairRoot host (.ascribeBuilt written (.cut (LastCut) bridged))
      (.ascribeBuilt written (fusedCut scope decls (CombinedLine) body)) := by
  let finish : CutFusionRoot host (.ascribeBuilt written (stagedCuts scope decls (CombinedLine) body))
      (.ascribeBuilt written (fusedCut scope decls (CombinedLine) body)) :=
    .type (CutFusionPremises.fuseRemaining midDecls move last outer bodyAt fullOffer) formed
  exact ⟨finish, .type (last := LastCut) (.type outer formed) inner finish⟩

/-- Code ascriptions replay the same two cuts while keeping their
actual selected decoded formation and code check. -/
theorem CutFusionPremises.tripleCodeRepair {codeRead : Reading context}
    (outer : CutFusionPremises (first := NextCut) scope last host (.cut first body) codeRead.formed.expected)
    (bodyAt : Derives host body read)
    (fullOffer : host.lexical.conversions.query
      (.pull read.formation ((CombinedLine).map.thenMap first.geometry.map)) codeRead.formed.expected.form =
      some (CutFusionPremises.requiredTotalIso midDecls move last outer bodyAt))
    {written : Expr .code n scope.dimensionCount} (formed : Forms host scope decls written codeRead)
    {bridged : CutSource middle midDecls}
    (inner : IdentityFusionRoot host (stagedCuts middle midDecls move body) bridged) :
    CutFusionRoot host (.ascribeBuiltCode written (fusedCut (first := NextCut) scope decls last (.cut first body)))
      (.ascribeBuiltCode written (fusedCut scope decls (CombinedLine) body)) ∧
    TripleCutFusionRepairRoot host (.ascribeBuiltCode written (.cut (LastCut) bridged))
      (.ascribeBuiltCode written (fusedCut scope decls (CombinedLine) body)) := by
  let finish : CutFusionRoot host (.ascribeBuiltCode written (stagedCuts scope decls (CombinedLine) body))
      (.ascribeBuiltCode written (fusedCut scope decls (CombinedLine) body)) :=
    .code (CutFusionPremises.fuseRemaining midDecls move last outer bodyAt fullOffer) formed
  exact ⟨finish, .code (last := LastCut) (.code outer formed) inner finish⟩

end RecoverTriplePeak

/-- The directed triple repair conservatively augments the actual
script computation rules on literal written terms. -/
theorem scriptComputation_withTripleCutFusion_conversion_iff (host : Host) (first next : CutSource scope decls) :
    SourceConversion (withTripleCutFusion (scriptComputationRules host) host) first next ↔
      SourceConversion (scriptComputationRules host) first next :=
  withTripleCutFusion_conversion_iff (scriptComputation_includesCutFusion host)
    (scriptComputation_includesIdentityFusion host) first next

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.TripleCutFusionExample

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private abbrev site := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default site
private def first := SubstitutionContext.singleDimension declarations .top
private def middleMap := Geometry.identity site
private def lastMap := Geometry.identity site
private abbrev second := first.next site declarations middleMap
private abbrev third := second.next site declarations lastMap
private abbrev upperPair := middleMap.thenDo lastMap

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let type : Small context := fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩
  let member : Section type := ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given type) member)

private abbrev input := numeral first.source
private abbrev f := first.geometry.map
private abbrev g := middleMap.map
private abbrev h := lastMap.map

private def innerGoal : ExpectedType terminal := ⟨_, .pull (.pull input.formation f) g⟩
private def innerDirect : ExpectedType terminal := ⟨_, .pull input.formation (g.thenMap f)⟩
private def staged : ExpectedType terminal := ⟨_, .pull innerGoal.form h⟩
private def outerGoal : ExpectedType terminal := ⟨staged.type, .given staged.type⟩
private def halfway : ExpectedType terminal := ⟨_, .pull (.pull input.formation f) (h.thenMap g)⟩
private def finished : ExpectedType terminal := ⟨_, .pull input.formation ((h.thenMap g).thenMap f)⟩

private def outerIso : FibrantIso staged.type outerGoal.type := FibrantIso.identity _
private def innerIso : FibrantIso innerGoal.type innerGoal.type := FibrantIso.identity _

private inductive Request
  | inner | innerFused | outer | outerFused | finish

private def requests : Request → ConversionRequirement
  | .inner => ⟨⟨terminal, _, _, innerGoal.form, innerGoal.form⟩, innerIso⟩
  | .innerFused => ⟨⟨terminal, _, _, innerDirect.form, innerGoal.form⟩, fusedCutConversion f g innerIso⟩
  | .outer => ⟨⟨terminal, _, _, staged.form, outerGoal.form⟩, outerIso⟩
  | .outerFused => ⟨⟨terminal, _, _, halfway.form, outerGoal.form⟩, fusedCutConversion g h outerIso⟩
  | .finish => ⟨⟨terminal, _, _, finished.form, outerGoal.form⟩,
      fusedCutConversion f (h.thenMap g) (fusedCutConversion g h outerIso)⟩

private def pullDepth : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Nat
  | _, _, .pull form _ => pullDepth form + 1
  | _, _, _ => 0

private def requestTag (key : ConversionKey) : Nat × Nat := (pullDepth key.source, pullDepth key.target)

private def requestAtTag (key : ConversionKey) : Option Request :=
  match requestTag key with
  | (2, 2) => some .inner
  | (1, 2) => some .innerFused
  | (3, 0) => some .outer
  | (2, 0) => some .outerFused
  | (1, 0) => some .finish
  | _ => none

private theorem requestAtTag_exact (i : Request) : requestAtTag (requests i).key = some i := by
  cases i <;> rfl

private theorem coherent : ConversionRequirement.Coherent requests := by
  intro first next same
  have equal := Option.some.inj ((requestAtTag_exact first).symm.trans
    ((congrArg requestAtTag same).trans (requestAtTag_exact next)))
  subst next
  rfl

private def noFallback : Conversions := ⟨fun _ _ => none⟩
private noncomputable def registry : Conversions := ConversionRequirement.install requests noFallback

private noncomputable def typeName {context : Presheaf.{0}} {count : Nat} (_ : Telescope context count)
    (label : Nat) : Option (ExpectedType context) := by
  classical
  exact if whereRead : context = terminal then
    match label with
    | 0 => some (whereRead.symm ▸ outerGoal)
    | 1 => some (whereRead.symm ▸ innerGoal)
    | _ => none
  else none

private noncomputable def fixture : Host where
  lexical :=
    { conversions := registry
      typeName := typeName
      termName scope _ := some (numeral scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_} {_} _ {_} {_} _ _ => none

private abbrev body : CutSource first.source first.sourceDecls := .name 7
private abbrev wallGoal : Expr .formation 0 site.dimensionCount := .name 0
private abbrev middleGoal : Expr .formation 0 site.dimensionCount := .name 1
private abbrev initially := stagedCuts site declarations middleMap (first := first) body
private abbrev initiallyFused := fusedCut site declarations middleMap (first := first) body
private abbrev source := CutSource.ascribeBuilt wallGoal (.cut third initially)
private abbrev left := CutSource.ascribeBuilt wallGoal (fusedCut site declarations lastMap (first := second) (.cut first body))
private abbrev bridged := CutSource.ascribeBuilt middleGoal initiallyFused
private abbrev right := CutSource.ascribeBuilt wallGoal (.cut third bridged)
private abbrev target := CutSource.ascribeBuilt wallGoal (fusedCut site declarations upperPair (first := first) body)

private theorem outerForm : Forms fixture site declarations wallGoal ⟨outerGoal, none⟩ :=
  .typeName (by classical simp [fixture, typeName])

private theorem innerForm : Forms fixture site declarations middleGoal ⟨innerGoal, none⟩ :=
  .typeName (by classical simp [fixture, typeName])

private theorem bodyAt : Derives fixture body input := .name rfl

private noncomputable def firstPair : CutFusionPremises site middleMap fixture body innerGoal :=
  ⟨input, bodyAt, innerIso, ConversionRequirement.install_satisfies requests noFallback coherent .inner,
    ConversionRequirement.install_satisfies requests noFallback coherent .innerFused⟩

private noncomputable def lastPair : CutFusionPremises (first := second) site lastMap fixture (.cut first body) outerGoal :=
  ⟨input.pull site f, .cut bodyAt, outerIso, ConversionRequirement.install_satisfies requests noFallback coherent .outer,
    ConversionRequirement.install_satisfies requests noFallback coherent .outerFused⟩

private theorem innerBridge : IdentityFusionRoot fixture initially bridged := by
  let checked : SurfaceAt site innerGoal.form := ⟨firstPair.stagedRead.member, firstPair.stagedRead.term, rfl⟩
  have erase : IdentityAscriptionRoot fixture (.ascribeBuilt middleGoal initially) initially :=
    .erase (checked := checked) innerForm firstPair.stagedAt firstPair.stagedOffered
  exact .bridge erase (.type firstPair innerForm)

/-- The first cut assigns the open dimension to one. A finite
registry admits both competing checked reductions, including the
new intermediate ascription on the second branch. -/
theorem accepted_triple_peak :
    (first.thenDo site declarations upperPair).geometry.map.apply (d := 0) () = ((), intervalEndpoint true) ∧
    left ≠ right ∧
    ContextStep (scriptComputationRules fixture) source left ∧
    ContextStep (scriptComputationRules fixture) source right ∧
    ReductionJoin (ContextStep (withTripleCutFusion (scriptComputationRules fixture) fixture)) left right ∧
    Nonempty (PrincipalComputation fixture right target) := by
  have fullOffer : fixture.lexical.conversions.query finished.form outerGoal.form =
      some (CutFusionPremises.requiredTotalIso declarations middleMap lastMap lastPair bodyAt) :=
    ConversionRequirement.install_satisfies requests noFallback coherent Request.finish
  have branches : CutFusionRoot fixture left target ∧ TripleCutFusionRepairRoot fixture right target :=
    CutFusionPremises.tripleTypeRepair (decls := declarations) (first := first) (body := body)
      (read := input) declarations middleMap lastMap lastPair bodyAt fullOffer
      (written := wallGoal) outerForm (bridged := bridged) innerBridge
  obtain ⟨finish, repair⟩ := branches
  have distinct : left ≠ right := by
    intro same
    have measured := congrArg reductionWeight same
    change 4 = 5 at measured
    contradiction
  exact ⟨rfl, distinct, .root (scriptComputation_includesCutFusion fixture (.type lastPair outerForm)),
    .ascribeBuilt _ (.cut _ (.root (scriptComputation_includesIdentityFusion fixture innerBridge))),
    repair.join finish (fun step => .inl (scriptComputation_includesCutFusion fixture step)) Or.inr, repair.checked⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.TripleCutFusionExample
