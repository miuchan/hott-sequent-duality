import CubicalNativeUnifiedExtendedHeadDecision
import CubicalNativeUnifiedCCHMNormalization
import CubicalLexicalSubstitutionGeometry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedKanFull

open BoundSides (CubeSub Dimension)
open CutBoundary (FullWall)
open DependentKan (Exterior)
open DependentPaths (Ambient endpointSite genericSite generic_endpoint)
open ExtendedHeadDecision (KanHead GuardBasis)
open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading underSubstitution underSubstitution_inferred_exact)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)

set_option maxHeartbeats 650000

variable (ctx : SubstitutionContext)

def movedGuard (expression : Dimension ctx.source.dimensionCount) : WrittenFace ctx.target :=
  WrittenFace.ofScoped ctx.target (expression.subst ctx.written.dimension)

theorem movedGuard_pull (expression : Dimension ctx.source.dimensionCount) :
    (movedGuard ctx expression).interpret = (WrittenFace.ofScoped ctx.source expression).interpret.pull ctx.geometry.map :=
  ctx.geometry.writtenFace expression

private theorem sourceActive (expression : Dimension ctx.source.dimensionCount)
    (full : FullWall (movedGuard ctx expression)) (site : ctx.new.At d) :
    (WrittenFace.ofScoped ctx.source expression).interpret.face.holds (ctx.geometry.map.apply site) :=
  Eq.rec (motive := fun face _ => face.face.holds site) (full site) (movedGuard_pull ctx expression)

/-- The actual mixed route into the original active face, then
specialize the wall dimension at the upper De Morgan constant. -/
def route (expression : Dimension ctx.source.dimensionCount) (full : FullWall (movedGuard ctx expression)) :
    Map ctx.new (intervalProduct (WrittenFace.ofScoped ctx.source expression).interpret.face.context) :=
  MixedSubstitution.pairDimension
    (MixedSubstitution.insertFace ctx.geometry.map (WrittenFace.ofScoped ctx.source expression).interpret.face
      (sourceActive ctx expression full)) (DependentPaths.endpointPosition ctx.new true)

def routeCode (expression : Dimension ctx.source.dimensionCount) (full : FullWall (movedGuard ctx expression)) :
    MixedSubstitution.Code ctx.new
      (.dimension (.face ctx.source (WrittenFace.ofScoped ctx.source expression).interpret.face)) (route ctx expression full) :=
  .dimension (.face ctx.geometry.code (sourceActive ctx expression full)) (DependentPaths.endpointPosition ctx.new true)

theorem route_coordinates (expression : Dimension ctx.source.dimensionCount)
    (full : FullWall (movedGuard ctx expression)) (site : ctx.new.At d) :
    ((route ctx expression full).apply site).1.val = ctx.geometry.map.apply site ∧
      ((route ctx expression full).apply site).2 = intervalEndpoint true :=
  ⟨rfl, rfl⟩

theorem route_projects (expression : Dimension ctx.source.dimensionCount)
    (full : FullWall (movedGuard ctx expression)) :
    (route ctx expression full).thenMap (WrittenFace.ofScoped ctx.source expression).interpret.includeInterval =
      ctx.geometry.map.thenMap (endpointSite ctx.old true) :=
  Map.equal_of_apply_eq (fun _ => rfl)

private def sourceComparison (expression : Dimension ctx.source.dimensionCount)
    (full : FullWall (movedGuard ctx expression)) (ambient : Ambient ctx.old) :
    Comparison ((ambient.reindex (WrittenFace.ofScoped ctx.source expression).interpret.includeInterval).reindex
      (route ctx expression full)) ambient (ctx.geometry.map.thenMap (endpointSite ctx.old true)) :=
  route_projects ctx expression full ▸
    successiveProjection ambient (WrittenFace.ofScoped ctx.source expression).interpret.includeInterval (route ctx expression full)

private theorem transportComparison_map {A X : Presheaf.{0}} {old : Small A} {localType : Small X}
    {left right : Map X A} (same : left = right) (before : Comparison localType old left) :
    (same ▸ before : Comparison localType old right).map.value = before.map.value := by
  cases same
  rfl

private abbrev targetComparison (ambient : Ambient ctx.old) :=
  successiveProjection ambient (endpointSite ctx.old true) ctx.geometry.map

/-- Compares the two entire families selected by the written upper
route and by the original result pull. Both are Cartesian
presentations of the same chosen ambient type. -/
def resultFrame (expression : Dimension ctx.source.dimensionCount)
    (full : FullWall (movedGuard ctx expression)) (ambient : Ambient ctx.old) :
    Comparison ((ambient.reindex (WrittenFace.ofScoped ctx.source expression).interpret.includeInterval).reindex
      (route ctx expression full)) ((ambient.reindex (endpointSite ctx.old true)).reindex ctx.geometry.map)
      (Map.identityMap ctx.new) :=
  (targetComparison ctx ambient).compareAlong (sourceComparison ctx expression full ambient)

variable {width : Nat} {host : Host} {recognizer : Recognizer}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}

private theorem wall_value (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) (site : ctx.new.At d) :
    (DependentKan.sideMember ((WrittenFace.ofScoped ctx.source (guards index)).interpret)
      (head.boundary.walls index).member).apply ((route ctx (guards index) full).apply site) =
      (DependentKan.capMember true (DependentKan.compose head.boundary.fits)).apply (ctx.geometry.map.apply site) := by
  let face := (WrittenFace.ofScoped ctx.source (guards index)).interpret
  let whole := (head.boundary.walls index).member
  let chosen := (route ctx (guards index) full).apply site
  let original := ctx.geometry.map.apply site
  have atBase : chosen.1.val = original := (route_coordinates ctx (guards index) full site).1
  have atOne : chosen.2 = intervalEndpoint true := (route_coordinates ctx (guards index) full site).2
  have active : face.face.holds (ctx.old.restrict original CubeSub.identity) :=
    ((ctx.old.identity original).symm ▸ (atBase ▸ chosen.1.property : face.face.holds original))
  have reached : (⟨ctx.old.restrict original (CubeSub.identity : CubeSub d d), active⟩ : face.face.context.At d) = chosen.1 :=
    Subtype.ext ((ctx.old.identity original).trans atBase.symm)
  have row := DependentKan.compose_on_row head.boundary.fits original (CubeSub.identity : CubeSub d d) index active
  rw [head.ambient.expected.type.family.total.identity] at row
  change (DependentKan.capMember true (DependentKan.compose head.boundary.fits)).apply original =
    head.ambient.expected.type.family.total.restrict (DependentKan.sideLine face whole ⟨_, active⟩) (CubeSub.close true) at row
  rw [reached] at row
  have point : chosen =
      (intervalProduct face.face.context).restrict (genericSite face.face.context chosen.1) (CubeSub.close true) :=
    (Prod.ext rfl atOne).trans (generic_endpoint face.face.context chosen.1 true).symm
  exact (congrArg (DependentKan.sideMember face whole).apply point).trans
    (((DependentKan.sideMember face whole).natural (genericSite face.face.context chosen.1) (CubeSub.close true)).symm.trans row.symm)

/-- The selected old wall, cut by the actual newly full route and
transported through the chosen comparison, is the pulled composite.
No fullness in the original scope or target boundary-check offer is
needed. -/
theorem upperWall_exact (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
    convert (resultFrame ctx (guards index) full head.ambient.expected.type).identityIso
      ((head.boundary.walls index).member.pull (route ctx (guards index) full)) =
    (DependentKan.compose head.boundary.fits).pull ctx.geometry.map := by
  let ambient := head.ambient.expected.type
  let face := (WrittenFace.ofScoped ctx.source (guards index)).interpret
  let whole := (head.boundary.walls index).member
  let cut := route ctx (guards index) full
  let compare := resultFrame ctx (guards index) full ambient
  let upper := convert compare.identityIso (whole.pull cut)
  let original := DependentKan.compose head.boundary.fits
  let target := original.pull ctx.geometry.map
  let project := targetComparison ctx ambient
  change upper = target
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  have transported := Comparison.compareAlong_projects (change := Map.identityMap ctx.new)
    project (sourceComparison ctx (guards index) full ambient) ((whole.pull cut).member.apply site)
  have through := congrArg (fun (map : Map ((ambient.reindex face.includeInterval).reindex cut).family.total ambient.family.total) =>
    map.apply ((whole.pull cut).member.apply site)) (transportComparison_map (route_projects ctx (guards index) full)
      (successiveProjection ambient face.includeInterval cut))
  have wall : project.map.value.apply (upper.member.apply site) =
      (DependentKan.sideMember face whole).apply (cut.apply site) :=
    (congrArg project.map.value.apply (compare.identityIso_forward ((whole.pull cut).member.apply site))).trans
      (transported.trans (through.trans (congrArg (ambient.family.reindexFamilyMap face.includeInterval).value.apply
        (Section.recover_value (Comparison.canonical (ambient.reindex face.includeInterval) cut) (whole.along cut) site))))
  have atResult : project.map.value.apply (target.member.apply site) =
      (DependentKan.capMember true original).apply (ctx.geometry.map.apply site) :=
    congrArg (ambient.family.reindexFamilyMap (endpointSite ctx.old true)).value.apply
      (Section.recover_value (Comparison.canonical (ambient.reindex (endpointSite ctx.old true)) ctx.geometry.map)
        (original.along ctx.geometry.map) site)
  exact project.lift.ext ((upper.indexed site).trans (target.indexed site).symm)
    (wall.trans ((wall_value ctx head index full site).trans atResult.symm))

def original (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) : NativeCutProof ctx.source :=
  ofReading head.reading

def compiledCut (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) : NativeCutProof ctx.target :=
  (original ctx head).underSubstitution ctx.target ctx.geometry.code

def pushedCut (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) : NativeCutProof ctx.target :=
  (original ctx head).structuralSpecialization ctx.target ctx.geometry.map

def wallReduct (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) : NativeCutProof ctx.target :=
  let cut := routeCode ctx (guards index) full
  let frame := resultFrame ctx (guards index) full head.ambient.expected.type
  pack (.convert (.pull (.pull head.ambient.expected.form (endpointSite ctx.old true)) ctx.geometry.map)
    frame.identityIso (.substitute rfl cut (head.boundary.walls index).term.read.allowCuts))

theorem compiledCut_reads (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
    (compiledCut ctx head).inferredMember = (wallReduct ctx head index full).inferredMember := by
  unfold compiledCut original
  rw [underSubstitution_inferred_exact, NativeCutProof.ofReading_inferred_exact, CutBoundary.KanPremises.result_reading]
  exact congrArg (fun value => InferredMember.mk _ value
    (.pull (.pull head.ambient.expected.form (endpointSite ctx.old true)) ctx.geometry.map))
      (upperWall_exact ctx head index full).symm

theorem pushedCut_reads (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
    (pushedCut ctx head).inferredMember = (wallReduct ctx head index full).inferredMember := by
  have same : (pushedCut ctx head).inferredMember = (compiledCut ctx head).inferredMember := by
    rw [pushedCut, compiledCut, NativeCutProof.structuralSpecialization_inferred, underSubstitution_inferred_exact]
    rfl
  exact same.trans (compiledCut_reads ctx head index full)

def writtenCut (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount) (guards : Fin width → Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) :
    Written ctx.target ctx.targetDecls .synth :=
  .cut (goal := .synth) ctx (.raw (.compose family cap guards walls))

theorem compiles (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    NativeTerms.compile host recognizer (writtenCut ctx family cap guards walls) = some (compiledCut ctx head) := by
  have originalReads := (run_iff host recognizer (.compose family cap guards walls) .synth head.reading).mpr head.accepts
  simp only [writtenCut, NativeTerms.compile, originalReads, NativeTerms.termReading,
    Option.bind_some, Option.map_some, compiledCut, original]

private theorem wallReduct_decreases (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
    sizeOf (wallReduct ctx head index full).proof.tree < sizeOf (compiledCut ctx head).proof.tree := by
  change sizeOf (head.boundary.walls index).term.read.allowCuts.tree <
    sizeOf (NativeJudgement.RuleTree.node .kan
      (head.boundary.lower.term.read.allowCuts.tree ::
        List.ofFn (fun i => (head.boundary.walls i).term.read.allowCuts.tree)))
  have listed : (head.boundary.walls index).term.read.allowCuts.tree ∈
      List.ofFn (fun i => (head.boundary.walls i).term.read.allowCuts.tree) :=
    List.mem_ofFn.mpr ⟨index, rfl⟩
  have smaller := List.sizeOf_lt_of_mem listed
  have bound (cap : NativeJudgement.RuleTree) (walls : List NativeJudgement.RuleTree) :
      sizeOf walls ≤ sizeOf (NativeJudgement.RuleTree.node .kan (cap :: walls)) := by
    simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec]
    omega
  exact Nat.lt_of_lt_of_le smaller (bound _ _)

/-- The new root contracts a full generated row at either side of the
administrative native specialization. No old full guard is required. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {target : Telescope c n} →
    NativeCutProof target → NativeCutProof target → Prop
  | compiled (ctx : SubstitutionContext) {host : Host} {recognizer : Recognizer} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
      Root (compiledCut ctx head) (wallReduct ctx head index full)
  | pushed (ctx : SubstitutionContext) {host : Host} {recognizer : Recognizer} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
      (index : Fin width) (full : FullWall (movedGuard ctx (guards index))) :
      Root (pushedCut ctx head) (wallReduct ctx head index full)

theorem Root.reads {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | compiled ctx head index full => exact compiledCut_reads ctx head index full
  | pushed ctx head index full => exact pushedCut_reads ctx head index full

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count target left right rule
  change Root left right at rule
  cases rule with
  | compiled ctx head index full => exact wallReduct_decreases ctx head index full
  | pushed ctx head index full =>
    rw [pushedCut, NativeCutProof.structuralSpecialization_tree]
    exact wallReduct_decreases ctx head index full

theorem Root.replays {c : Presheaf.{0}} {n : Nat} {target : Telescope c n} {first next : NativeCutProof target}
    (move : Root first next) : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

private def fullAt (guards : Fin width → Dimension ctx.source.dimensionCount)
    (basis : GuardBasis ctx.target) (i : Fin width) : Option {index : Fin width // FullWall (movedGuard ctx (guards index))} :=
  let test := basis.quotient ((guards i).subst ctx.written.dimension)
  if full : test.test = true then some ⟨i, test.test_exact.mp full⟩ else none

inductive Decision (guards : Fin width → Dimension ctx.source.dimensionCount) where
  | full (index : Fin width) (witness : FullWall (movedGuard ctx (guards index)))
  | none (exhausted : ∀ i, ¬ FullWall (movedGuard ctx (guards i)))

/-- Decide the actual transformed guard table in its written order.
Failure concerns this table alone and does not rule out unrelated
native computations. -/
def decide (guards : Fin width → Dimension ctx.source.dimensionCount) (basis : GuardBasis ctx.target) :
    Decision ctx guards :=
  match selected : (List.finRange width).findSome? (fullAt ctx guards basis) with
  | some found => .full found.val found.property
  | none => .none fun index full => by
    have denied := (List.findSome?_eq_none_iff.mp selected) index (List.mem_finRange index)
    unfold fullAt at denied
    rw [dite_eq_left (((basis.quotient ((guards index).subst ctx.written.dimension)).test_exact).mpr full)] at denied
    contradiction

structure Packet (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount) (guards : Fin width → Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) where
  checked : KanHead host recognizer ctx.sourceDecls family cap guards walls
  decision : Decision ctx guards

noncomputable def check (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1))
    (cap : Source .synth ctx.n ctx.source.dimensionCount) (guards : Fin width → Dimension ctx.source.dimensionCount)
    (walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)) (basis : GuardBasis ctx.target) :
    Option (Packet host recognizer ctx family cap guards walls) :=
  (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map fun checked =>
    ⟨checked, decide ctx guards basis⟩

theorem check_complete (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : GuardBasis ctx.target) :
    check host recognizer ctx family cap guards walls basis = some ⟨head, decide ctx guards basis⟩ := by
  simp only [check, KanHead.check_complete head, Option.map_some]

def Packet.reduct (packet : Packet host recognizer ctx family cap guards walls) :
    Option {next // Root (compiledCut ctx packet.checked) next} :=
  match packet.decision with
  | .full index full => some ⟨_, .compiled ctx packet.checked index full⟩
  | .none _ => none

def Packet.pushedReduct (packet : Packet host recognizer ctx family cap guards walls) :
    Option {next // Root (pushedCut ctx packet.checked) next} :=
  match packet.decision with
  | .full index full => some ⟨_, .pushed ctx packet.checked index full⟩
  | .none _ => none

theorem Packet.compiles (packet : Packet host recognizer ctx family cap guards walls) :
    NativeTerms.compile host recognizer (writtenCut ctx family cap guards walls) = some (compiledCut ctx packet.checked) :=
  MixedKanFull.compiles ctx packet.checked

theorem Packet.reaches_pushed (packet : Packet host recognizer ctx family cap guards walls) :
    SimpleFunctions.ReductionPath NativeCutProof.Step (compiledCut ctx packet.checked) (pushedCut ctx packet.checked) :=
  (original ctx packet.checked).structuralSpecialization_reaches ctx.target ctx.geometry.code

theorem Packet.reduct_iff (packet : Packet host recognizer ctx family cap guards walls) :
    (packet.reduct ctx).isSome = true ↔ ∃ index, FullWall (movedGuard ctx (guards index)) := by
  unfold Packet.reduct
  split
  · rename_i index full recognized
    exact ⟨fun _ => ⟨index, full⟩, fun _ => rfl⟩
  · rename_i absent recognized
    exact ⟨fun impossible => by contradiction, fun ⟨index, full⟩ => (absent index full).elim⟩

namespace NewlyFullExample

private abbrev terminal := PresheafNat.terminal
private def target : Telescope terminal 0 := .empty terminal

def upperCut : SubstitutionContext :=
  SubstitutionContext.singleDimension (VariableDeclarations.default target) .top

def variableGuard : Dimension upperCut.source.dimensionCount :=
  .literal ⟨0, Nat.zero_lt_succ 0⟩ true

/-- The original positive coordinate has a counterexample at the
lower endpoint of the very coordinate that the written cut closes. -/
theorem not_full_before : ¬ FullWall (WrittenFace.ofScoped upperCut.source variableGuard) := by
  intro full
  let lower : upperCut.old.At 0 := ((), intervalEndpoint false)
  have active := full lower
  rw [WrittenFace.interpret_scoped] at active
  change (NeutralSpines.DimensionCode.ofExpression (variableGuard.subst (upperCut.source.dimensionSub lower))).val.erase.holds [] = true at active
  have inactive : ¬ (NeutralSpines.DimensionCode.ofExpression
      (variableGuard.subst (upperCut.source.dimensionSub lower))).val.erase.holds [] = true := by decide +kernel
  exact inactive active

private def basis : GuardBasis upperCut.target := .finite FiniteGenerators.terminal

theorem full_after : FullWall (movedGuard upperCut variableGuard) :=
  ((basis.quotient (variableGuard.subst upperCut.written.dimension)).test_exact).mp rfl

def selectsUpper : Bool :=
  match decide upperCut (fun _ : Fin 1 => variableGuard) basis with
  | .full _ _ => true
  | .none _ => false

theorem selected : selectsUpper = true := rfl

end NewlyFullExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.MixedKanFull
