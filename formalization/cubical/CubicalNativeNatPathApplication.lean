import CubicalNativeNeutralNatSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped.NaturalPathApplication

open BoundSides (Dimension)
open DependentPaths (Endpoints pathType formPath line applyHead evaluationSite siteMap scopedPosition)
open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

abbrev ambient (c : Presheaf.{0}) : Small (intervalProduct c) := natural (intervalProduct c)

abbrev pathScope (scope : Telescope c n) (ends : Endpoints (ambient c)) := scope.term (pathType ends)

abbrev pathForm (ends : Endpoints (ambient c)) := formPath (naturalForm (intervalProduct c)) ends

abbrev pathDecls (decls : VariableDeclarations scope) (ends : Endpoints (ambient c)) :=
  decls.termExtension (pathForm ends)

abbrev Position (scope : Telescope c n) (ends : Endpoints (ambient c)) := Dimension (pathScope scope ends).dimensionCount

def written (decls : VariableDeclarations scope) (ends : Endpoints (ambient c)) (position : Position scope ends) :
    CutSource (pathScope scope ends) (pathDecls decls ends) :=
  .pathApply (.variable 0) position

private abbrev drop (ends : Endpoints (ambient c)) : Map (pathType ends).family.total c :=
  (Map.identityMap (pathType ends).family.total).thenMap (pathType ends).family.projection

private abbrev rebuilt (c : Presheaf.{0}) :=
  (naturalForm (intervalProduct c)).rebuild (Map.identityMap (intervalProduct c))

private abbrev localLine (ends : Endpoints (ambient c)) :=
  (Comparison.pathShape (line ends) (drop ends)).path (rebuilt c).comparison.map (rebuilt c).comparison.lift

private abbrev variableRead (decls : VariableDeclarations scope) (ends : Endpoints (ambient c)) :
    SurfaceReading (pathScope scope ends) :=
  (pathDecls decls ends).readVariable 0

private abbrev probe (scope : Telescope c n) (ends : Endpoints (ambient c)) (position : Position scope ends) :=
  (WrittenPosition.ofScoped (pathScope scope ends) position).interpret

private def selected (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (position : Position scope ends) : SurfaceReading (pathScope scope ends) :=
  let probe := WrittenPosition.ofScoped (pathScope scope ends) position
  .ofDecorated (.pathApply (rebuilt c).tree (localLine ends) (variableRead decls ends).expose.term probe probe.interpret rfl)

private def origin (decls : VariableDeclarations scope) (ends : Endpoints (ambient c)) (position : Position scope ends) :
    NaturalOrigin (selected decls ends position).formation :=
  .pull (.atom ((Map.identityMap (intervalProduct c)).thenMap (terminalMap (intervalProduct c))))
    (evaluationSite (localLine ends) (probe scope ends position))

/-- The literal, unannotated CCHM application selects the actual
rebuilt Path head and the ambient Nat fibre at the written position. -/
def checked (host : Host) (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (position : Position scope ends) : CheckedNeutral host (pathDecls decls ends) :=
  ⟨written decls ends position, .pathApply position (.variable 0), selected decls ends position,
    .pathApply (.variable (pathDecls decls ends) 0) rfl, origin decls ends position⟩

theorem accepted (host : Host) (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (position : Position scope ends) :
    eliminate host (written decls ends position) = some (checked host decls ends position).reading :=
  (checked host decls ends position).reads

private theorem variable_rebuilt (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (point : (pathType ends).family.total.At d) :
    ((rebuilt c).comparison.path (line ends) (drop ends)).map.value.apply
      ((variableRead decls ends).expose.member.member.apply point) = point := by
  let old := variableRead decls ends
  let type := pathType ends
  let project := (type.family.reindexFamilyMap type.family.projection).value
  let rebuild := (rebuilt c).comparison.path (line ends) (drop ends)
  let toOld := Comparison.factor type.family.projection (Map.identityMap type.family.total) rebuild
  let value := old.expose.member.member.apply point
  have comparison : project.apply (toOld.map.value.apply value) = rebuild.map.value.apply value :=
    (type.family.reindexLift type.family.projection).lift_value _ _ (rebuild.map.over value)
  have recover : toOld.map.value.apply value = old.member.member.apply point := by
    change toOld.map.value.apply (old.expose.member.member.apply point) = _
    rw [old.expose_member]
    exact Section.recover_value toOld (old.member.along (Map.identityMap _)) point
  have lookup : project.apply (old.member.member.apply point) = point := by
    change project.apply (((pathDecls decls ends).readVariable 0).member.member.apply point) = point
    rw [(pathDecls decls ends).readVariable_member]
    rfl
  exact comparison.symm.trans ((congrArg project.apply recover).trans lookup)

private theorem original_evaluation (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (point : (pathType ends).family.total.At d) (position : DependentPaths.Interval.At d) :
    (rebuilt c).comparison.map.value.apply
      (DependentPaths.evaluate (data := localLine ends) ((variableRead decls ends).expose.member.member.apply point).2 position) =
      DependentPaths.evaluate (data := line ends) point.2 position := by
  induction position using Quot.ind with
  | mk written =>
    exact ((rebuilt c).comparison.path_evaluate (line ends) (drop ends)
      ((variableRead decls ends).expose.member.member.apply point) (written 0)).symm.trans
        (congrArg (fun value : (pathType ends).family.total.At d => value.2.evaluate (written 0))
          (variable_rebuilt decls ends point))

/-- The number read after native Path head exposure is the evaluation
of the actual original variable at the actual signed position. -/
theorem number (host : Host) (decls : VariableDeclarations scope) (ends : Endpoints (ambient c))
    (position : Position scope ends) (point : (pathType ends).family.total.At d) :
    ((checked host decls ends position).slots 0).number point =
      (DependentPaths.evaluate (data := line ends) point.2
        ((scopedPosition (pathScope scope ends) position).apply point)).2 := by
  let input := selected decls ends position
  let actual := origin decls ends position
  let type := (rebuilt c).value
  let coordinate := probe scope ends position
  let get := evaluationSite (localLine ends) coordinate
  let parameter := (Map.identityMap (intervalProduct c)).thenMap (terminalMap (intervalProduct c))
  let atom := NaturalOrigin.atom parameter
  let value := input.member.member.apply point
  have projects : (actual.project.map.value.apply value).2 =
      ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply
        ((type.family.reindexFamilyMap get).value.apply value)).2 :=
    congrArg (fun (map : Map (type.reindex get).family.total PresheafNat.fibrantNat.family.total) =>
      (map.apply value).2) ((NaturalOrigin.project_pull atom get).trans
        (congrArg (fun next => (type.family.reindexFamilyMap get).value.thenMap next)
          (NaturalOrigin.project_atom parameter)))
  let evaluated := DependentPaths.evaluate (data := localLine ends)
    ((variableRead decls ends).expose.member.member.apply point).2 (coordinate.apply point)
  have recovered : (type.family.reindexFamilyMap get).value.apply value = evaluated :=
    DependentPaths.applyHead_value (localLine ends) (variableRead decls ends).expose.member coordinate point
  have toAmbient : (PresheafNat.fibrantNat.family.reindexFamilyMap (terminalMap (intervalProduct c))).value.apply
      ((rebuilt c).comparison.map.value.apply evaluated) =
        (PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply evaluated :=
    (PresheafNat.fibrantNat.family.reindexLift (terminalMap (intervalProduct c))).lift_value _ _
      ((Comparison.canonical PresheafNat.fibrantNat parameter).map.over evaluated)
  have readable := congrArg (fun (point : (ambient c).family.total.At d) => (point.2 : Nat))
    (original_evaluation decls ends point (coordinate.apply point))
  have signed : coordinate.apply point = (scopedPosition (pathScope scope ends) position).apply point :=
    congrArg (fun (map : Map (pathType ends).family.total DependentPaths.Interval) => map.apply point)
      (WrittenPosition.interpret_scoped (pathScope scope ends) position)
  have readsPosition :=
    congrArg (fun interval => (DependentPaths.evaluate (data := line ends) point.2 interval).2) signed
  exact (asRead_number input actual point).trans (projects.trans
    ((congrArg (fun item => ((PresheafNat.fibrantNat.family.reindexFamilyMap parameter).value.apply item).2)
      recovered).trans ((congrArg (fun (item : PresheafNat.fibrantNat.family.total.At d) =>
        (item.2 : Nat)) toAmbient).symm.trans (readable.trans readsPosition))))

def bodyReduct {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (change : Map new (intervalProduct c))
    {body : Section (ambient c)} (bodyProof : NativeJudgement true scope.dimension body) : Read target :=
  let iso := (NaturalOrigin.canonicalPull change).project.iso
  ⟨DependentPiSigma.convert iso (body.pull change),
    .convert (naturalForm new) iso (.substitute rfl (MixedSubstitution.Code.factor scope.dimension change) bodyProof)⟩

private theorem bodyReduct_number {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    (change : Map new (intervalProduct c)) {body : Section (ambient c)}
    (bodyProof : NativeJudgement true scope.dimension body) (site : new.At d) :
    (bodyReduct target change bodyProof).number site = (body.member.apply (change.apply site)).2 :=
  NaturalOrigin.canonicalPull_forward_number change ((body.pull change).member.apply site)

def cutRead {new : Presheaf.{0}} {k : Nat} (decls : VariableDeclarations scope) (target : Telescope new k)
    (ends : Endpoints (ambient c)) (position : Position scope ends) (change : Map new (pathType ends).family.total) :
    Read target :=
  let read := selected decls ends position
  asRead (read.pull target change) (pullOrigin read (origin decls ends position) target change)

def pathSubstitution {new : Presheaf.{0}} (base : Map new c)
    {body : Section (ambient c)} (ends : Endpoints (ambient c))
    (fits : DependentPaths.BoundaryMatches body ends) : Map new (pathType ends).family.total :=
  base.thenMap (DependentPaths.abstractAt body ends fits).member

def bodySite {new : Presheaf.{0}} (base : Map new c)
    {body : Section (ambient c)} (ends : Endpoints (ambient c))
    (fits : DependentPaths.BoundaryMatches body ends) (position : Position scope ends) :
    Map new (intervalProduct c) :=
  MixedSubstitution.pairDimension base
    ((pathSubstitution base ends fits).thenMap (scopedPosition (pathScope scope ends) position))

/-- Substitution into the original unannotated CCHM Path application
uses the actual term/dimension map. Its complete inferred Nat member
agrees with an independent native cut into the original abstraction body. -/
theorem abstract_cut_exact (host : Host) (decls : VariableDeclarations scope) {new : Presheaf.{0}} {k : Nat}
    (target : Telescope new k) (base : Map new c) {body : Section (ambient c)}
    (bodyProof : NativeJudgement true scope.dimension body) (ends : Endpoints (ambient c))
    (fits : DependentPaths.BoundaryMatches body ends) (position : Position scope ends) :
    (cutRead decls target ends position (pathSubstitution base ends fits)).canonicalProof.inferredMember =
      (bodyReduct target (bodySite (scope := scope) base ends fits position) bodyProof).canonicalProof.inferredMember := by
  let change := pathSubstitution base ends fits
  let cut := MixedSubstitution.Code.factor (pathScope scope ends) change
  let input := selected decls ends position
  let inputOrigin := origin decls ends position
  let readArgument := scopedPosition (pathScope scope ends) position
  refine (asRead_pull_exact input inputOrigin target cut).trans ?_
  apply Read.same_observation
  intro d site
  have evaluates := congrArg (fun (item : (ambient c).family.total.At d) => (item.2 : Nat))
    (DependentPaths.evaluate_abstractAt_beta body ends fits (base.apply site) (readArgument.apply (change.apply site)))
  exact (Read.pull_number target cut (asRead input inputOrigin) site).trans
    ((number host decls ends position (change.apply site)).trans
      (evaluates.trans (bodyReduct_number target (bodySite (scope := scope) base ends fits position) bodyProof site).symm))

/-- An actual native Path introduction at declared endpoints, available
for use as the term field of a substitution. -/
def abstractionProof {body : Section (ambient c)} (bodyProof : NativeJudgement true scope.dimension body)
    (ends : Endpoints (ambient c)) (endProof : ∀ side, NativeJudgement true scope (ends side))
    (fits : DependentPaths.BoundaryMatches body ends) :
    NativeJudgement true scope (DependentPaths.abstractAt body ends fits) :=
  .pathAt endProof bodyProof fits

def abstractionContext (decls : VariableDeclarations scope) (bodyWord : LexicalTerm n scope.dimensionCount.succ)
    {body : Section (ambient c)} (ends : Endpoints (ambient c)) (fits : DependentPaths.BoundaryMatches body ends) :
    SubstitutionContext :=
  SubstitutionContext.singleTerm decls (pathForm ends) (.pathAbstract bodyWord) (DependentPaths.abstractAt body ends fits)

def mixedContext (decls : VariableDeclarations scope) (bodyWord : LexicalTerm n scope.dimensionCount.succ)
    {body : Section (ambient c)} (ends : Endpoints (ambient c)) (fits : DependentPaths.BoundaryMatches body ends)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target written) : SubstitutionContext :=
  (abstractionContext decls bodyWord ends fits).thenDo target targetDecls geometry

/-- The written mixed substitution sends the signed argument to the
same position as the whole geometric map. Both orders retain the
actual lexical application read and the same inferred Nat judgment. -/
theorem written_mixed_cut (host : Host) (decls : VariableDeclarations scope)
    (bodyWord : LexicalTerm n scope.dimensionCount.succ) {body : Section (ambient c)}
    (bodyProof : NativeJudgement true scope.dimension body) (ends : Endpoints (ambient c))
    (fits : DependentPaths.BoundaryMatches body ends) (position : Position scope ends)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {substitution : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target substitution) :
    let ctx := mixedContext decls bodyWord ends fits target targetDecls geometry
    eliminate host (.cut ctx (written decls ends position)) =
      some ((checked host decls ends position).reading.pull target ctx.geometry.map) ∧
    (cutRead decls target ends position ctx.geometry.map).canonicalProof.inferredMember =
      (bodyReduct target (MixedSubstitution.pairDimension geometry.map
        (scopedPosition target (position.subst ctx.written.dimension))) bodyProof).canonicalProof.inferredMember := by
  intro ctx
  refine ⟨(checked host decls ends position).cut_reads (ctx := ctx), ?_⟩
  have positionExact := ctx.geometry.position position
  have bodySiteExact : bodySite (scope := scope) geometry.map ends fits position =
      MixedSubstitution.pairDimension geometry.map (scopedPosition target (position.subst ctx.written.dimension)) :=
    congrArg (MixedSubstitution.pairDimension geometry.map) positionExact
  rw [← bodySiteExact]
  exact abstract_cut_exact host decls target geometry.map bodyProof ends fits position

/-- Check the written substitution operand with the original lexical
Path introduction rule, at its canonical declared Nat Path head. -/
theorem check_abstraction_word (host : Host) (decls : VariableDeclarations scope)
    (bodyWord : LexicalTerm n scope.dimensionCount.succ)
    {body : SurfaceAt scope.dimension (naturalForm (intervalProduct c))}
    (bodyAt : Lexical.Checks host.lexical scope.dimension decls.dimensionExtension bodyWord
      ⟨⟨_, naturalForm (intervalProduct c)⟩, none⟩ body)
    (ends : Endpoints (ambient c)) (fits : DependentPaths.BoundaryMatches body.member ends)
    {test : DependentPaths.BoundaryCheck (ambient c)}
    (available : host.lexical.pathBoundary (ambient c) = some test) :
    Lexical.Checks host.lexical scope decls (.pathAbstract bodyWord)
      ⟨⟨_, pathForm ends⟩, some (.formed (naturalForm (intervalProduct c)) ends)⟩
      (ExpectedType.introducePath (naturalForm (intervalProduct c)) ends body fits) :=
  Lexical.Checks.pathAbstract
    (goal := ⟨⟨_, pathForm ends⟩, some (.formed (naturalForm (intervalProduct c)) ends)⟩)
    (site := .direct) rfl bodyAt available fits

/-- Check the lexical path abstraction itself, use that very body and
member for the mixed cut, and read back the original application and
its independently cut Nat reduct. -/
theorem checked_written_mixed_cut (host : Host) (decls : VariableDeclarations scope)
    (bodyWord : LexicalTerm n scope.dimensionCount.succ)
    {body : SurfaceAt scope.dimension (naturalForm (intervalProduct c))}
    (bodyAt : Lexical.Checks host.lexical scope.dimension decls.dimensionExtension bodyWord
      ⟨⟨_, naturalForm (intervalProduct c)⟩, none⟩ body)
    (ends : Endpoints (ambient c)) (fits : DependentPaths.BoundaryMatches body.member ends)
    {test : DependentPaths.BoundaryCheck (ambient c)}
    (available : host.lexical.pathBoundary (ambient c) = some test) (position : Position scope ends)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {substitution : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target substitution) :
    let ctx := mixedContext decls bodyWord ends fits target targetDecls geometry
    Lexical.Checks host.lexical scope decls (.pathAbstract bodyWord)
      ⟨⟨_, pathForm ends⟩, some (.formed (naturalForm (intervalProduct c)) ends)⟩
      (ExpectedType.introducePath (naturalForm (intervalProduct c)) ends body fits) ∧
    eliminate host (.cut ctx (written decls ends position)) =
      some ((checked host decls ends position).reading.pull target ctx.geometry.map) ∧
    (cutRead decls target ends position ctx.geometry.map).canonicalProof.inferredMember =
      (bodyReduct target (MixedSubstitution.pairDimension geometry.map
        (scopedPosition target (position.subst ctx.written.dimension))) body.term.read.allowCuts).canonicalProof.inferredMember :=
  ⟨check_abstraction_word host decls bodyWord bodyAt ends fits available,
    written_mixed_cut host decls bodyWord body.term.read.allowCuts ends fits position target targetDecls geometry⟩

def weakenedBody (member : Read scope) : Read scope.dimension :=
  member.pull scope.dimension (MixedSubstitution.Code.factor scope (forgetDimension c))

abbrev computedEnds (member : Read scope) :=
  DependentPaths.computedEndpoints (weakenedBody member).value

def weakenedSubstitution {new : Presheaf.{0}} (base : Map new c) (member : Read scope) :
    Map new (pathType (computedEnds member)).family.total :=
  pathSubstitution base (body := (weakenedBody member).value) (computedEnds member) (fun _ => rfl)

/-- Substitution by the abstraction of a weakened checked numeral or
open Nat operand works at every signed position and after arbitrary
mixed movement of the remaining telescope. -/
theorem weakened_cut_exact (host : Host) (decls : VariableDeclarations scope) (member : Read scope)
    (position : Position scope (computedEnds member))
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {base : Map new c}
    (cut : MixedSubstitution.Code new scope base) :
    (cutRead decls target (computedEnds member) position
      (weakenedSubstitution base member)).canonicalProof.inferredMember =
      (member.pull target cut).canonicalProof.inferredMember := by
  let body := weakenedBody member
  let fits : DependentPaths.BoundaryMatches body.value (computedEnds member) := fun _ => rfl
  let change := bodySite (scope := scope) base (computedEnds member) fits position
  refine (abstract_cut_exact host decls target base body.proof (computedEnds member) fits position).trans ?_
  apply Read.same_observation
  intro d site
  exact (bodyReduct_number target change body.proof site).trans
    ((Read.pull_number scope.dimension (MixedSubstitution.Code.factor scope (forgetDimension c))
      member (change.apply site)).trans (Read.pull_number target cut member site).symm)

private theorem weakened_cut_identity (host : Host) (decls : VariableDeclarations scope) (member : Read scope)
    (position : Position scope (computedEnds member)) :
    (cutRead decls scope (computedEnds member) position
      (weakenedSubstitution (Map.identityMap c) member)).canonicalProof.inferredMember =
      member.canonicalProof.inferredMember := by
  let cut := MixedSubstitution.Code.factor scope (Map.identityMap c)
  exact (weakened_cut_exact host decls member position scope cut).trans
    (Read.same_observation fun site => Read.pull_number scope cut member site)

theorem cut_zero_beta {motive : Small (natural c).family.total} {form : Derivation _ motive} {methods : Methods motive}
    (branches : Branches host decls form methods) (position : Position scope (computedEnds (Read.zero scope))) :
    let ends := computedEnds (Read.zero scope)
    (branches.apply (cutRead decls scope ends position
      (weakenedSubstitution (Map.identityMap c) (Read.zero scope)))).inferredMember =
      (zeroReduct form branches.zeroProof).inferredMember :=
  (branches.apply_congr_observation _ _ (weakened_cut_identity host decls (Read.zero scope) position)).trans
    (zeroBeta_exact form methods branches.zeroProof)

theorem cut_successor_beta {motive : Small (natural c).family.total} {form : Derivation _ motive}
    {methods : Methods motive} (branches : Branches host decls form methods) (predecessor : Read scope)
    (position : Position scope (computedEnds predecessor.successor)) :
    let ends := computedEnds predecessor.successor
    (branches.apply (cutRead decls scope ends position
      (weakenedSubstitution (Map.identityMap c) predecessor.successor))).inferredMember =
      (successorReduct form methods predecessor.value branches.stepProof).inferredMember :=
  (branches.apply_congr_observation _ _ (weakened_cut_identity host decls predecessor.successor position)).trans
    (successorBeta_exact form methods branches.stepProof)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped.NaturalPathApplication
