import CubicalNativeCutJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (liftDimension)
open DependentPaths

variable {old new : Presheaf.{0}} {scope : Telescope new count} {change : Map new old}

def atLine {lineContext : Presheaf.{0}} {family : Small lineContext}
    {first next : PathLine new family.family.projection} (same : first = next)
    {member : Section (first.fibrant family.kan)} (proof : NativeJudgement false scope member) :
    NativeJudgement false scope
      (same ▸ member : Section (next.fibrant family.kan)) := by
  subst next
  exact proof

private theorem atLine_tree {lineContext : Presheaf.{0}} {family : Small lineContext}
    {first next : PathLine new family.family.projection} (same : first = next)
    {member : Section (first.fibrant family.kan)} (proof : NativeJudgement false scope member) :
    (atLine same proof).tree = proof.tree := by
  subst next
  rfl

private theorem localize_recovers {original : Small old} {localType : Small new}
    (comparison : Comparison localType original change) (member : Section original) :
    CutFreeJudgement.localize comparison member = Section.recover comparison (member.along change) := by
  have same := Section.recover_unique comparison (member.along change)
    (CutFreeJudgement.localize comparison member) (CutFreeJudgement.localize_compares comparison member)
  generalize CutFreeJudgement.localize comparison member = left at *
  generalize Section.recover comparison (member.along change) = right at *
  cases left
  cases right
  cases same
  rfl

def recoverPremise {original : Small old} {localType : Small new}
    (comparison : Comparison localType original change) (member : Section original)
    (form : Derivation new localType) (proof : NativeJudgement false scope (member.pull change)) :
    NativeJudgement false scope (Section.recover comparison (member.along change)) :=
  (localize_recovers comparison member) ▸ localizeProof comparison member form proof

/-- Under a cut, retain the inferred Path introduction on the
reindexed bound body. Its computed endpoints determine the new head. -/
def pullPath {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    (nextScope : Telescope new count) (change : Map new old)
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    NativeJudgement false nextScope ((abstract oldBody).pull change) :=
  let localBody := oldBody.pull (liftDimension change)
  let ambientMap := Comparison.canonical ambient (liftDimension change)
  let bodyAgrees : Section.Compares ambientMap oldBody localBody := Section.recover_compares ambientMap oldBody
  let compareLine := abstraction_line_matches change ambientMap oldBody localBody bodyAgrees
  let rebuilt : NativeJudgement false nextScope
      (abstractAfterSubstitution change ambientMap oldBody localBody bodyAgrees) :=
    atLine compareLine (.path body)
  finish (pathComparison (abstractionShape change oldBody) ambientMap)
    (formPath form (computedEndpoints oldBody)) rebuilt
    (substitute_abstraction change ambientMap oldBody localBody bodyAgrees)

theorem pullPath_formation {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    (nextScope : Telescope new count) (change : Map new old)
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    (pullPath form nextScope change body).formation = .pull (formPath form (computedEndpoints oldBody)) change := by
  simp only [pullPath, finish, cast_formation, formation]

theorem pullPath_tree {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    (nextScope : Telescope new count) (change : Map new old)
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    (pullPath form nextScope change body).tree = .node .path [body.tree] := by
  simp only [pullPath, finish, cast_tree, tree]
  erw [atLine_tree]
  rfl

/-- Rebuild each declared endpoint at its own indexed fibre. The
old endpoint equations imply the new equations for the moved body. -/
def pullPathAt {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    {ends : Endpoints ambient} (fit : BoundaryMatches oldBody ends)
    (nextScope : Telescope new count) (change : Map new old)
    (endpoints : ∀ side, NativeJudgement false nextScope ((ends side).pull change))
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    NativeJudgement false nextScope ((abstractAt oldBody ends fit).pull change) :=
  let localBody := oldBody.pull (liftDimension change)
  let ambientMap := Comparison.canonical ambient (liftDimension change)
  let bodyAgrees : Section.Compares ambientMap oldBody localBody := Section.recover_compares ambientMap oldBody
  let localEnds := fun side => recoverPremise (endpointComparison change ambientMap side) (ends side)
    (.pull (.pull form (liftDimension change)) (endpointSite new side)) (endpoints side)
  let fitHere := boundary_substitute change ambientMap oldBody localBody bodyAgrees ends fit
  let compareLine := abstractAt_line_matches change ambientMap oldBody localBody bodyAgrees ends fit
  let rebuilt : NativeJudgement false nextScope
      (abstractAtAfterSubstitution change ambientMap oldBody localBody bodyAgrees ends fit) :=
    atLine compareLine (.pathAt localEnds body fitHere)
  finish (pathComparison (abstractionShapeAt change ends) ambientMap)
    (formPath form ends) rebuilt (substitute_abstractAt change ambientMap oldBody localBody bodyAgrees ends fit)

theorem pullPathAt_formation {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    {ends : Endpoints ambient} (fit : BoundaryMatches oldBody ends)
    (nextScope : Telescope new count) (change : Map new old)
    (endpoints : ∀ side, NativeJudgement false nextScope ((ends side).pull change))
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    (pullPathAt form fit nextScope change endpoints body).formation = .pull (formPath form ends) change := by
  simp only [pullPathAt, finish, cast_formation, formation]

theorem pullPathAt_tree {ambient : Ambient old} (form : Derivation _ ambient) {oldBody : Section ambient}
    {ends : Endpoints ambient} (fit : BoundaryMatches oldBody ends)
    (nextScope : Telescope new count) (change : Map new old)
    (endpoints : ∀ side, NativeJudgement false nextScope ((ends side).pull change))
    (body : NativeJudgement false (.dimension nextScope) (oldBody.pull (liftDimension change))) :
    (pullPathAt form fit nextScope change endpoints body).tree =
      .node .pathAt [(endpoints false).tree, (endpoints true).tree, body.tree] := by
  simp only [pullPathAt, finish, cast_tree, tree]
  erw [atLine_tree]
  simp only [tree, recoverPremise, localizeProof]

/-- Reindex path elimination at the actual substituted position
map. Its target is the dependent family at that position. -/
def pullPathApply {lineContext : Presheaf.{0}} {family : Small lineContext} (form : Derivation lineContext family)
    (data : PathLine old family.family.projection) (position : Map old Interval)
    {oldPath : Section (data.fibrant family.kan)}
    (nextScope : Telescope new count) (change : Map new old)
    (path : NativeJudgement false nextScope (oldPath.pull change)) :
    NativeJudgement false nextScope ((applyHead data oldPath position).pull change) :=
  let ambientMap := Comparison.canonical family (Map.identityMap lineContext)
  let shape := Comparison.pathShape data change
  let comparePath := pathComparison shape ambientMap
  let newData := shape.path ambientMap.map ambientMap.lift
  let pathHere := localizeProof comparePath oldPath (.path (.pull form (Map.identityMap lineContext)) newData) path
  let compareResult := selectedComparison shape ambientMap position
  finish compareResult (.pull form (evaluationSite data position))
    (.pathApply (.pull form (Map.identityMap lineContext)) newData pathHere (change.thenMap position))
    (substitute_application shape ambientMap oldPath _ (CutFreeJudgement.localize_compares comparePath oldPath) position)

theorem pullPathApply_formation {lineContext : Presheaf.{0}} {family : Small lineContext} (form : Derivation lineContext family)
    (data : PathLine old family.family.projection) (position : Map old Interval)
    {oldPath : Section (data.fibrant family.kan)} (nextScope : Telescope new count) (change : Map new old)
    (path : NativeJudgement false nextScope (oldPath.pull change)) :
    (pullPathApply form data position nextScope change path).formation =
      .pull (.pull form (evaluationSite data position)) change := by
  simp only [pullPathApply, finish, cast_formation, formation]

theorem pullPathApply_tree {lineContext : Presheaf.{0}} {family : Small lineContext} (form : Derivation lineContext family)
    (data : PathLine old family.family.projection) (position : Map old Interval)
    {oldPath : Section (data.fibrant family.kan)} (nextScope : Telescope new count) (change : Map new old)
    (path : NativeJudgement false nextScope (oldPath.pull change)) :
    (pullPathApply form data position nextScope change path).tree = .node .pathApply [path.tree] := by
  simp only [pullPathApply, finish, cast_tree, tree, localizeProof]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
