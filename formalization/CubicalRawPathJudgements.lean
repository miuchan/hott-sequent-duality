import CubicalDependentPiSigmaJudgements
import CubicalTelescopeDimensions

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPaths

open BoundSides (CubeSub Dimension)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPiSigma (Section)
open MixedSubstitution (TermField)

abbrev Interval := representable 1

def coordinate (written : Dimension d) : Interval.At d :=
  Quot.mk _ (fun _ : Fin 1 => written)

/-- A scoped De Morgan expression is evaluated in the actual dimension
coordinates of the mixed context. -/
def scopedPosition (scope : Telescope context count) (written : Dimension scope.dimensionCount) :
    Map context Interval where
  apply site := coordinate (written.subst (scope.dimensionSub site))
  natural site sub := by
    change coordinate ((written.subst (scope.dimensionSub site)).subst sub) =
      coordinate (written.subst (scope.dimensionSub (context.restrict site sub)))
    rw [written.subst_compose]
    exact Quot.sound ((scope.dimensionSub_natural site sub).before (fun _ : Fin 1 => written)).symm

def endpointPosition (context : Presheaf.{0}) (side : Bool) : Map context Interval where
  apply _ := intervalEndpoint side
  natural _ sub := by cases side <;> rfl

def siteMap (position : Map context Interval) : Map context (intervalProduct context) where
  apply site := (site, position.apply site)
  natural site sub := Prod.ext rfl (position.natural site sub)

abbrev endpointSite (context : Presheaf.{0}) (side : Bool) := siteMap (endpointPosition context side)

def genericSite (context : Presheaf.{0}) (site : context.At d) : (intervalProduct context).At (d+1) :=
  (context.restrict site CubeSub.weaken, coordinate (.literal 0 true))

theorem generic_restrict (context : Presheaf.{0}) (site : context.At d) (sub : CubeSub d e) :
    (intervalProduct context).restrict (genericSite context site) sub.lift =
      genericSite context (context.restrict site sub) :=
  Prod.ext (restrict_weaken_lift context site sub) rfl

theorem generic_specialize (context : Presheaf.{0}) (site : context.At d) (written : Dimension d) :
    (intervalProduct context).restrict (genericSite context site) (FibreAxes.specialize written) =
      (site, coordinate written) := by
  apply Prod.ext
  · change context.restrict (context.restrict site CubeSub.weaken) (FibreAxes.specialize written) = site
    rw [context.compose, FibreAxes.weaken_specialize, context.identity]
  · rfl

theorem generic_endpoint (context : Presheaf.{0}) (site : context.At d) (side : Bool) :
    (intervalProduct context).restrict (genericSite context site) (CubeSub.close side) =
      (endpointSite context side).apply site := by
  cases side
  · exact generic_specialize context site .bottom
  · exact generic_specialize context site .top

abbrev Ambient (context : Presheaf.{0}) := Small (intervalProduct context)

variable {context : Presheaf.{0}} {ambient : Ambient context}

/-- The formation boundary holds actual endpoint sections in the two
specified fibres of the ambient type. -/
abbrev Endpoints (ambient : Ambient context) :=
  (side : Bool) → Section (ambient.reindex (endpointSite context side))

def line (endpoints : Endpoints ambient) : PathLine context ambient.family.projection where
  line := genericSite context
  natural := generic_restrict context
  endpoint side := (endpoints side).member.thenMap
    (ambient.family.reindexFamilyMap (endpointSite context side)).value
  endpoint_at side parameter := by
    let projected := ambient.family.reindexFamilyMap (endpointSite context side)
    exact (projected.over ((endpoints side).member.apply parameter)).trans
      ((congrArg (endpointSite context side).apply ((endpoints side).indexed parameter)).trans
        (generic_endpoint context parameter side).symm)

abbrev pathType (endpoints : Endpoints ambient) : Small context :=
  (line endpoints).fibrant ambient.kan

def formPath (formation : Derivation (intervalProduct context) ambient)
    (endpoints : Endpoints ambient) : Derivation context (pathType endpoints) :=
  .path formation (line endpoints)

def computedEndpoints (body : Section ambient) : Endpoints ambient :=
  fun side => body.pull (endpointSite context side)

private theorem computedEndpoint_value (body : Section ambient) (side : Bool) (site : context.At d) :
    ((line (computedEndpoints body)).endpoint side).apply site =
      body.member.apply ((endpointSite context side).apply site) :=
  DependentPiSigma.Section.recover_value (Comparison.canonical ambient (endpointSite context side))
    (body.along (endpointSite context side)) site

/-- Compare the two endpoint restrictions with the declared endpoint
sections in their respective fibres of the ambient family. -/
def BoundaryMatches (body : Section ambient) (ends : Endpoints ambient) : Prop :=
  ∀ side, (computedEndpoints body side).member = (ends side).member

structure BoundaryCheck (ambient : Ambient context) where
  test : Section ambient → Endpoints ambient → Bool
  exact : ∀ body ends, test body ends = true ↔ BoundaryMatches body ends

/-- Abstract a section at two declared endpoints. The body is stored
at the generic point and carries the checked endpoint restrictions. -/
def abstractAt (body : Section ambient) (ends : Endpoints ambient)
    (fit : BoundaryMatches body ends) : Section (pathType ends) where
  member :=
    { apply := fun site => ⟨site, {
          value := body.member.apply (genericSite context site)
          atLine := body.indexed _
          endpoint := fun side =>
            (body.member.natural _ (CubeSub.close side)).trans
              ((congrArg body.member.apply (generic_endpoint context site side)).trans
                ((computedEndpoint_value body side site).symm.trans
                  (congrArg (fun member : Map context (ambient.reindex (endpointSite context side)).family.total =>
                    (ambient.family.reindexFamilyMap (endpointSite context side)).value.apply (member.apply site))
                    (fit side)))) }⟩
      natural := fun site sub => Sigma.ext rfl (PathLine.Member.heq_value rfl
        ((body.member.natural (genericSite context site) sub.lift).trans
          (congrArg body.member.apply (generic_restrict context site sub)))) }
  indexed _ := rfl

/-- Infer both endpoints from the body in the absence of a declared
boundary. -/
def abstract (body : Section ambient) : Section (pathType (computedEndpoints body)) :=
  abstractAt body (computedEndpoints body) (fun _ => rfl)

private theorem specialize_eq {first next : CubeSub 1 d} (same : CubeEquivalent first next) :
    CubeEquivalent (FibreAxes.specialize (first 0)) (FibreAxes.specialize (next 0)) := by
  intro name value
  refine Fin.cases ?_ (fun _ => rfl) name
  exact same 0 value

/-- Evaluate at an arbitrary actual interval element by quotient
elimination. This agrees with signed De Morgan application. -/
def evaluate {lineContext : Presheaf.{0}} {family : Small lineContext}
    {data : PathLine context family.family.projection} {site : context.At d}
    (path : data.Member site) (pos : Interval.At d) : family.family.total.At d :=
  Quot.lift (fun sub : CubeSub 1 d => path.evaluate (sub 0))
    (fun _ _ equal => family.family.total.congruent path.value (specialize_eq equal)) pos

theorem evaluate_natural {lineContext : Presheaf.{0}} {family : Small lineContext}
    {data : PathLine context family.family.projection} {site : context.At d}
    (path : data.Member site) (position : Interval.At d) (sub : CubeSub d e) :
    family.family.total.restrict (evaluate path position) sub =
      evaluate (path.restrict sub) (Interval.restrict position sub) := by
  induction position using Quot.ind with
  | mk written => exact path.evaluate_natural (written 0) sub

theorem evaluate_endpoint {lineContext : Presheaf.{0}} {family : Small lineContext}
    {data : PathLine context family.family.projection} {site : context.At d}
    (path : data.Member site) (side : Bool) :
    evaluate path (intervalEndpoint side) = (data.endpoint side).apply site :=
  path.evaluate_endpoint side

theorem evaluate_index {endpoints : Endpoints ambient} {site : context.At d}
    (path : (line endpoints).Member site) (position : Interval.At d) :
    ambient.family.projection.apply (evaluate path position) = (site, position) := by
  induction position using Quot.ind with
  | mk written =>
    exact (path.evaluate_at (written 0)).trans ((generic_specialize context site (written 0)).trans
      (congrArg (fun value => (site, value)) (Quot.sound fun i truth => by
        have only : i = 0 := Subsingleton.elim _ _
        subst i
        rfl)))

theorem evaluate_abstractAt_beta (body : Section ambient) (ends : Endpoints ambient)
    (fit : BoundaryMatches body ends) (site : context.At d) (position : Interval.At d) :
    evaluate ((abstractAt body ends fit).member.apply site).2 position = body.member.apply (site, position) := by
  induction position using Quot.ind with
  | mk written =>
    have exact : (site, coordinate (written 0)) = (site, Quot.mk CubeEquivalent written) := by
      apply congrArg (fun coordinate => (site, coordinate))
      exact Quot.sound fun i truth => by
        have only : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    exact (body.member.natural (genericSite context site) (FibreAxes.specialize (written 0))).trans
      (congrArg body.member.apply ((generic_specialize context site (written 0)).trans exact))

theorem evaluate_beta (body : Section ambient) (site : context.At d) (position : Interval.At d) :
    evaluate ((abstract body).member.apply site).2 position = body.member.apply (site, position) :=
  evaluate_abstractAt_beta body _ _ site position

private theorem evaluate_congr {lineContext : Presheaf.{0}} {family : Small lineContext}
    {data : PathLine context family.family.projection}
    {old next : context.At d} {first : data.Member old} {second : data.Member next}
    (same : first.value = second.value) (position : Interval.At d) :
    evaluate first position = evaluate second position := by
  induction position using Quot.ind with
  | mk written => exact congrArg (fun member => family.family.total.restrict member (FibreAxes.specialize (written 0))) same

private def evaluatedSection {lineContext : Presheaf.{0}} {type : Small lineContext}
    {data : PathLine context type.family.projection}
    (path : Section (data.fibrant type.kan)) (position : Map context Interval) :
    Map context type.family.total where
  apply := fun site => evaluate (path.member.apply site).2 (position.apply site)
  natural := fun site sub => by
    have read := evaluate_natural (path.member.apply site).2 (position.apply site) sub
    have values := congrArg
      (fun (member : data.displayed.total.At _) => member.2.value) (path.member.natural site sub)
    exact read.trans ((evaluate_congr values _).trans
      (congrArg (evaluate (path.member.apply (context.restrict site sub)).2) (position.natural site sub)))

private def applicationOver {endpoints : Endpoints ambient} (path : Section (pathType endpoints))
    (position : Map context Interval) : TermField ambient (siteMap position) where
  member := evaluatedSection path position
  indexed site := (evaluate_index (path.member.apply site).2 (position.apply site)).trans
    (congrArg (fun parameter => (parameter, position.apply site)) (path.indexed site))

/-- Application synthesizes the ambient type at the actual position
section. It checks the parameter by the path member's incidence law. -/
def application {endpoints : Endpoints ambient} (path : Section (pathType endpoints))
    (position : Map context Interval) :
    Section (ambient.reindex (siteMap position)) :=
  DependentPiSigma.Section.recover (Comparison.canonical ambient (siteMap position)) (applicationOver path position)

theorem application_value {endpoints : Endpoints ambient} (path : Section (pathType endpoints))
    (position : Map context Interval) (site : context.At d) :
    (ambient.family.reindexFamilyMap (siteMap position)).value.apply ((application path position).member.apply site) =
      evaluate (path.member.apply site).2 (position.apply site) :=
  DependentPiSigma.Section.recover_value (Comparison.canonical ambient (siteMap position))
    (applicationOver path position) site

theorem abstraction_beta (body : Section ambient) (position : Map context Interval) :
    (application (abstract body) position).member = (body.pull (siteMap position)).member :=
  DependentPiSigma.Section.recover_unique _ _
    (application (abstract body) position) (fun site =>
      (application_value (abstract body) position site).trans (evaluate_beta body site _))

theorem endpoint_beta {endpoints : Endpoints ambient} (path : Section (pathType endpoints)) (side : Bool) :
    (application path (endpointPosition context side)).member = (endpoints side).member := by
  apply Map.equal_of_apply_eq
  intro d site
  apply (ambient.family.reindexLift (endpointSite context side)).ext
  · exact ((application path (endpointPosition context side)).indexed site).trans ((endpoints side).indexed site).symm
  · exact (application_value path (endpointPosition context side) site).trans
      ((evaluate_endpoint (path.member.apply site).2 side).trans
        (congrArg ((line endpoints).endpoint side).apply (path.indexed site)))

section ArbitraryPathHead

variable {lineContext : Presheaf.{0}} {family : Small lineContext}
variable (data : PathLine context family.family.projection)

private def linePosition (site : context.At d) (position : Interval.At d) : lineContext.At d :=
  Quot.lift (fun sub : CubeSub 1 d => lineContext.restrict (data.line site) (FibreAxes.specialize (sub 0)))
    (fun _ _ same => lineContext.congruent _ (specialize_eq same)) position

private theorem linePosition_natural (site : context.At d) (position : Interval.At d) (sub : CubeSub d e) :
    lineContext.restrict (linePosition data site position) sub =
      linePosition data (context.restrict site sub) (Interval.restrict position sub) := by
  induction position using Quot.ind with
  | mk written =>
    change lineContext.restrict (lineContext.restrict (data.line site) (FibreAxes.specialize (written 0))) sub =
      lineContext.restrict (data.line (context.restrict site sub))
        (FibreAxes.specialize ((written 0).subst sub))
    rw [lineContext.compose, PathLine.Member.specialize_restrict, ← lineContext.compose, data.natural]

/-- A declared dependent PathLine determines the ambient type at the
actual scoped interval argument, even for a nonconstant ambient line. -/
def evaluationSite (position : Map context Interval) : Map context lineContext where
  apply site := linePosition data site (position.apply site)
  natural site sub := (linePosition_natural data site (position.apply site) sub).trans
    (congrArg (linePosition data (context.restrict site sub)) (position.natural site sub))

private theorem evaluateAtSite {site : context.At d} (path : data.Member site) (position : Interval.At d) :
    family.family.projection.apply (evaluate path position) = linePosition data site position := by
  induction position using Quot.ind with
  | mk written => exact path.evaluate_at (written 0)

private def generalApplicationOver (path : Section (data.fibrant family.kan)) (position : Map context Interval) :
    TermField family (evaluationSite data position) where
  member := evaluatedSection path position
  indexed site := (evaluateAtSite data (path.member.apply site).2 (position.apply site)).trans
    (congrArg (fun parameter => linePosition data parameter (position.apply site)) (path.indexed site))

/-- Eliminate an already formed Path head. The type is produced from
its own declared line and the actual position map. -/
def applyHead (path : Section (data.fibrant family.kan)) (position : Map context Interval) :
    Section (family.reindex (evaluationSite data position)) :=
  DependentPiSigma.Section.recover (Comparison.canonical family (evaluationSite data position))
    (generalApplicationOver data path position)

theorem applyHead_value (path : Section (data.fibrant family.kan)) (position : Map context Interval)
    (site : context.At d) :
    (family.family.reindexFamilyMap (evaluationSite data position)).value.apply
      ((applyHead data path position).member.apply site) =
      evaluate (path.member.apply site).2 (position.apply site) :=
  DependentPiSigma.Section.recover_value (Comparison.canonical family (evaluationSite data position))
    (generalApplicationOver data path position) site

theorem applyHead_endpoint (path : Section (data.fibrant family.kan)) (side : Bool) (site : context.At d) :
    (family.family.reindexFamilyMap (evaluationSite data (endpointPosition context side))).value.apply
      ((applyHead data path (endpointPosition context side)).member.apply site) =
      (data.endpoint side).apply site :=
  (applyHead_value data path (endpointPosition context side) site).trans
    ((evaluate_endpoint (path.member.apply site).2 side).trans
      (congrArg (data.endpoint side).apply (path.indexed site)))

end ArbitraryPathHead

theorem expectedSite {endpoints : Endpoints ambient} (position : Map context Interval) :
    evaluationSite (line endpoints) position = siteMap position := by
  apply Map.equal_of_apply_eq
  intro d site
  change linePosition (line endpoints) site (position.apply site) = (site, position.apply site)
  generalize position.apply site = point
  induction point using Quot.ind with
  | mk written =>
    exact (generic_specialize context site (written 0)).trans
      (congrArg (fun coordinate => (site, coordinate)) (Quot.sound fun i truth => by
        have only : i = 0 := Subsingleton.elim _ _
        subst i
        rfl))

theorem abstractAt_apply_value (body : Section ambient) (ends : Endpoints ambient)
    (fit : BoundaryMatches body ends) (position : Map context Interval) (site : context.At d) :
    (ambient.family.reindexFamilyMap (evaluationSite (line ends) position)).value.apply
      ((applyHead (line ends) (abstractAt body ends fit) position).member.apply site) =
      body.member.apply ((siteMap position).apply site) :=
  (applyHead_value (line ends) (abstractAt body ends fit) position site).trans
    (evaluate_abstractAt_beta body ends fit site (position.apply site))

private theorem section_ext {base : Presheaf.{0}} {type : Small base}
    {first next : Section type} (members : first.member = next.member) : first = next := by
  cases first
  cases next
  cases members
  rfl

theorem BoundaryMatches.endpoints_eq {body : Section ambient} {ends : Endpoints ambient}
    (fit : BoundaryMatches body ends) : computedEndpoints body = ends :=
  funext fun side => section_ext (fit side)

section ComparisonSquare

variable {old new oldAmbient newAmbient : Presheaf.{0}}
variable {oldType : Small oldAmbient} {localType : Small newAmbient}
variable {baseChange : Map new old} {change : Map newAmbient oldAmbient}
variable (ambientComparison : Comparison localType oldType change)
variable {newSite : Map new newAmbient} {oldSite : Map old oldAmbient}
variable (square : newSite.thenMap change = baseChange.thenMap oldSite)

private def comparisonAcross : Comparison (localType.reindex newSite) (oldType.reindex oldSite) baseChange := by
  let pulled := Comparison.canonical localType newSite
  let composite : Comparison (localType.reindex newSite) oldType (newSite.thenMap change) :=
    ⟨pulled.map.thenFamily ambientComparison.map, pulled.lift.thenLift ambientComparison.lift,
      FamilyMap.Preserves.thenFamily pulled.preserves ambientComparison.preserves⟩
  exact Comparison.factor oldSite baseChange (square ▸ composite)

private theorem comparison_cast_apply {X Y : Presheaf.{0}} {A : Small Y} {B : Small X}
    {first next : Map X Y} (equal : first = next) (comp : Comparison B A first)
    (value : B.family.total.At d) :
    (equal ▸ comp : Comparison B A next).map.value.apply value = comp.map.value.apply value := by
  subst next
  rfl

private theorem comparisonAcross_projects (member : (localType.reindex newSite).family.total.At d) :
    (oldType.family.reindexFamilyMap oldSite).value.apply
      ((comparisonAcross ambientComparison square).map.value.apply member) =
    ambientComparison.map.value.apply ((localType.family.reindexFamilyMap newSite).value.apply member) := by
  unfold comparisonAcross
  let pulled := Comparison.canonical localType newSite
  let composite : Comparison (localType.reindex newSite) oldType (newSite.thenMap change) :=
    ⟨pulled.map.thenFamily ambientComparison.map, pulled.lift.thenLift ambientComparison.lift,
      FamilyMap.Preserves.thenFamily pulled.preserves ambientComparison.preserves⟩
  let over : Comparison (localType.reindex newSite) oldType (baseChange.thenMap oldSite) := square ▸ composite
  exact ((oldType.family.reindexLift oldSite).lift_value _ _ (over.map.over member)).trans
    (comparison_cast_apply square composite member)

end ComparisonSquare


section PathSubstitution

variable {oldBase newBase oldAmbient newAmbient : Presheaf.{0}}
variable {family : Small oldAmbient} {localFamily : Small newAmbient}
variable {baseChange : Map newBase oldBase} {change : Map newAmbient oldAmbient}
variable {data : PathLine oldBase family.family.projection}
variable (shape : PathLine.LinePull data baseChange change)
variable (ambientComparison : Comparison localFamily family change)

private abbrev pulledLine :=
  shape.path ambientComparison.map ambientComparison.lift

/-- Cartesian comparison for the selected native Path type, with the
old endpoint sections obtained from the actual local ones. -/
def pathComparison :
    Comparison ((pulledLine shape ambientComparison).fibrant localFamily.kan) (data.fibrant family.kan) baseChange :=
  ⟨shape.pathMap ambientComparison.map ambientComparison.lift,
    shape.pathLift ambientComparison.map ambientComparison.lift,
    shape.pathMap_preserves ambientComparison.map ambientComparison.lift ambientComparison.preserves⟩

private theorem endpoint_map (position : Map oldBase Interval) (site : newBase.At d) :
    change.apply ((evaluationSite (pulledLine shape ambientComparison) (baseChange.thenMap position)).apply site) =
      (evaluationSite data position).apply (baseChange.apply site) := by
  change change.apply (linePosition (pulledLine shape ambientComparison) site (position.apply (baseChange.apply site))) =
    linePosition data (baseChange.apply site) (position.apply (baseChange.apply site))
  generalize position.apply (baseChange.apply site) = arg
  induction arg using Quot.ind with
  | mk written =>
    change change.apply (newAmbient.restrict (shape.line site) (FibreAxes.specialize (written 0))) =
      oldAmbient.restrict (data.line (baseChange.apply site)) (FibreAxes.specialize (written 0))
    exact (change.natural (shape.line site) _).symm.trans
      (congrArg (fun line => oldAmbient.restrict line (FibreAxes.specialize (written 0))) (shape.over site))

/-- The inferred result of Path application compares to the original
selected type by factoring the ambient pullback through the actual
evaluation site. -/
def selectedComparison (position : Map oldBase Interval) :
    Comparison
      (localFamily.reindex (evaluationSite (pulledLine shape ambientComparison) (baseChange.thenMap position)))
      (family.reindex (evaluationSite data position)) baseChange :=
  comparisonAcross ambientComparison (Map.equal_of_apply_eq (endpoint_map shape ambientComparison position))

theorem selectedComparison_projects (position : Map oldBase Interval)
    (member : (localFamily.reindex
      (evaluationSite (pulledLine shape ambientComparison) (baseChange.thenMap position))).family.total.At d) :
    (family.family.reindexFamilyMap (evaluationSite data position)).value.apply
      ((selectedComparison shape ambientComparison position).map.value.apply member) =
    ambientComparison.map.value.apply
      ((localFamily.family.reindexFamilyMap
        (evaluationSite (pulledLine shape ambientComparison) (baseChange.thenMap position))).value.apply member) :=
  comparisonAcross_projects ambientComparison
    (Map.equal_of_apply_eq (endpoint_map shape ambientComparison position)) member

private theorem evaluate_map {site : newBase.At d} (member : (pulledLine shape ambientComparison).Member site)
    (position : Interval.At d) :
    evaluate ((shape.mapMember ambientComparison.map ambientComparison.lift) member) position =
      ambientComparison.map.value.apply (evaluate member position) := by
  induction position using Quot.ind with
  | mk written => exact shape.mapMember_evaluate ambientComparison.map ambientComparison.lift member (written 0)

/-- Path evaluation commutes with arbitrary mixed context substitution.
The compared result is in the ambient type selected by the actual
reindexed interval argument, including either endpoint. -/
theorem substitute_application
    (oldPath : Section (data.fibrant family.kan))
    (localPath : Section ((pulledLine shape ambientComparison).fibrant localFamily.kan))
    (matchesPath : Section.Compares (pathComparison shape ambientComparison) oldPath localPath)
    (position : Map oldBase Interval) :
    Section.Compares (selectedComparison shape ambientComparison position)
      (applyHead data oldPath position)
      (applyHead (pulledLine shape ambientComparison) localPath (baseChange.thenMap position)) := by
  intro d site
  let oldSite := evaluationSite data position
  let newPosition := baseChange.thenMap position
  let newData := pulledLine shape ambientComparison
  let localApplication := applyHead newData localPath newPosition
  let oldApplication := applyHead data oldPath position
  let selection := selectedComparison shape ambientComparison position
  apply (family.family.reindexLift oldSite).ext
  · exact (selection.map.over _).trans
      ((congrArg baseChange.apply (localApplication.indexed site)).trans
        (oldApplication.indexed (baseChange.apply site)).symm)
  · rw [selectedComparison_projects]
    have readLocal := applyHead_value newData localPath newPosition site
    have readOld := applyHead_value data oldPath position (baseChange.apply site)
    have relatedLines := congrArg (fun (value : data.displayed.total.At d) => value.2.value) (matchesPath site)
    exact (congrArg ambientComparison.map.value.apply readLocal).trans
      ((evaluate_map shape ambientComparison (localPath.member.apply site).2 (position.apply (baseChange.apply site))).symm.trans
        ((evaluate_congr relatedLines _).trans readOld.symm))

/-- There is always a canonical local path section, obtained by lifting
its actual original member. No separate alignment of environments is needed. -/
theorem substitute_application_recovered (path : Section (data.fibrant family.kan))
    (position : Map oldBase Interval) :
    Section.Compares (selectedComparison shape ambientComparison position)
      (applyHead data path position)
      (applyHead (pulledLine shape ambientComparison)
        (Section.recover (pathComparison shape ambientComparison) (path.along baseChange))
        (baseChange.thenMap position)) :=
  substitute_application shape ambientComparison path _
    (Section.recover_compares (pathComparison shape ambientComparison) path) position

end PathSubstitution


section PathAbstractionSubstitution

variable {old new : Presheaf.{0}} (change : Map new old)
variable {oldType : Ambient old} {localType : Ambient new}
variable (ambientComparison : Comparison localType oldType (MixedSubstitution.liftDimension change))

private theorem generic_commutes (site : new.At d) :
    (MixedSubstitution.liftDimension change).apply (genericSite new site) =
      genericSite old (change.apply site) :=
  Prod.ext (change.natural site CubeSub.weaken).symm rfl

def abstractionShapeAt (ends : Endpoints oldType) :
    PathLine.LinePull (line ends) change (MixedSubstitution.liftDimension change) where
  line := genericSite new
  natural := generic_restrict new
  over := generic_commutes change

abbrev abstractionShape (oldBody : Section oldType) :=
  abstractionShapeAt change (computedEndpoints oldBody)

private theorem line_ext {base : Presheaf.{0}} {type : Ambient base}
    {first next : PathLine base type.family.projection}
    (generic : @first.line = @next.line) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases generic
  cases ends
  rfl

theorem abstraction_line_matches (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody) :
    line (computedEndpoints localBody) =
      (abstractionShape change oldBody).path ambientComparison.map ambientComparison.lift := by
  let shape := abstractionShape change oldBody
  refine line_ext (first := line (computedEndpoints localBody))
    (next := shape.path ambientComparison.map ambientComparison.lift) rfl ?_
  funext side
  apply Map.equal_of_apply_eq
  intro d site
  apply ambientComparison.lift.ext
  · exact ((line (computedEndpoints localBody)).endpoint_at side site).trans
      ((shape.path ambientComparison.map ambientComparison.lift).endpoint_at side site).symm
  · refine (congrArg ambientComparison.map.value.apply (computedEndpoint_value localBody side site)).trans ?_
    refine (bodyMatches ((endpointSite new side).apply site)).trans ?_
    exact (computedEndpoint_value oldBody side (change.apply site)).symm.trans
      (shape.endpoint_maps ambientComparison.map ambientComparison.lift side site).symm

private theorem section_cast_value {base : Presheaf.{0}} {type : Ambient base}
    {first next : PathLine base type.family.projection} (same : first = next)
    (value : Section (first.fibrant type.kan)) (site : base.At d) :
    (((same ▸ value : Section (next.fibrant type.kan)).member.apply site).2.value) =
      (value.member.apply site).2.value := by
  subst next
  rfl

/-- Use the endpoint comparisons to read the locally abstracted body
at the pulled Path type. The whole line remains the original output of
the local abstraction. -/
def abstractAfterSubstitution (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody) :
    Section (((abstractionShape change oldBody).path ambientComparison.map ambientComparison.lift).fibrant
      localType.kan) :=
  abstraction_line_matches change ambientComparison oldBody localBody bodyMatches ▸ abstract localBody

theorem substitute_abstraction (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody) :
    Section.Compares (pathComparison (abstractionShape change oldBody) ambientComparison)
      (abstract oldBody) (abstractAfterSubstitution change ambientComparison oldBody localBody bodyMatches) := by
  intro d site
  let localTerm := abstractAfterSubstitution change ambientComparison oldBody localBody bodyMatches
  let comparison := pathComparison (abstractionShape change oldBody) ambientComparison
  have base := (comparison.map.over (localTerm.member.apply site)).trans
    (congrArg change.apply (localTerm.indexed site))
  apply Sigma.ext base
  apply PathLine.Member.heq_value base
  change ambientComparison.map.value.apply (localTerm.member.apply site).2.value =
    oldBody.member.apply (genericSite old (change.apply site))
  exact (congrArg ambientComparison.map.value.apply
      (section_cast_value (abstraction_line_matches change ambientComparison oldBody localBody bodyMatches)
        (abstract localBody) site)).trans
    ((bodyMatches (genericSite new site)).trans (congrArg oldBody.member.apply (generic_commutes change site)))

theorem substitute_abstraction_recovered (body : Section oldType) :
    Section.Compares (pathComparison (abstractionShape change body) ambientComparison)
      (abstract body) (abstractAfterSubstitution change ambientComparison body
        (Section.recover ambientComparison (body.along (MixedSubstitution.liftDimension change)))
        (Section.recover_compares ambientComparison body)) :=
  substitute_abstraction change ambientComparison body _ (Section.recover_compares ambientComparison body)

/-- Restriction of the dependent ambient comparison to a declared
endpoint. The chosen Kan data are still preserved by this comparison. -/
def endpointComparison (side : Bool) :
    Comparison (localType.reindex (endpointSite new side)) (oldType.reindex (endpointSite old side)) change :=
  comparisonAcross ambientComparison (Map.equal_of_apply_eq fun _ => rfl)

theorem endpointComparison_projects (side : Bool) {d : Nat}
    (member : (localType.reindex (endpointSite new side)).family.total.At d) :
    (oldType.family.reindexFamilyMap (endpointSite old side)).value.apply
      ((endpointComparison change ambientComparison side).map.value.apply member) =
    ambientComparison.map.value.apply
      ((localType.family.reindexFamilyMap (endpointSite new side)).value.apply member) :=
  comparisonAcross_projects ambientComparison (newSite := endpointSite new side)
    (oldSite := endpointSite old side) (baseChange := change) (Map.equal_of_apply_eq fun _ => rfl) member

/-- The local Path formation is the Cartesian lift of the original line
as soon as its two declared endpoints compare. No abstraction body is
needed to form or transport a possibly empty Path type. -/
theorem declaredLine_matches (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) :
    line localEnds = (abstractionShapeAt change oldEnds).path ambientComparison.map ambientComparison.lift := by
  let shape := abstractionShapeAt change oldEnds
  refine line_ext (first := line localEnds) (next := shape.path ambientComparison.map ambientComparison.lift) rfl ?_
  funext side
  apply Map.equal_of_apply_eq
  intro d site
  apply ambientComparison.lift.ext
  · exact ((line localEnds).endpoint_at side site).trans
      ((shape.path ambientComparison.map ambientComparison.lift).endpoint_at side site).symm
  · have projected := (endpointComparison_projects change ambientComparison side
      ((localEnds side).member.apply site)).symm.trans
      (congrArg (oldType.family.reindexFamilyMap (endpointSite old side)).value.apply (endpoints side site))
    exact projected.trans (shape.endpoint_maps ambientComparison.map ambientComparison.lift side site).symm

private def relabelPathComparison (oldEnds : Endpoints oldType)
    {localLine : PathLine new localType.family.projection}
    (same : localLine = (abstractionShapeAt change oldEnds).path ambientComparison.map ambientComparison.lift) :
    Comparison (localLine.fibrant localType.kan) (pathType oldEnds) change :=
  same.symm ▸ pathComparison (abstractionShapeAt change oldEnds) ambientComparison

private theorem relabelPathComparison_value (oldEnds : Endpoints oldType)
    {localLine : PathLine new localType.family.projection}
    (same : localLine = (abstractionShapeAt change oldEnds).path ambientComparison.map ambientComparison.lift)
    {d : Nat} (member : localLine.displayed.total.At d) :
    ((relabelPathComparison change ambientComparison oldEnds same).map.value.apply member).2.value =
      ambientComparison.map.value.apply member.2.value := by
  subst localLine
  rfl

def declaredPathComparison (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) :
    Comparison (pathType localEnds) (pathType oldEnds) change :=
  relabelPathComparison change ambientComparison oldEnds
    (declaredLine_matches change ambientComparison oldEnds localEnds endpoints)

theorem declaredPathComparison_value (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) {d : Nat} (member : (line localEnds).displayed.total.At d) :
    ((declaredPathComparison change ambientComparison oldEnds localEnds endpoints).map.value.apply member).2.value =
      ambientComparison.map.value.apply member.2.value :=
  relabelPathComparison_value change ambientComparison oldEnds
    (declaredLine_matches change ambientComparison oldEnds localEnds endpoints) member

private def relabelSelectedComparison (oldEnds : Endpoints oldType) (position : Map old Interval)
    {localLine : PathLine new localType.family.projection}
    (same : localLine = (abstractionShapeAt change oldEnds).path ambientComparison.map ambientComparison.lift) :
    Comparison (localType.reindex (evaluationSite localLine (change.thenMap position)))
      (oldType.reindex (evaluationSite (line oldEnds) position)) change :=
  same.symm ▸ selectedComparison (abstractionShapeAt change oldEnds) ambientComparison position

def declaredSelectedComparison (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) (position : Map old Interval) :
    Comparison (localType.reindex (evaluationSite (line localEnds) (change.thenMap position)))
      (oldType.reindex (evaluationSite (line oldEnds) position)) change :=
  relabelSelectedComparison change ambientComparison oldEnds position
    (declaredLine_matches change ambientComparison oldEnds localEnds endpoints)

private theorem application_compares_relabelled (oldEnds : Endpoints oldType) (position : Map old Interval)
    {localLine : PathLine new localType.family.projection}
    (same : localLine = (abstractionShapeAt change oldEnds).path ambientComparison.map ambientComparison.lift)
    (oldPath : Section (pathType oldEnds)) (localPath : Section (localLine.fibrant localType.kan))
    (pathMatch : Section.Compares (relabelPathComparison change ambientComparison oldEnds same) oldPath localPath) :
    Section.Compares (relabelSelectedComparison change ambientComparison oldEnds position same)
      (applyHead (line oldEnds) oldPath position) (applyHead localLine localPath (change.thenMap position)) := by
  subst localLine
  exact substitute_application (abstractionShapeAt change oldEnds) ambientComparison oldPath localPath pathMatch position

/-- Evaluation compares the actual selected fibres of two independently
held Paths at the substituted coordinate. -/
theorem application_compares_declared (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side))
    (oldPath : Section (pathType oldEnds)) (localPath : Section (pathType localEnds))
    (pathMatch : Section.Compares (declaredPathComparison change ambientComparison oldEnds localEnds endpoints) oldPath localPath)
    (position : Map old Interval) :
    Section.Compares (declaredSelectedComparison change ambientComparison oldEnds localEnds endpoints position)
      (applyHead (line oldEnds) oldPath position) (applyHead (line localEnds) localPath (change.thenMap position)) :=
  application_compares_relabelled change ambientComparison oldEnds position
    (declaredLine_matches change ambientComparison oldEnds localEnds endpoints) oldPath localPath pathMatch

def pullDeclaredEndpoints (ends : Endpoints oldType) : Endpoints localType :=
  fun side => Section.recover (endpointComparison change ambientComparison side) ((ends side).along change)

theorem pullDeclaredEndpoints_compares (ends : Endpoints oldType) (side : Bool) :
    Section.Compares (endpointComparison change ambientComparison side)
      (ends side) (pullDeclaredEndpoints change ambientComparison ends side) :=
  Section.recover_compares _ _

/-- The declared restrictions remain valid after any mixed
substitution, with the two endpoints recovered independently in the
actual fibres selected by that substitution. -/
theorem boundary_substitute (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (ends : Endpoints oldType) (fit : BoundaryMatches oldBody ends) :
    BoundaryMatches localBody (pullDeclaredEndpoints change ambientComparison ends) := by
  intro side
  let oldSite := endpointSite old side
  let newSite := endpointSite new side
  let comparison := endpointComparison change ambientComparison side
  let restricted := computedEndpoints localBody side
  refine Section.recover_unique comparison ((ends side).along change) restricted ?_
  intro d site
  apply (oldType.family.reindexLift oldSite).ext
  · exact (comparison.map.over _).trans ((congrArg change.apply (restricted.indexed site)).trans
      ((ends side).indexed (change.apply site)).symm)
  · refine (comparisonAcross_projects ambientComparison (newSite := newSite) (oldSite := oldSite)
      (baseChange := change) (Map.equal_of_apply_eq fun _ => rfl) (restricted.member.apply site)).trans ?_
    refine (congrArg ambientComparison.map.value.apply (computedEndpoint_value localBody side site)).trans ?_
    refine (bodyMatches (newSite.apply site)).trans ?_
    refine (computedEndpoint_value oldBody side (change.apply site)).symm.trans ?_
    exact congrArg (fun member : Map old (oldType.reindex oldSite).family.total =>
      (oldType.family.reindexFamilyMap oldSite).value.apply (member.apply (change.apply site))) (fit side)

/-- Independently obtained local endpoints agree with the restriction
of the local body if each of them projects to the old declared endpoint. -/
theorem boundary_substitute_declared (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) (fit : BoundaryMatches oldBody oldEnds) :
    BoundaryMatches localBody localEnds := by
  have exactEndpoints : localEnds = pullDeclaredEndpoints change ambientComparison oldEnds := by
    funext side
    exact section_ext (Section.recover_unique (endpointComparison change ambientComparison side)
      ((oldEnds side).along change) (localEnds side) (endpoints side))
  rw [exactEndpoints]
  exact boundary_substitute change ambientComparison oldBody localBody bodyMatches oldEnds fit

theorem abstractAt_compares_declared (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (oldEnds : Endpoints oldType) (localEnds : Endpoints localType)
    (endpoints : ∀ side, Section.Compares (endpointComparison change ambientComparison side)
      (oldEnds side) (localEnds side)) (oldFit : BoundaryMatches oldBody oldEnds)
    (localFit : BoundaryMatches localBody localEnds) :
    Section.Compares (declaredPathComparison change ambientComparison oldEnds localEnds endpoints)
      (abstractAt oldBody oldEnds oldFit) (abstractAt localBody localEnds localFit) := by
  intro d site
  let comparison := declaredPathComparison change ambientComparison oldEnds localEnds endpoints
  let value := (abstractAt localBody localEnds localFit).member.apply site
  have base : (comparison.map.value.apply value).1 = change.apply site := comparison.map.over value
  apply Sigma.ext base
  apply PathLine.Member.heq_value base
  exact (declaredPathComparison_value change ambientComparison oldEnds localEnds endpoints value).trans
    ((bodyMatches (genericSite new site)).trans (congrArg oldBody.member.apply (generic_commutes change site)))

theorem abstractAt_line_matches (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (ends : Endpoints oldType) (fit : BoundaryMatches oldBody ends) :
    line (pullDeclaredEndpoints change ambientComparison ends) =
      (abstractionShapeAt change ends).path ambientComparison.map ambientComparison.lift := by
  have localFit := (boundary_substitute change ambientComparison oldBody localBody bodyMatches ends fit).endpoints_eq
  rw [← localFit, ← fit.endpoints_eq]
  exact abstraction_line_matches change ambientComparison oldBody localBody bodyMatches

def abstractAtAfterSubstitution (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (ends : Endpoints oldType) (fit : BoundaryMatches oldBody ends) :
    Section (((abstractionShapeAt change ends).path ambientComparison.map ambientComparison.lift).fibrant
      localType.kan) :=
  abstractAt_line_matches change ambientComparison oldBody localBody bodyMatches ends fit ▸
    abstractAt localBody (pullDeclaredEndpoints change ambientComparison ends)
      (boundary_substitute change ambientComparison oldBody localBody bodyMatches ends fit)

theorem substitute_abstractAt (oldBody : Section oldType) (localBody : Section localType)
    (bodyMatches : Section.Compares ambientComparison oldBody localBody)
    (ends : Endpoints oldType) (fit : BoundaryMatches oldBody ends) :
    Section.Compares (pathComparison (abstractionShapeAt change ends) ambientComparison)
      (abstractAt oldBody ends fit)
      (abstractAtAfterSubstitution change ambientComparison oldBody localBody bodyMatches ends fit) := by
  intro d site
  let localTerm := abstractAtAfterSubstitution change ambientComparison oldBody localBody bodyMatches ends fit
  let comparison := pathComparison (abstractionShapeAt change ends) ambientComparison
  have base := (comparison.map.over (localTerm.member.apply site)).trans
    (congrArg change.apply (localTerm.indexed site))
  apply Sigma.ext base
  apply PathLine.Member.heq_value base
  change ambientComparison.map.value.apply (localTerm.member.apply site).2.value =
    oldBody.member.apply (genericSite old (change.apply site))
  exact (congrArg ambientComparison.map.value.apply
      (section_cast_value (abstractAt_line_matches change ambientComparison oldBody localBody bodyMatches ends fit)
        (abstractAt localBody _ _) site)).trans
    ((bodyMatches (genericSite new site)).trans (congrArg oldBody.member.apply (generic_commutes change site)))

end PathAbstractionSubstitution

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPaths
