import CubicalRawPathJudgements
import CubicalFinitePartialSystems

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentKan

open BoundSides (CubeSub Dimension)
open Russell.UATransport (intervalProduct)
open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open DependentPiSigma (Section)
open DependentPaths (Ambient genericSite generic_restrict generic_endpoint endpointSite)
open MixedSubstitution (TermField liftDimension)

structure Exterior (context : Presheaf.{0}) where
  face : Face context
  test : face.Test
  presented : ∀ {d} (site : context.At d),
    ∃ guard : Dimension d, Extent.atParameter face site = Extent.formula guard

/-- A written exterior face is evaluated in the actual dimension
coordinates, including in a context containing dependent term binders. -/
def Exterior.scoped (scope : Telescope context count) (guard : Dimension scope.dimensionCount) :
    Exterior context :=
  ⟨scope.faceOfExpression guard, scope.faceOfExpression_test guard,
    fun site => ⟨(scope.quoteExpression site guard).val, scope.faceOfExpression_presentation site guard⟩⟩

namespace Exterior

variable {context localContext : Presheaf.{0}} (guard : Exterior context)

def pull (change : Map localContext context) : Exterior localContext where
  face := guard.face.pull change
  test := guard.test.baseChange guard.face change
  presented site := by
    obtain ⟨written, exact⟩ := guard.presented (change.apply site)
    refine ⟨written, ?_⟩
    apply Extent.ext_holds
    intro e sub
    change guard.face.holds (change.apply (localContext.restrict site sub)) ↔ (Extent.formula written).holds sub
    rw [← change.natural, ← exact]

abbrev includeInterval : Map (intervalProduct guard.face.context) (intervalProduct context) :=
  liftDimension (forgetFace guard.face)

end Exterior

section Boundary

variable {context : Presheaf.{0}} {ambient : Ambient context} {n : Nat}

/-- Every row is a whole side in the actual face-restricted interval
context, in the pullback of the declared family on the line. -/
abbrev Sides (faces : Fin n → Exterior context) (ambient : Ambient context) :=
  (index : Fin n) → Section (ambient.reindex (faces index).includeInterval)

def cover (faces : Fin n → Exterior context) : Face context where
  holds site := ∃ index, (faces index).face.holds site
  stable := by
    intro d e site active sub
    obtain ⟨index, visible⟩ := active
    exact ⟨index, (faces index).face.stable visible sub⟩

def capMember (side : Bool) (cap : Section (ambient.reindex (endpointSite context side))) :
    Map context ambient.family.total :=
  cap.member.thenMap (ambient.family.reindexFamilyMap (endpointSite context side)).value

theorem capMember_parameter (side : Bool) (cap : Section (ambient.reindex (endpointSite context side)))
    (site : context.At d) :
    ambient.family.projection.apply ((capMember side cap).apply site) =
      (intervalProduct context).restrict (genericSite context site) (CubeSub.close side) :=
  ((ambient.family.reindexFamilyMap (endpointSite context side)).over (cap.member.apply site)).trans
    ((congrArg (endpointSite context side).apply (cap.indexed site)).trans (generic_endpoint context site side).symm)

def sideMember (guard : Exterior context) (term : Section (ambient.reindex guard.includeInterval)) :
    Map (intervalProduct guard.face.context) ambient.family.total :=
  term.member.thenMap (ambient.family.reindexFamilyMap guard.includeInterval).value

def sideLine (guard : Exterior context) (term : Section (ambient.reindex guard.includeInterval))
    (site : guard.face.context.At d) : ambient.family.total.At (d+1) :=
  (sideMember guard term).apply (genericSite guard.face.context site)

theorem sideLine_parameter (guard : Exterior context) (term : Section (ambient.reindex guard.includeInterval))
    (site : guard.face.context.At d) :
    ambient.family.projection.apply (sideLine guard term site) = genericSite context site.val :=
  ((ambient.family.reindexFamilyMap guard.includeInterval).over (term.member.apply (genericSite guard.face.context site))).trans
    (congrArg guard.includeInterval.apply (term.indexed (genericSite guard.face.context site)))

theorem sideLine_restrict (guard : Exterior context) (term : Section (ambient.reindex guard.includeInterval))
    (site : guard.face.context.At d) (sub : CubeSub d e) :
    ambient.family.total.restrict (sideLine guard term site) sub.lift =
      sideLine guard term (guard.face.context.restrict site sub) :=
  ((sideMember guard term).natural (genericSite guard.face.context site) sub.lift).trans
    (congrArg (sideMember guard term).apply (generic_restrict guard.face.context site sub))

/-- Exact lower and whole-line overlap obligations. These compare
actual values on all generalized sites of the corresponding face. -/
structure Valid (faces : Fin n → Exterior context)
    (cap : Section (ambient.reindex (endpointSite context false))) (sides : Sides faces ambient) : Prop where
  lower : ∀ {d} (index : Fin n) (site : (faces index).face.context.At d),
    ambient.family.total.restrict (sideLine (faces index) (sides index) site) (CubeSub.close false) =
      (capMember false cap).apply site.val
  agrees : ∀ {d} (left right : Fin n) (site : context.At d)
    (onLeft : (faces left).face.holds site) (onRight : (faces right).face.holds site),
    sideLine (faces left) (sides left) ⟨site, onLeft⟩ = sideLine (faces right) (sides right) ⟨site, onRight⟩

/-- A finite comparison implementation must reflect actual agreement.
Only boundary equality is delegated to this interface. -/
structure BoundaryCheck (faces : Fin n → Exterior context) (ambient : Ambient context) where
  test : Section (ambient.reindex (endpointSite context false)) → Sides faces ambient → Bool
  exact : ∀ cap sides, test cap sides = true ↔ Valid faces cap sides

private def lineFamily (family : Presheaf.{0}) : Presheaf.{0} where
  At d := family.At (d+1)
  restrict body sub := family.restrict body sub.lift
  identity body := by rw [cube_lift_identity, family.identity]
  compose body first next := by rw [family.compose, CubeSub.lift_compose]
  congruent := by
    intro d e body first next same
    exact family.congruent body same.lift

private def row (guard : Exterior context) (term : Section (ambient.reindex guard.includeInterval))
    (site : context.At d) : Partial (lineFamily ambient.family.total) (Extent.atParameter guard.face site) where
  value sub active := sideLine guard term ⟨context.restrict site sub, active⟩
  natural sub next active _ :=
    (sideLine_restrict guard term ⟨context.restrict site sub, active⟩ next).trans
      (congrArg (sideLine guard term) (Subtype.ext (context.compose site sub next)))
  congruent same _ _ := congrArg (sideLine guard term) (Subtype.ext (context.congruent site same))

private def chartTable {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) (site : context.At d) :
    FinitePartialSystems.Presentation (lineFamily ambient.family.total) (Extent.atParameter (cover faces) site) where
  count := n
  branch index := Extent.atParameter (faces index).face site
  test index sub := (faces index).test.exposed (context.restrict site sub)
  test_iff index sub := (faces index).test.exposed_iff (context.restrict site sub)
  part index := row (faces index) (sides index) site
  covers _ := Iff.rfl
  agrees sub left right onLeft onRight :=
    valid.agrees left right (context.restrict site sub) onLeft onRight

private def assemble {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) (site : context.At d) :
    Wall ambient.family.total (Extent.atParameter (cover faces) site) where
  value := (chartTable valid site).assemble.value
  natural := (chartTable valid site).assemble.natural
  congruent := (chartTable valid site).assemble.congruent

private theorem assembled_row {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) (site : context.At d) (sub : CubeSub d e)
    (active : (Extent.atParameter (cover faces) site).holds sub) (index : Fin n)
    (onRow : (faces index).face.holds (context.restrict site sub)) :
    (assemble valid site).value sub active = sideLine (faces index) (sides index) ⟨context.restrict site sub, onRow⟩ :=
  (chartTable valid site).assemble_on sub active index onRow

private theorem allowed (site : context.At d) : (count : Nat) → (faces : Fin count → Exterior context) →
    Cofibrations.original.allows (Extent.atParameter (cover faces) site)
  | 0, _ => by
    refine ⟨.bottom, Extent.ext_holds fun probe => ⟨?_, ?_⟩⟩
    · intro no; exact Bool.noConfusion no
    · rintro ⟨index, _⟩; exact Fin.elim0 index
  | count+1, faces => by
    obtain ⟨head, headNamed⟩ := (faces 0).presented site
    obtain ⟨tail, tailNamed⟩ := allowed site count (fun index => faces index.succ)
    refine ⟨.join head tail, ?_⟩
    rw [← Extent.formula_union, ← headNamed, tailNamed]
    apply Extent.ext_holds
    intro e probe
    constructor
    · rintro (root | ⟨index, active⟩)
      · exact ⟨0, root⟩
      · exact ⟨index.succ, active⟩
    · rintro ⟨index, active⟩
      exact Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) index active

/-- Build the actual native box at a context site, retaining the whole
compiled side on every exterior representative. -/
def box {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) (site : context.At d) :
    Box ambient.family.projection d where
  parameter := genericSite context site
  extent := Extent.atParameter (cover faces) site
  cap := (capMember false cap).apply site
  side := assemble valid site
  capAt := capMember_parameter false cap site
  sideAt sub active := by
    have ready := active
    obtain ⟨index, onRow⟩ := ready
    change ambient.family.projection.apply ((assemble valid site).value sub active) = _
    rw [assembled_row valid site sub active index onRow]
    exact (sideLine_parameter (faces index) (sides index) ⟨context.restrict site sub, onRow⟩).trans
      (generic_restrict context site sub).symm
  lower sub active := by
    have ready := active
    obtain ⟨index, onRow⟩ := ready
    change ambient.family.total.restrict ((assemble valid site).value sub active) (CubeSub.close false) = _
    rw [assembled_row valid site sub active index onRow]
    exact (valid.lower index ⟨context.restrict site sub, onRow⟩).trans ((capMember false cap).natural site sub).symm

theorem boxAllowed {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) (site : context.At d) :
    Cofibrations.original.allows (box valid site).extent :=
  allowed site n faces

theorem box_pull {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) (site : context.At d) (sub : CubeSub d e) :
    (box valid site).pull sub = box valid (context.restrict site sub) := by
  have extent {f : Nat} (probe : CubeSub e f) :
      ((box valid site).pull sub).extent.holds probe ↔
        (box valid (context.restrict site sub)).extent.holds probe := by
    change (cover faces).holds (context.restrict site (sub.thenDo probe)) ↔
      (cover faces).holds (context.restrict (context.restrict site sub) probe)
    rw [context.compose]
  apply Box.ext_components (generic_restrict context site sub) (Extent.ext_holds extent) ((capMember false cap).natural site sub)
  intro f probe before after
  have ready := before
  obtain ⟨index, onRow⟩ := ready
  have here : (faces index).face.holds (context.restrict (context.restrict site sub) probe) :=
    (context.compose site sub probe).symm ▸ onRow
  change (assemble valid site).value (sub.thenDo probe) before =
    (assemble valid (context.restrict site sub)).value probe after
  rw [assembled_row valid site _ before index onRow, assembled_row valid _ probe after index here]
  exact congrArg (sideLine (faces index) (sides index)) (Subtype.ext (context.compose site sub probe).symm)

private def composeOver {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) :
    TermField ambient (endpointSite context true) where
  member :=
    { apply := fun site => ambient.kan.compose (box valid site) (boxAllowed valid site)
      natural := fun site sub =>
        (ambient.kan.natural (box valid site) (boxAllowed valid site) sub).trans
          (ambient.kan.compose_equal (box_pull valid site sub) _ _) }
  indexed site := (ambient.kan.atUpper (box valid site) (boxAllowed valid site)).trans (generic_endpoint context site true)

/-- The result type is formed at the actual upper endpoint of the
declared bound family. -/
def compose {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) :
    Section (ambient.reindex (endpointSite context true)) :=
  Section.recover (Comparison.canonical ambient (endpointSite context true)) (composeOver valid)

theorem compose_exact {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) (site : context.At d) :
    (capMember true (compose valid)).apply site = ambient.kan.compose (box valid site) (boxAllowed valid site) :=
  Section.recover_value (Comparison.canonical ambient (endpointSite context true)) (composeOver valid) site

theorem compose_on_row {faces : Fin n → Exterior context} {cap : Section (ambient.reindex (endpointSite context false))}
    {sides : Sides faces ambient} (valid : Valid faces cap sides) (site : context.At d) (sub : CubeSub d e)
    (index : Fin n) (active : (faces index).face.holds (context.restrict site sub)) :
    ambient.family.total.restrict ((capMember true (compose valid)).apply site) sub =
      ambient.family.total.restrict (sideLine (faces index) (sides index) ⟨context.restrict site sub, active⟩)
        (CubeSub.close true) := by
  have atBox : (box valid site).extent.holds sub := ⟨index, active⟩
  rw [compose_exact, ambient.kan.onSide _ _ sub atBox]
  exact congrArg (fun value => ambient.family.total.restrict value (CubeSub.close true))
    (assembled_row valid site sub atBox index active)

def fillEndpoints {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) : DependentPaths.Endpoints ambient
  | false => cap
  | true => compose valid

/-- Chosen filling is an actual whole dependent path with the cap
and computed composite as its endpoints. -/
def fill {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) : Section (DependentPaths.pathType (fillEndpoints valid)) where
  member :=
    { apply := fun site => ⟨site, {
        value := ambient.kan.cchmFilling.fill (box valid site) (boxAllowed valid site)
        atLine := ambient.kan.cchmFilling.atParameter (box valid site) (boxAllowed valid site)
        endpoint := fun side => by
          cases side
          · exact ambient.kan.cchmFilling.lower (box valid site) (boxAllowed valid site)
          · exact (ambient.kan.cchmFilling.upper (box valid site) (boxAllowed valid site)).trans
              (compose_exact valid site).symm }⟩
      natural := fun site sub => Sigma.ext rfl (PathLine.Member.heq_value rfl
        ((ambient.kan.cchmFilling.natural (box valid site) (boxAllowed valid site) sub).trans
          (ambient.kan.cchmFilling.fill_equal (box_pull valid site sub) _ (boxAllowed valid (context.restrict site sub))))) }
  indexed _ := rfl

theorem fill_on_row {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (valid : Valid faces cap sides) (site : context.At d) (sub : CubeSub d e)
    (index : Fin n) (active : (faces index).face.holds (context.restrict site sub)) :
    ambient.family.total.restrict ((fill valid).member.apply site).2.value sub.lift =
      sideLine (faces index) (sides index) ⟨context.restrict site sub, active⟩ := by
  have onBox : (box valid site).extent.holds sub := ⟨index, active⟩
  exact (ambient.kan.cchmFilling.onSide (box valid site) (boxAllowed valid site) sub onBox).trans
    (assembled_row valid site sub onBox index active)

end Boundary


section Mixed

variable {old new : Presheaf.{0}} {change : Map new old}
variable {ambient : Ambient old} {localType : Ambient new}
variable (comparison : Comparison localType ambient (liftDimension change))

private theorem map_generic {source target : Presheaf.{0}} (map : Map source target) (site : source.At d) :
    (liftDimension map).apply (genericSite source site) = genericSite target (map.apply site) :=
  Prod.ext (map.natural site CubeSub.weaken).symm rfl

private def crossed
    {X Y : Presheaf.{0}} {oldSite : Map Y (intervalProduct old)} {newSite : Map X (intervalProduct new)}
    (map : Map X Y) (equal : newSite.thenMap (liftDimension change) = map.thenMap oldSite) :
    Comparison (localType.reindex newSite) (ambient.reindex oldSite) map := by
  let before := Comparison.canonical localType newSite
  let composite : Comparison (localType.reindex newSite) ambient (newSite.thenMap (liftDimension change)) :=
    ⟨before.map.thenFamily comparison.map, before.lift.thenLift comparison.lift,
      FamilyMap.Preserves.thenFamily before.preserves comparison.preserves⟩
  exact Comparison.factor oldSite map (equal ▸ composite)

private theorem cross_cast {X Y : Presheaf.{0}} {first next : Map X Y} {A : Small Y} {B : Small X}
    (names : first = next) (candidate : Comparison B A first) (v : B.family.total.At d) :
    (names ▸ candidate : Comparison B A next).map.value.apply v = candidate.map.value.apply v := by
  subst next
  rfl

private theorem crossed_projects
    {X Y : Presheaf.{0}} {oldSite : Map Y (intervalProduct old)} {newSite : Map X (intervalProduct new)}
    (map : Map X Y) (equal : newSite.thenMap (liftDimension change) = map.thenMap oldSite)
    (member : (localType.reindex newSite).family.total.At d) :
    (ambient.family.reindexFamilyMap oldSite).value.apply ((crossed comparison map equal).map.value.apply member) =
      comparison.map.value.apply ((localType.family.reindexFamilyMap newSite).value.apply member) := by
  unfold crossed
  let before := Comparison.canonical localType newSite
  let composite : Comparison (localType.reindex newSite) ambient (newSite.thenMap (liftDimension change)) :=
    ⟨before.map.thenFamily comparison.map, before.lift.thenLift comparison.lift,
      FamilyMap.Preserves.thenFamily before.preserves comparison.preserves⟩
  let moved : Comparison (localType.reindex newSite) ambient (map.thenMap oldSite) := equal ▸ composite
  exact ((ambient.family.reindexLift oldSite).lift_value _ _ (moved.map.over member)).trans
    (cross_cast equal composite member)

abbrev endpointComparison (side : Bool) :
    Comparison (localType.reindex (endpointSite new side)) (ambient.reindex (endpointSite old side)) change :=
  crossed comparison change (Map.equal_of_apply_eq fun _ => rfl)

abbrev sideComparison (guard : Exterior old) :
    Comparison (localType.reindex (guard.pull change).includeInterval) (ambient.reindex guard.includeInterval)
      (liftDimension (guard.face.contextMap change)) :=
  crossed comparison (liftDimension (guard.face.contextMap change)) (Map.equal_of_apply_eq fun _ => rfl)

theorem capMember_projects (side : Bool) (cap : Section (ambient.reindex (endpointSite old side)))
    (current : Section (localType.reindex (endpointSite new side)))
    (agrees : Section.Compares (endpointComparison comparison side) cap current) (site : new.At d) :
    comparison.map.value.apply ((capMember side current).apply site) =
      (capMember side cap).apply (change.apply site) :=
  (crossed_projects comparison (newSite := endpointSite new side) (oldSite := endpointSite old side)
    change (Map.equal_of_apply_eq fun _ => rfl) (current.member.apply site)).symm.trans
    (congrArg (ambient.family.reindexFamilyMap (endpointSite old side)).value.apply (agrees site))

theorem sideLine_projects (guard : Exterior old) (term : Section (ambient.reindex guard.includeInterval))
    (current : Section (localType.reindex (guard.pull change).includeInterval))
    (agrees : Section.Compares (sideComparison comparison guard) term current)
    (site : (guard.pull change).face.context.At d) :
    comparison.map.value.apply (sideLine (guard.pull change) current site) =
      sideLine guard term ((guard.face.contextMap change).apply site) := by
  let oldTo := liftDimension (guard.face.contextMap change)
  let localSite := genericSite ((guard.pull change).face.context) site
  refine (crossed_projects comparison (newSite := (guard.pull change).includeInterval) (oldSite := guard.includeInterval)
    oldTo (Map.equal_of_apply_eq fun _ => rfl)
    (current.member.apply localSite)).symm.trans ?_
  exact (congrArg (ambient.family.reindexFamilyMap guard.includeInterval).value.apply (agrees localSite)).trans
    (congrArg (sideMember guard term).apply (map_generic (guard.face.contextMap change) site))

variable {n : Nat} {faces : Fin n → Exterior old}
variable {cap : Section (ambient.reindex (endpointSite old false))} {sides : Sides faces ambient}
variable {currentCap : Section (localType.reindex (endpointSite new false))}
variable {currentSides : Sides (fun i => (faces i).pull change) localType}

/-- Actual local boundary obligations follow from the old obligations
and the canonical incidence maps for cap and whole sides. -/
theorem valid_substitute (valid : Valid faces cap sides)
    (capMatches : Section.Compares (endpointComparison comparison false) cap currentCap)
    (sidesMatch : ∀ i : Fin n, Section.Compares (sideComparison comparison (faces i)) (sides i) (currentSides i)) :
    Valid (fun i => (faces i).pull change) currentCap currentSides := by
  constructor
  · intro d index site
    apply comparison.lift.ext
    · exact (localType.family.projection.natural _ (CubeSub.close false)).symm.trans
        ((congrArg (fun value => (intervalProduct new).restrict value (CubeSub.close false))
          (sideLine_parameter _ _ site)).trans (capMember_parameter false currentCap site.val).symm)
    · let oldSite := ((faces index).face.contextMap change).apply site
      exact (comparison.map.value.natural _ (CubeSub.close false)).symm.trans
        ((congrArg (fun value => ambient.family.total.restrict value (CubeSub.close false))
          (sideLine_projects comparison (faces index) (sides index) (currentSides index) (sidesMatch index) site)).trans
          ((valid.lower index oldSite).trans (capMember_projects comparison false cap currentCap capMatches site.val).symm))
  · intro d left right site onLeft onRight
    apply comparison.lift.ext
    · exact (sideLine_parameter _ _ ⟨site, onLeft⟩).trans (sideLine_parameter _ _ ⟨site, onRight⟩).symm
    · exact (sideLine_projects comparison (faces left) (sides left) (currentSides left) (sidesMatch left)
          ⟨site, onLeft⟩).trans ((valid.agrees left right (change.apply site) onLeft onRight).trans
        (sideLine_projects comparison (faces right) (sides right) (currentSides right) (sidesMatch right)
          ⟨site, onRight⟩).symm)

/-- The mixed context substitution maps the entire native box to the
old box at the changed point. Wall selection is compared by its
active row, even if the compiled fibre uses a different representative. -/
theorem box_substitute (valid : Valid faces cap sides)
    (capMatches : Section.Compares (endpointComparison comparison false) cap currentCap)
    (sidesMatch : ∀ i : Fin n, Section.Compares (sideComparison comparison (faces i)) (sides i) (currentSides i))
    (site : new.At d) :
    comparison.map.mapBox (box (valid_substitute comparison valid capMatches sidesMatch) site) =
      box valid (change.apply site) := by
  let ready := valid_substitute comparison valid capMatches sidesMatch
  refine Box.ext_components (map_generic change site) ?_
    (capMember_projects comparison false cap currentCap capMatches site) ?_
  · apply Extent.ext_holds
    intro e probe
    change (∃ i, (faces i).face.holds (change.apply (new.restrict site probe))) ↔
      (∃ i, (faces i).face.holds (old.restrict (change.apply site) probe))
    rw [change.natural]
  · intro e probe before after
    have rowExists := before
    obtain ⟨index, present⟩ := rowExists
    have oldActive : (faces index).face.holds (old.restrict (change.apply site) probe) :=
      (change.natural site probe).symm ▸ present
    change comparison.map.value.apply ((assemble ready site).value probe before) =
      (assemble valid (change.apply site)).value probe after
    rw [assembled_row ready site probe before index present, assembled_row valid (change.apply site) probe after index oldActive]
    exact (sideLine_projects comparison (faces index) (sides index) (currentSides index) (sidesMatch index)
      ⟨new.restrict site probe, present⟩).trans
      (congrArg (sideLine (faces index) (sides index)) (Subtype.ext (change.natural site probe).symm))

theorem compose_substitute (valid : Valid faces cap sides)
    (capMatches : Section.Compares (endpointComparison comparison false) cap currentCap)
    (sidesMatch : ∀ i : Fin n, Section.Compares (sideComparison comparison (faces i)) (sides i) (currentSides i)) :
    Section.Compares (endpointComparison comparison true) (compose valid)
      (compose (valid_substitute comparison valid capMatches sidesMatch)) := by
  intro d site
  let ready := valid_substitute comparison valid capMatches sidesMatch
  apply (ambient.family.reindexLift (endpointSite old true)).ext
  · exact ((endpointComparison comparison true).map.over _).trans
      ((congrArg change.apply ((compose ready).indexed site)).trans ((compose valid).indexed (change.apply site)).symm)
  · have projected := crossed_projects comparison (newSite := endpointSite new true) (oldSite := endpointSite old true)
      change (Map.equal_of_apply_eq fun _ => rfl) ((compose ready).member.apply site)
    refine projected.trans ?_
    change comparison.map.value.apply ((capMember true (compose ready)).apply site) =
      (capMember true (compose valid)).apply (change.apply site)
    rw [compose_exact, compose_exact]
    exact (comparison.preserves (box ready site) (boxAllowed ready site)).trans
      (ambient.kan.compose_equal (box_substitute comparison valid capMatches sidesMatch site) _ _)

theorem compose_substitute_recovered (valid : Valid faces cap sides) :
    let currentCap := Section.recover (endpointComparison comparison false) (cap.along change)
    let currentSides := fun (i : Fin n) => Section.recover (sideComparison comparison (faces i))
      ((sides i).along (liftDimension ((faces i).face.contextMap change)))
    let ready := valid_substitute comparison (currentCap := currentCap) (currentSides := currentSides) valid
      (Section.recover_compares _ cap) (fun i => Section.recover_compares _ (sides i))
    Section.Compares (endpointComparison comparison true) (compose valid) (compose ready) :=
  compose_substitute comparison valid (Section.recover_compares _ cap) (fun i => Section.recover_compares _ (sides i))

theorem fill_substitute_value (valid : Valid faces cap sides)
    (capMatches : Section.Compares (endpointComparison comparison false) cap currentCap)
    (sidesMatch : ∀ i : Fin n, Section.Compares (sideComparison comparison (faces i)) (sides i) (currentSides i))
    (site : new.At d) :
    comparison.map.value.apply ((fill (valid_substitute comparison valid capMatches sidesMatch)).member.apply site).2.value =
      ((fill valid).member.apply (change.apply site)).2.value := by
  let ready := valid_substitute comparison valid capMatches sidesMatch
  exact (FamilyMap.Preserves.filling comparison.map comparison.preserves
    (fun k => Extent.newest_allowed k false) (box ready site) (boxAllowed ready site)).trans
    (ambient.kan.cchmFilling.fill_equal (box_substitute comparison valid capMatches sidesMatch site)
      _ (boxAllowed valid (change.apply site)))

end Mixed


namespace NatRegression

open PresheafNat (terminal fibrantNat)

private abbrev scope := Telescope.empty terminal
def ambient : Ambient terminal := fibrantNat.reindex (forgetDimension terminal)
private def faces : Fin 1 → Exterior terminal := fun _ => Exterior.scoped scope .top

private def origin : (faces 0).face.context.At 0 :=
  ⟨(), by cbv⟩

private def readCap {d : Nat} (cap : Section (ambient.reindex (endpointSite terminal false)))
    (site : terminal.At d) : Nat :=
  ((capMember false cap).apply site).2

private def readSide {d : Nat} (sides : Sides faces ambient) (site : (faces 0).face.context.At d) : Nat :=
  (sideLine (faces 0) (sides 0) site).2

private theorem cap_at_origin {d : Nat} (cap : Section (ambient.reindex (endpointSite terminal false)))
    (site : terminal.At d) : readCap cap site = readCap (d := 0) cap () :=
  congrArg (fun (value : ambient.family.total.At 0) => value.2)
    ((capMember false cap).natural site (fun _ => .bottom))

private theorem side_at_origin {d : Nat} (sides : Sides faces ambient) (site : (faces 0).face.context.At d) :
    readSide sides site = readSide sides origin := by
  let probe : CubeSub d 0 := fun _ => .bottom
  have value := congrArg (fun (item : ambient.family.total.At 1) => item.2)
    (sideLine_restrict (faces 0) (sides 0) site probe)
  have equals : (faces 0).face.context.restrict site probe = origin := Subtype.ext rfl
  exact value.trans (congrArg (readSide sides) equals)

def checker : BoundaryCheck faces ambient where
  test cap sides := decide (readSide sides origin = readCap (d := 0) cap ())
  exact cap sides := by
    rw [decide_eq_true_eq]
    constructor
    · intro same
      constructor
      · intro d count site
        have only : count = 0 := Subsingleton.elim _ _
        subst count
        have onBase : ambient.family.projection.apply
            (ambient.family.total.restrict (sideLine (faces 0) (sides 0) site) (CubeSub.close false)) =
            ((capMember false cap).apply site.val).1 := by
          exact (ambient.family.projection.natural _ (CubeSub.close false)).symm.trans
            ((congrArg (fun point => (intervalProduct terminal).restrict point (CubeSub.close false))
              (sideLine_parameter (faces 0) (sides 0) site)).trans (capMember_parameter false cap site.val).symm)
        apply Sigma.ext onBase
        exact heq_of_eq ((side_at_origin sides site).trans (same.trans (cap_at_origin cap site.val).symm))
      · intro d left right point onLeft onRight
        have sameIndex : left = right := Subsingleton.elim _ _
        subst right
        rfl
    · intro valid
      exact congrArg (fun (value : ambient.family.total.At 0) => value.2) (valid.lower 0 origin)

def cap (label : Nat) : Section (ambient.reindex (endpointSite terminal false)) :=
  ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def side (label : Nat) : Sides faces ambient :=
  fun _ => ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def sample (lower wall : Nat) : Option (Nat × Nat) :=
  if ready : checker.test (cap lower) (side wall) = true then
    let checked := (checker.exact _ _).mp ready
    let atUpper := (capMember true (compose checked)).apply (d := 0) ()
    let whole := ((fill checked).member.apply (d := 0) ()).2.value
    some (atUpper.2, whole.2)
  else none

#guard sample 7 7 == some (7, 7)
#guard sample 7 3 == none

end NatRegression

end NatCubical.Glue.Sections.ReflectedTelescope.DependentKan
