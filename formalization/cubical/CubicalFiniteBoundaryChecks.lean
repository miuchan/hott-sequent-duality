import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub)
open DependentPaths (Ambient endpointSite)
open Russell.UATransport (intervalProduct)
open DependentPiSigma (Section)

namespace FiniteGenerators

variable {context target : Presheaf.{0}}

/-- The validity of an equation between natural maps is determined
by their actual values on the given generators. -/
theorem maps_eq_iff (generators : FiniteGenerators context) (first next : Map context target) :
    first = next ↔ ∀ site ∈ generators.sites, first.apply site.2 = next.apply site.2 := by
  constructor
  · rintro rfl _ _
    rfl
  · intro agrees
    apply Map.equal_of_apply_eq
    intro _ cube
    obtain ⟨origin, listed, probe, reads⟩ := generators.covers cube
    have restricted := congrArg (fun value => target.restrict value probe) (agrees origin listed)
    rw [first.natural, next.natural, reads] at restricted
    exact restricted

/-- A nonempty generated context always has a zero-dimensional
point, whether or not any generator is already zero-dimensional. -/
def pointTest (generators : FiniteGenerators context) : Decidable (Nonempty (context.At 0)) :=
  match listed : generators.sites with
  | [] => .isFalse (fun ⟨cube⟩ => by
      obtain ⟨_, atSite, _, _⟩ := generators.covers cube
      rw [listed] at atSite
      exact List.not_mem_nil atSite)
  | root :: _ => .isTrue ⟨context.restrict root.2 (fun _ => .bottom)⟩

/-- Extend the generated context by a displayed family with a
finite collection of actual sections covering its fibres. Evaluate
each section only at the old generators. -/
def term (generators : FiniteGenerators context)
    {domain : ScheduledRussellProducts.Small context} (sections : List (Section domain))
    (fibreCover : ∀ {d} (cube : domain.family.total.At d),
      ∃ term ∈ sections, term.member.apply cube.1 = cube) : FiniteGenerators domain.family.total where
  sites := generators.sites.flatMap fun origin =>
    sections.map fun term => ⟨origin.1, term.member.apply origin.2⟩
  covers cube := by
    obtain ⟨origin, rootListed, probe, base⟩ := generators.covers cube.1
    obtain ⟨term, termListed, point⟩ := fibreCover cube
    refine ⟨⟨origin.1, term.member.apply origin.2⟩, ?_, probe, ?_⟩
    · exact List.mem_flatMap.mpr ⟨origin, rootListed, List.mem_map.mpr ⟨term, termListed, rfl⟩⟩
    · exact (term.member.natural origin.2 probe).trans
        ((congrArg (term.member.apply (d := _)) base).trans point)

/-- Local finite generation suffices for a dependent extension.
A generator of the base names a representable chart. The actual
chart generators can have different dimensions and their fibre
points need not extend to sections on the whole base. -/
def termFromCharts (generators : FiniteGenerators context)
    {domain : ScheduledRussellProducts.Small context}
    (charts : ∀ root, root ∈ generators.sites →
      FiniteGenerators (domain.reindex (nameMap root.2)).family.total) :
    FiniteGenerators domain.family.total where
  sites := generators.sites.attach.flatMap fun root =>
    (charts root.val root.property).sites.map fun atChart =>
      ⟨atChart.1, (domain.family.reindexFamilyMap (nameMap root.val.2)).value.apply atChart.2⟩
  covers cube := by
    obtain ⟨root, listed, probe, reads⟩ := generators.covers cube.1
    let coordinate : (Sections.representable root.1).At _ := Quot.mk _ probe
    let projection := (domain.family.reindexFamilyMap (nameMap root.2)).value
    have base : (nameMap root.2).apply coordinate = cube.1 := reads
    let lift : (domain.reindex (nameMap root.2)).family.total.At _ :=
      ⟨coordinate, cast (congrArg (fun site => domain.family.fibre site) base.symm) cube.2⟩
    have image : projection.apply lift = cube :=
      Sigma.ext base (cast_heq _ _)
    obtain ⟨chartSite, chartListed, localProbe, localRead⟩ := (charts root listed).covers lift
    refine ⟨⟨chartSite.1, projection.apply chartSite.2⟩,
      List.mem_flatMap.mpr ⟨⟨root, listed⟩, List.mem_attach _ _, List.mem_map.mpr ⟨chartSite, chartListed, rfl⟩⟩,
      localProbe, ?_⟩
    exact (projection.natural chartSite.2 localProbe).trans
      ((congrArg (projection.apply (d := _)) localRead).trans image)

end FiniteGenerators

/-- The projection comparison is already supplied by typing, so
the executable test compares only the two dependent fibre values. -/
structure FibreComparison {context : Presheaf.{0}} (family : ScheduledRussellProducts.Small context) where
  decideFibre : ∀ {d} (site : context.At d),
    DecidableEq (family.family.fibre site)

def FibreComparison.decideTotal {context : Presheaf.{0}} {family : ScheduledRussellProducts.Small context}
    (comparison : FibreComparison family) {d : Nat}
    (first next : family.family.total.At d)
    (same : family.family.projection.apply first = family.family.projection.apply next) : Decidable (first = next) := by
  rcases first with ⟨site, value⟩
  rcases next with ⟨there, after⟩
  change site = there at same
  subst there
  letI := comparison.decideFibre site
  apply decidable_of_iff (value = after)
  exact ⟨congrArg (Sigma.mk site), fun equal => eq_of_heq ((Sigma.mk.injEq ..).mp equal).2⟩

namespace DependentKan

variable {context : Presheaf.{0}} {ambient : Ambient context} {n : Nat}

/-- Intersect presented faces without choosing any new generators
or testing arbitrary points for the existence of an overlap. -/
def Exterior.intersect (left right : Exterior context) : Exterior context where
  face := ⟨fun site => left.face.holds site ∧ right.face.holds site,
    fun active sub => ⟨left.face.stable active.1 sub, right.face.stable active.2 sub⟩⟩
  test := ⟨fun site => left.test.exposed site && right.test.exposed site, by
    intro _ site
    rw [Bool.and_eq_true, left.test.exposed_iff, right.test.exposed_iff]⟩
  presented site := by
    obtain ⟨leftCode, leftReady⟩ := left.presented site
    obtain ⟨rightCode, rightReady⟩ := right.presented site
    refine ⟨.meet leftCode rightCode, ?_⟩
    change (Extent.atParameter left.face site).intersection (Extent.atParameter right.face site) =
      Extent.formula (.meet leftCode rightCode)
    rw [leftReady, rightReady, Extent.formula_intersection]

private def lowerPoint (guard : Exterior context) (wall : Section (ambient.reindex guard.includeInterval))
    {d : Nat} (site : guard.face.context.At d) :=
  ambient.family.total.restrict (sideLine guard wall site) (CubeSub.close false)

private theorem lowerPoint_natural (guard : Exterior context) (wall : Section (ambient.reindex guard.includeInterval))
    (site : guard.face.context.At d) (sub : CubeSub d e) :
    ambient.family.total.restrict (lowerPoint guard wall site) sub =
      lowerPoint guard wall (guard.face.context.restrict site sub) := by
  unfold lowerPoint
  rw [ambient.family.total.compose, ← CubeSub.lift_close, ← ambient.family.total.compose,
    sideLine_restrict (ambient := ambient)]

private theorem lowerPoint_same_base (guard : Exterior context)
    (wall : Section (ambient.reindex guard.includeInterval))
    (cap : Section (ambient.reindex (endpointSite context false)))
    (site : guard.face.context.At d) :
    ambient.family.projection.apply (lowerPoint guard wall site) =
      ambient.family.projection.apply ((capMember false cap).apply site.val) := by
  unfold lowerPoint
  rw [← ambient.family.projection.natural, sideLine_parameter, capMember_parameter]

private theorem lower_of_generators {faces : Fin n → Exterior context}
    {cap : Section (ambient.reindex (endpointSite context false))} {sides : Sides faces ambient}
    (generators : FiniteGenerators context)
    (tested : ∀ index, ∀ site ∈ (generators.face (faces index)).sites,
      lowerPoint (faces index) (sides index) site.2 = (capMember false cap).apply site.2.val)
    (index : Fin n) (site : (faces index).face.context.At d) :
    lowerPoint (faces index) (sides index) site = (capMember false cap).apply site.val := by
  obtain ⟨origin, listed, probe, agrees⟩ := (generators.face (faces index)).covers site
  have evidence := congrArg (fun actual => ambient.family.total.restrict actual probe) (tested index origin listed)
  rw [lowerPoint_natural, (capMember false cap).natural, agrees] at evidence
  exact evidence.trans (congrArg (capMember false cap).apply (congrArg Subtype.val agrees))

private theorem overlap_of_generators {faces : Fin n → Exterior context} {sides : Sides faces ambient}
    (generators : FiniteGenerators context)
    (tested : ∀ left right, ∀ site ∈ (generators.face ((faces left).intersect (faces right))).sites,
      sideLine (faces left) (sides left) ⟨site.2.val, site.2.property.1⟩ =
        sideLine (faces right) (sides right) ⟨site.2.val, site.2.property.2⟩)
    (left right : Fin n) (site : context.At d)
    (onLeft : (faces left).face.holds site) (onRight : (faces right).face.holds site) :
    sideLine (faces left) (sides left) ⟨site, onLeft⟩ = sideLine (faces right) (sides right) ⟨site, onRight⟩ := by
  let overlap := (faces left).intersect (faces right)
  obtain ⟨origin, listed, probe, agrees⟩ := (generators.face overlap).covers ⟨site, onLeft, onRight⟩
  have sameBase : context.restrict origin.2.val probe = site := congrArg Subtype.val agrees
  have evidence := congrArg (fun actual => ambient.family.total.restrict actual probe.lift)
    (tested left right origin listed)
  let leftOrigin : (faces left).face.context.At origin.1 := ⟨origin.2.val, origin.2.property.1⟩
  let rightOrigin : (faces right).face.context.At origin.1 := ⟨origin.2.val, origin.2.property.2⟩
  have transported := (sideLine_restrict (ambient := ambient) (faces left) (sides left) leftOrigin probe).symm.trans
    (evidence.trans (sideLine_restrict (ambient := ambient) (faces right) (sides right) rightOrigin probe))
  calc
    _ = sideLine (faces left) (sides left)
          ((faces left).face.context.restrict ⟨origin.2.val, origin.2.property.1⟩ probe) :=
      congrArg (sideLine (faces left) (sides left)) (Subtype.ext sameBase.symm)
    _ = sideLine (faces right) (sides right)
          ((faces right).face.context.restrict ⟨origin.2.val, origin.2.property.2⟩ probe) := transported
    _ = sideLine (faces right) (sides right) ⟨site, onRight⟩ :=
      congrArg (sideLine (faces right) (sides right)) (Subtype.ext sameBase)

private def compareLower (comparison : FibreComparison ambient) {d : Nat} (guard : Exterior context) (wall : Section (ambient.reindex guard.includeInterval))
      (cap : Section (ambient.reindex (endpointSite context false))) (site : guard.face.context.At d) : Bool :=
    @decide _ (comparison.decideTotal _ _ (lowerPoint_same_base guard wall cap site))
private def compareOverlap (comparison : FibreComparison ambient) {d : Nat} (first next : Exterior context)
      (left : Section (ambient.reindex first.includeInterval)) (right : Section (ambient.reindex next.includeInterval))
      (site : (first.intersect next).face.context.At d) : Bool :=
    let equal := (sideLine_parameter first left ⟨site.val, site.property.1⟩).trans
      (sideLine_parameter next right ⟨site.val, site.property.2⟩).symm
    @decide _ (comparison.decideTotal _ _ equal)

/-- Check every lower restriction and whole-line overlap on the
canonical restricted generators. Neither face equations nor
boundary equality need an independent oracle. -/
def finiteBoundaryCheck (generators : FiniteGenerators context)
    (comparison : FibreComparison ambient) (faces : Fin n → Exterior context) :
    BoundaryCheck faces ambient where
  test cap sides :=
    let lower := (List.finRange n).all fun i =>
      (generators.face (faces i)).sites.all fun site =>
        compareLower comparison (faces i) (sides i) cap site.2
    let overlap := (List.finRange n).all fun left => (List.finRange n).all fun right =>
      (generators.face ((faces left).intersect (faces right))).sites.all fun site =>
        compareOverlap comparison (faces left) (faces right) (sides left) (sides right) site.2
    lower && overlap
  exact cap sides := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      compareLower, compareOverlap, decide_eq_true_eq]
    constructor
    · rintro ⟨lower, overlap⟩
      exact ⟨lower_of_generators generators lower, overlap_of_generators generators overlap⟩
    · intro valid
      exact ⟨fun i site _ => valid.lower i site.2,
        fun left right site _ => valid.agrees left right site.2.val site.2.property.1 site.2.property.2⟩
end DependentKan

namespace DependentPaths

variable {context : Presheaf.{0}} {ambient : Ambient context}

private theorem endpointMap_injective {side : Bool}
    {first next : Section (ambient.reindex (endpointSite context side))}
    (images : DependentKan.capMember side first = DependentKan.capMember side next) :
    first.member = next.member := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (ambient.family.reindexLift (endpointSite context side)).ext
  · exact (first.indexed point).trans (next.indexed point).symm
  · exact congrArg (fun image : Map context ambient.family.total => image.apply (d := d) point) images

private theorem endpoints_at_generators (generators : FiniteGenerators context)
    (body : Section ambient) (ends : Endpoints ambient) :
    BoundaryMatches body ends ↔ ∀ side, ∀ site ∈ generators.sites,
      (DependentKan.capMember side (computedEndpoints body side)).apply site.2 =
        (DependentKan.capMember side (ends side)).apply site.2 := by
  constructor
  · intro exactRead side site _
    exact congrArg (fun map => (map.thenMap (ambient.family.reindexFamilyMap (endpointSite context side)).value).apply
      site.2) (exactRead side)
  · intro checks side
    exact endpointMap_injective ((generators.maps_eq_iff _ _).mpr (checks side))

private def compareEndpoint (comparison : FibreComparison ambient)
    (body : Section ambient) (ends : Endpoints ambient) (side : Bool) (site : context.At d) : Bool :=
  let equal := (DependentKan.capMember_parameter side (computedEndpoints body side) site).trans
    (DependentKan.capMember_parameter side (ends side) site).symm
  @decide _ (comparison.decideTotal _ _ equal)

/-- The declared Path checker uses the same finite comparisons
on the original context, separately for both endpoint restrictions. -/
def finiteBoundaryCheck (generators : FiniteGenerators context)
    (comparison : FibreComparison ambient) : BoundaryCheck ambient where
  test body ends := (generators.sites.all fun site => compareEndpoint comparison body ends false site.2) &&
    (generators.sites.all fun site => compareEndpoint comparison body ends true site.2)
  exact body ends := by
    rw [endpoints_at_generators generators]
    simp only [Bool.and_eq_true, List.all_eq_true, compareEndpoint, decide_eq_true_eq]
    constructor
    · rintro ⟨lower, upper⟩ side
      cases side
      · exact lower
      · exact upper
    · intro checked
      exact ⟨checked false, checked true⟩

end DependentPaths

namespace DependentGlue

variable {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context)

private def compareAt (comparison : FibreComparison input.base)
    (base : Section input.base) (part : Section input.part) (site : input.face.context.At d) : Bool :=
  let left := input.forward.apply (part.member.apply site)
  let right := base.member.apply site.val
  have aligned : input.base.family.projection.apply left = input.base.family.projection.apply right :=
    (input.over (part.member.apply site)).trans
      ((congrArg Subtype.val (part.indexed site)).trans (base.indexed site.val).symm)
  @decide _ (comparison.decideTotal left right aligned)

/-- The Glue introduction guard needs only the generator comparisons
on its presented face. The forward map and its fibre data are the
actual ones supplied by the Glue formation. -/
def finiteBoundaryCheck (generators : FiniteGenerators context)
    (comparison : FibreComparison input.base) : BoundaryCheck input where
  test base part := (generators.face ⟨input.face, input.test, input.presented⟩).sites.all fun site =>
    compareAt input comparison base part site.2
  exact base part := by
    simp only [List.all_eq_true, compareAt, decide_eq_true_eq]
    exact ((generators.face ⟨input.face, input.test, input.presented⟩).maps_eq_iff
      (part.member.thenMap input.forward) (input.includeFace.thenMap base.member)).symm

end DependentGlue

end NatCubical.Glue.Sections.ReflectedTelescope
