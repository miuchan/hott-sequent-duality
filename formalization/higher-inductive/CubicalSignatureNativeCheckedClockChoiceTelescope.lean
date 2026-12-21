import CubicalSignatureNativeCheckedClockChoiceComposition
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceTelescope

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeThinIndexClockSections (signedBase signedMap signed_base_read)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePiClockComparison (clocked evaluate GraphArguments SignedChoiceAgreement)
open SignatureNativePiClockReindex (originalClock cartesianFourth)
open SignatureNativeCheckedClockChoiceReindex (requests reindexedOrdinary reindexedClockChoice reindexedSigned
  reindexedGraph reindexedSignedAgreement)
open SignatureNativeCheckedClockChoiceComposition (Chart compare compareLift compare_choose compare_member)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open DependentProduct (ArgumentSection matchingArgument)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixProductBinderSections (positiveSite)

universe u x y
noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- The three original sorts of matching request. -/
inductive Kind
  | ordinary
  | signed (side : Bool)
  | clock

namespace Kind

variable (kind : Kind) {S D : Shape P} {X Y : C.Obj} (f : C.Hom X Y)

def parameter (S : Shape P) : Kind → Context.{u}
  | .ordinary => S.space X
  | .signed _ => S.space (P f).apex
  | .clock => Cylinder (S.space (P f).apex)

def parameterMap (site : Morphism S D) : (kind : Kind) → Map (parameter f S kind) (parameter f D kind)
  | .ordinary => site.map X
  | .signed _ => site.map (P f).apex
  | .clock => cylinderMap (site.map (P f).apex)

def base (S : Shape P) : (kind : Kind) → Map (parameter f S kind) (S.space Y)
  | .ordinary => S.change f
  | .signed side => signedBase (S := S) f side
  | .clock => evaluate (S.motion f)

def presented (entry : Endpoint S) : (kind : Kind) → Fibrant.{u+1,u} (parameter f S kind)
  | .ordinary => entry.family X
  | .signed _ => entry.family (P f).apex
  | .clock => clocked (entry.family (P f).apex)

def matching (entry : Endpoint S) (motion : Motions entry) : (kind : Kind) →
    FamilyMap (presented f entry kind).family.projection (entry.family Y).family.projection (base f S kind)
  | .ordinary => entry.change f
  | .signed side => signedMap entry f side
  | .clock => originalClock entry motion f

abbrev Request (entry : Endpoint S) := (entry.family Y).family.projection.pullback (base f S kind)

/-- An individual opening uses the previously checked original
    ordinary, signed or whole-clock Cartesian square. -/
def chart (entry : Endpoint D) (motion : Motions entry) (site : Morphism S D) : (kind : Kind) →
    Chart (matchingArgument (matching f (reindex entry site) (reindexMotions entry site motion) kind))
      (matchingArgument (matching f entry motion kind))
  | .ordinary => SignatureNativeCheckedClockChoiceComposition.ordinary entry site f
  | .signed side => SignatureNativeCheckedClockChoiceComposition.signed entry site f side
  | .clock => SignatureNativeCheckedClockChoiceComposition.clock entry site f motion

def transport (entry : Endpoint D) (motion : Motions entry) (site : Morphism S D) :
    (kind : Kind) → ArgumentSection (matching f entry motion kind) →
      ArgumentSection (matching f (reindex entry site) (reindexMotions entry site motion) kind)
  | .ordinary, old => reindexedOrdinary entry site f old
  | .signed side, old => reindexedSigned entry site f side old
  | .clock, old => reindexedClockChoice entry motion site f old

theorem transport_selects (entry : Endpoint D) (motion : Motions entry) (site : Morphism S D)
    (old : ArgumentSection (matching f entry motion kind)) :
    (transport f entry motion site kind old).choose =
      (chart f entry motion site kind).choose old.choose old.reads := by
  cases kind <;> rfl

theorem chart_request (entry : Endpoint D) (motion : Motions entry) (site : Morphism S D)
    {d : Nat} (point : (Request kind f (reindex entry site)).At d) :
    ((chart f entry motion site kind).request.apply point).val =
      ((parameterMap f site kind).apply point.val.1, (includeFamily entry site Y).value.apply point.val.2) := by
  cases kind <;> rfl

theorem parameter_id {d : Nat} (point : (parameter f S kind).At d) :
    (parameterMap f (Morphism.id S) kind).apply point = point := by
  cases kind <;> rfl

theorem parameter_comp {T : Shape P} (first : Morphism S D) (next : Morphism D T)
    {d : Nat} (point : (parameter f S kind).At d) :
    (parameterMap f (first.thenMap next) kind).apply point =
      (parameterMap f next kind).apply ((parameterMap f first kind).apply point) := by
  cases kind <;> rfl

end Kind

/-- A finite sequence of real positive-code checks. The final site
    of a step is the lexical scope where the next code is checked. -/
inductive Telescope (host : Host.{u}) {scope : Scope.{u}} (start : Site P scope) :
    {localScope : Scope.{u}} → Site P localScope → Type _ where
  | nil : Telescope host start start
  | snoc {localScope : Scope.{u}} {site : Site P localScope} {written : RawTerm}
      (previous : Telescope host start site) (checked : CodeRead host site written) :
      Telescope host start (positiveSite checked)


section Comparing

variable {S A T D U H V K : Context.{u}} {p : Map S A} {q : Map T D} {r : Map U H} {w : Map V K}
  (first : Chart p w) (middle : Chart q w) (last : Chart r w)
  (before : Map A D) (after : Map D H)
  (firstRead : first.request = before.thenMap middle.request)
  (nextRead : middle.request = after.thenMap last.request)

include firstRead nextRead in
private theorem composite_request : first.request = (before.thenMap after).thenMap last.request :=
  firstRead.trans (congrArg before.thenMap nextRead)

/-- Normalizing through an intermediate original matching presentation
    induces the very same map as normalizing directly. -/
theorem compare_composes :
    (compare first middle before firstRead).value.thenMap (compare middle last after nextRead).value =
      (compare first last (before.thenMap after) (composite_request first middle last before after firstRead nextRead)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let firstStage := compare first middle before firstRead
  let nextStage := compare middle last after nextRead
  let direct := compare first last (before.thenMap after) (composite_request first middle last before after firstRead nextRead)
  apply last.lift.ext
  · exact (nextStage.over _).trans ((congrArg after.apply (firstStage.over point)).trans (direct.over point).symm)
  · exact (congrArg (fun map => map.apply (firstStage.value.apply point))
      (compare_member middle last after nextRead)).trans
      ((congrArg (fun map => map.apply point) (compare_member first middle before firstRead)).trans
        (congrArg (fun map => map.apply point)
          (compare_member first last (before.thenMap after)
            (composite_request first middle last before after firstRead nextRead))).symm)

end Comparing

namespace Telescope

variable {host : Host.{u}} {scope localScope : Scope.{u}} {start : Site P scope}
  {site : Site P localScope} (spine : Telescope host start site)

/-- The actual earlier-site projection of the last written binder. -/
abbrev drop {a : Scope.{u}} {j : Site P a} {written : RawTerm} (checked : CodeRead host j written) :
    Morphism (positiveSite checked).input j.input :=
  j.selectedOld checked.index

def projection : {endScope : Scope.{u}} → {finish : Site P endScope} →
    Telescope host start finish → Morphism finish.input start.input
  | _, _, .nil => Morphism.id start.input
  | _, _, .snoc previous checked => (drop checked).thenMap (projection previous)


/-- Concatenate checked spines at their actual middle lexical site. -/
def append : {endScope : Scope.{u}} → {finish : Site P endScope} →
    Telescope host site finish → Telescope host start finish
  | _, _, .nil => spine
  | _, _, .snoc tail checked => .snoc (append tail) checked

/-- The composite of the actual earlier-site projections is
    independent of how the checked sequence is split. -/
theorem projection_append {endScope : Scope.{u}} {finish : Site P endScope}
    (tail : Telescope host site finish) :
    (append spine tail).projection = tail.projection.thenMap spine.projection := by
  induction tail with
  | nil =>
    apply Morphism.ext
    funext Z
    exact Map.equal_of_apply_eq fun _ => rfl
  | @snoc priorScope prior written remaining checked induction =>
    exact congrArg (drop checked).thenMap induction

variable (entry : Endpoint start.input)

def endpoint : {endScope : Scope.{u}} → {finish : Site P endScope} →
    Telescope host start finish → Endpoint finish.input
  | _, _, .nil => entry
  | _, _, .snoc previous checked => reindex (endpoint previous) (drop checked)


/-- The chosen displayed family and its chosen Kan operation agree
    literally with reindexing along the composite lexical projection. -/
theorem family_compose (Z : C.Obj) :
    (endpoint entry spine).family Z = (reindex entry spine.projection).family Z := by
  induction spine with
  | nil => exact (entry.family Z).reindex_identity.symm
  | @snoc priorScope prior written previous checked induction =>
    exact (congrArg (fun family => family.reindex ((drop checked).map Z)) induction).trans
      ((entry.family Z).reindex_compose (previous.projection.map Z) ((drop checked).map Z))

variable (motion : Motions entry)

def motions : {endScope : Scope.{u}} → {finish : Site P endScope} →
    (steps : Telescope host start finish) → Motions (endpoint entry steps)
  | _, _, .nil => motion
  | _, _, .snoc previous checked => reindexMotions (endpoint entry previous) (drop checked) (motions previous)

def retain (Z : C.Obj) : {endScope : Scope.{u}} → {finish : Site P endScope} →
    (steps : Telescope host start finish) →
    FamilyMap ((endpoint entry steps).family Z).family.projection
      (entry.family Z).family.projection ((projection steps).map Z)
  | _, _, .nil => FamilyMap.identityFamily _
  | _, _, .snoc previous checked =>
    (includeFamily (endpoint entry previous) (drop checked) Z).thenFamily (retain Z previous)

def retainLift (Z : C.Obj) : {endScope : Scope.{u}} → {finish : Site P endScope} →
    (steps : Telescope host start finish) → (retain entry Z steps).Lift
  | _, _, .nil =>
    FamilyMap.identityLift _
  | _, _, .snoc previous checked =>
    ((endpoint entry previous).family Z).family.reindexLift ((drop checked).map Z) |>.thenLift (retainLift Z previous)

variable {X Y : C.Obj} (f : C.Hom X Y) (kind : Kind)

private abbrev stepMap := Kind.matching f (endpoint entry spine) (motions entry motion spine) kind
private abbrev oldMap := Kind.matching f entry motion kind

/-- The iterated original matching problem is Cartesian over the
    original request, regardless of the length of the checked spine. -/
def accumulated : {endScope : Scope.{u}} → {finish : Site P endScope} →
    (steps : Telescope host start finish) →
    Chart (matchingArgument (stepMap steps entry motion f kind)) (matchingArgument (oldMap entry motion f kind))
  | _, _, .nil =>
    ⟨Map.identityMap _, FamilyMap.identityFamily _, FamilyMap.identityLift _⟩
  | _, _, .snoc previous checked =>
    (Kind.chart f (endpoint entry previous) (motions entry motion previous) (drop checked) kind).compose
      (accumulated previous)

/-- Names the iterated displayed family in the literal direct display
    without losing any retained parameter or original member. -/
def normalize (Z : C.Obj) :
    FamilyMap ((endpoint entry spine).family Z).family.projection
      ((reindex entry spine.projection).family Z).family.projection (Map.identityMap (site.input.space Z)) where
  value := liftMap ((entry.family Z).family.reindexLift (spine.projection.map Z))
    ((endpoint entry spine).family Z).family.projection (retain entry Z spine).value (retain entry Z spine).over
  over point := ((entry.family Z).family.reindexLift (spine.projection.map Z)).lift_parameter _ _ ((retain entry Z spine).over point)

theorem normalize_retains (Z : C.Obj) :
    (normalize spine entry Z).value.thenMap (includeFamily entry spine.projection Z).value = (retain entry Z spine).value :=
  Map.equal_of_apply_eq fun point =>
    ((entry.family Z).family.reindexLift (spine.projection.map Z)).lift_value _ _ ((retain entry Z spine).over point)

/-- The canonical normalizing map compares actual Cartesian
    inclusions of the same original displayed family. -/
def normalizeLift (Z : C.Obj) : (normalize spine entry Z).Lift :=
  cartesianFourth (FamilyMap.identityFamily _) (retain entry Z spine)
    (includeFamily entry spine.projection Z) (normalize spine entry Z)
    rfl (normalize_retains spine entry Z).symm (FamilyMap.identityLift _) (retainLift entry Z spine)
    ((entry.family Z).family.reindexLift (spine.projection.map Z))

/-- The exact original request after all checked openings. -/
theorem accumulated_request {d : Nat} (point : (Kind.Request kind f (endpoint entry spine)).At d) :
    ((accumulated entry motion f kind spine).request.apply point).val =
      ((Kind.parameterMap f spine.projection kind).apply point.val.1, (retain entry Y spine).value.apply point.val.2) := by
  induction spine with
  | nil => exact Prod.ext (Kind.parameter_id kind f point.val.1).symm rfl
  | @snoc priorScope prior written previous checked induction =>
    let next := Kind.chart f (endpoint entry previous) (motions entry motion previous) (drop checked) kind
    have coordinates := Kind.chart_request kind f (endpoint entry previous) (motions entry motion previous) (drop checked) point
    change ((accumulated entry motion f kind previous).request.apply (next.request.apply point)).val = _
    exact (induction (next.request.apply point)).trans (Prod.ext
      ((congrArg (Kind.parameterMap f previous.projection kind).apply (congrArg Prod.fst coordinates)).trans
        (Kind.parameter_comp kind f (drop checked) previous.projection point.val.1).symm)
      (congrArg (retain entry Y previous).value.apply (congrArg Prod.snd coordinates)))


/-- Exact transport on the last request's actual parameter and target
    argument. The parameter still contains the original clock when
    the matching problem is the whole-clock problem. -/
def normalizeRequests :
    Map (Kind.Request kind f (endpoint entry spine))
      (Kind.Request kind f (reindex entry spine.projection)) :=
  requests (sourceBase := Map.identityMap _) (normalize spine entry Y) (Map.equal_of_apply_eq fun _ => rfl)

def directChart :=
  Kind.chart f entry motion spine.projection kind

theorem original_request :
    (accumulated entry motion f kind spine).request =
      (normalizeRequests spine entry f kind).thenMap (directChart spine entry motion f kind).request := by
  apply Map.equal_of_apply_eq
  intro d point
  let normalized := (normalizeRequests spine entry f kind).apply point
  have projected := Kind.chart_request kind f entry motion spine.projection normalized
  apply Subtype.ext
  calc
    _ = ((Kind.parameterMap f spine.projection kind).apply point.val.1, (retain entry Y spine).value.apply point.val.2) :=
      accumulated_request spine entry motion f kind point
    _ = ((Kind.parameterMap f spine.projection kind).apply normalized.val.1,
        (includeFamily entry spine.projection Y).value.apply normalized.val.2) :=
      Prod.ext rfl (congrArg (fun map => map.apply point.val.2) (normalize_retains spine entry Y)).symm
    _ = _ := projected.symm

/-- Direct and iterated matching problems are related by a Cartesian
    map, retaining the old request on the chosen composite projection. -/
def comparison :=
  compare (accumulated entry motion f kind spine) (directChart spine entry motion f kind)
    (normalizeRequests spine entry f kind) (original_request spine entry motion f kind)

def comparisonLift : (comparison spine entry motion f kind).Lift :=
  compareLift (accumulated entry motion f kind spine) (directChart spine entry motion f kind)
    (normalizeRequests spine entry f kind) (original_request spine entry motion f kind)

theorem original_member :
    (comparison spine entry motion f kind).value.thenMap (directChart spine entry motion f kind).member.value =
      (accumulated entry motion f kind spine).member.value :=
  compare_member (accumulated entry motion f kind spine) (directChart spine entry motion f kind)
    (normalizeRequests spine entry f kind) (original_request spine entry motion f kind)

variable (ambient : ArgumentSection (oldMap entry motion f kind))

/-- Actually choose the earlier matching section at each checked
    positive opening in turn. -/
def iterated : {endScope : Scope.{u}} → {finish : Site P endScope} →
    (steps : Telescope host start finish) → ArgumentSection (stepMap steps entry motion f kind)
  | _, _, .nil => ambient
  | _, _, .snoc previous checked =>
    Kind.transport f (endpoint entry previous) (motions entry motion previous) (drop checked) kind (iterated previous)

private theorem sections_eq
    {A D S T : Context.{u}} {a : Map S A} {b : Map T D} {over : Map A D} {map : FamilyMap a b over}
    {first next : ArgumentSection map} (same : first.choose = next.choose) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem iterated_selects :
    (iterated entry motion f kind ambient spine).choose =
      (accumulated entry motion f kind spine).choose ambient.choose ambient.reads := by
  induction spine with
  | nil =>
    exact Map.equal_of_apply_eq fun _ => rfl
  | @snoc priorScope prior written previous checked induction =>
    let previousChoice := iterated entry motion f kind ambient previous
    let previousChart := accumulated entry motion f kind previous
    let newest := Kind.chart f (endpoint entry previous) (motions entry motion previous) (drop checked) kind
    have newestRead := Kind.transport_selects kind f (endpoint entry previous) (motions entry motion previous)
      (drop checked) previousChoice
    have named : previousChoice = ⟨previousChart.choose ambient.choose ambient.reads,
        previousChart.choose_request ambient.choose ambient.reads⟩ :=
      sections_eq induction
    change (Kind.transport f (endpoint entry previous) (motions entry motion previous) (drop checked) kind
      previousChoice).choose = (newest.compose previousChart).choose ambient.choose ambient.reads
    exact newestRead.trans ((congrArg (fun choice : ArgumentSection (stepMap previous entry motion f kind) =>
      newest.choose choice.choose choice.reads) named).trans (newest.choose_then previousChart ambient.choose ambient.reads).symm)

/-- At any finite sequence of actually checked positive binders, the
    iterated selected ordinary, signed or whole-clock member agrees
    exactly with the direct selected member in its original request. -/
theorem transport_composes :
    (iterated entry motion f kind ambient spine).choose.thenMap (comparison spine entry motion f kind).value =
      (normalizeRequests spine entry f kind).thenMap
        (Kind.transport f entry motion spine.projection kind ambient).choose := by
  rw [iterated_selects, Kind.transport_selects]
  exact compare_choose (accumulated entry motion f kind spine) (directChart spine entry motion f kind)
    (normalizeRequests spine entry f kind) (original_request spine entry motion f kind) ambient.choose ambient.reads

section Prescribed

variable (ordinary : ArgumentSection (entry.change f)) (whole : ArgumentSection (originalClock entry motion f))

/-- Exact stationary-graph agreement propagates through the actual
    dependent telescope with no additional graph prescription. -/
theorem graph_iterates
    (graph : GraphArguments (start.input.motion f) (motion.value f) (motion.projects f)
      (entry.change (P f).graph) (entry.change f) whole ordinary) :
    GraphArguments (site.input.motion f) ((motions entry motion spine).value f) ((motions entry motion spine).projects f)
      ((endpoint entry spine).change (P f).graph) ((endpoint entry spine).change f)
      (iterated entry motion f .clock whole spine) (iterated entry motion f .ordinary ordinary spine) := by
  induction spine with
  | nil => exact graph
  | @snoc priorScope prior written previous checked induction =>
    exact reindexedGraph (endpoint entry previous) (motions entry motion previous) (drop checked) f
      (iterated entry motion f .ordinary ordinary previous) (iterated entry motion f .clock whole previous) induction

/-- The originally prescribed agreement at either signed face
    propagates through every actually checked positive binding. -/
theorem signed_iterates (side : Bool) (signed : ArgumentSection (signedMap entry f side))
    (agrees : SignedChoiceAgreement (start.input.motion f) (motion.value f) (motion.projects f)
      side (signedMap entry f side) (signed_base_read (S := start.input) f side) whole signed) :
    SignedChoiceAgreement (site.input.motion f) ((motions entry motion spine).value f) ((motions entry motion spine).projects f)
      side (signedMap (endpoint entry spine) f side) (signed_base_read (S := site.input) f side)
      (iterated entry motion f .clock whole spine) (iterated entry motion f (.signed side) signed spine) := by
  induction spine with
  | nil => exact agrees
  | @snoc priorScope prior written previous checked induction =>
    exact reindexedSignedAgreement (endpoint entry previous) (motions entry motion previous) (drop checked) f
      (iterated entry motion f .clock whole previous) side (iterated entry motion f (.signed side) signed previous) induction

end Prescribed

end Telescope

end
end NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceTelescope
