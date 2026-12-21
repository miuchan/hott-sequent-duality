import CubicalSignatureNativeCheckedIdentityClockChoices

namespace NatCubical.Glue.Sections.SignatureNativeMixedCheckedClockHistory

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativeCheckedOpeningCartesian (Cartesian ofArityLift pullbackProjection)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativeCheckedClockChoiceTelescope (Kind)
open SignatureNativeCheckedClockChoiceComposition (Chart compare compareLift compare_choose compare_member)
open SignatureNativeCheckedClockChoiceReindex (requests reindexedGraph reindexedSignedAgreement)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePiClockComparison (GraphArguments SignedChoiceAgreement)
open SignatureNativeThinIndexClockSections (signed_base_read signedMap)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeClockChoiceCoherence (boundaryFace space contracted)
open SignatureNativeClockGraphPrescription (cofibrations)
open SignatureNativeCheckedExternalClockChoices (boundary_iff nativeChoices nativeChoices_reads nativeUniform parameterMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open DependentProduct (ArgumentSection matchingArgument)

universe u x y
noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- One actual lexical opening. Every constructor leaves its checked
    domain and its exact successor scope in the type of the step. -/
inductive Opening (host : Host.{u}) :
    {a b : Scope.{u}} → Site P a → Site P b → Type _ where
  | positive {a : Scope.{u}} {site : Site P a} {written : RawTerm}
      (read : CodeRead host site written) : Opening host site (positiveSite read)
  | external {a : Scope.{u}} {site : Site P a} {token : Nat} {body : RawType} {formation : TypeForm a.total}
      (read : TypeDerives host a (.externalProduct token body) formation) :
      Opening host site (SignatureNativeCheckedExternalClockChoices.opened site read)
  | identity {a : Scope.{u}} {site : Site P a} {written left right : RawTerm} (read : CodeRead host site written)
      (first : SignatureNativePrefixSourceIdentity.Endpoint read left)
      (last : SignatureNativePrefixSourceIdentity.Endpoint read right) :
      Opening host site (SignatureNativeCheckedIdentityClockChoices.opened read first last)

namespace Opening

variable {host : Host.{u}}

def forget : {a b : Scope.{u}} → {first : Site P a} → {next : Site P b} →
    Opening host first next → Morphism next.input first.input
  | _, _, first, _, .positive read => first.selectedOld read.index
  | _, _, first, _, .external read => SignatureNativeCheckedExternalClockChoices.oldProfile first read
  | _, _, _, _, .identity read first last => SignatureNativeCheckedIdentityClockChoices.older read first last

variable {X Y : C.Obj} (f : C.Hom X Y)

/-- Only moving native carrier fields need an extra graph lift.
    The external domain is constant in the model direction. -/
def GraphTest : {a b : Scope.{u}} → {first : Site P a} → {next : Site P b} →
    Opening host first next → Type (u+1)
  | _, _, _, _, .positive _ => Cartesian (P f).graph (projection P)
  | _, _, _, _, .external _ => PUnit
  | _, _, _, _, .identity _ _ _ => (ambient (projection P) (P f).graph).Lift

def graphCartesian : {a b : Scope.{u}} → {first : Site P a} → {next : Site P b} →
    (step : Opening host first next) → GraphTest f step → Cartesian (P f).graph step.forget
  | _, _, _, _, .positive read, checked => pullbackProjection (P f).graph read.index (projection P) checked
  | _, _, first, _, .external read, _ => SignatureNativeCheckedExternalClockChoices.graphCartesian first read f
  | _, _, _, _, .identity read first last, checked =>
    SignatureNativeCheckedIdentityClockChoices.identityCartesian read first last (P f).graph checked

/-- A single chosen native lift supplies each relevant opening's
    receipt. This is automatic for fixed external parameters. -/
def testOfCarrier (lift : (ambient (projection P) (P f).graph).Lift) :
    {a b : Scope.{u}} → {first : Site P a} → {next : Site P b} →
    (step : Opening host first next) → GraphTest f step
  | _, _, _, _, .positive _ => ofArityLift (P f).graph (projection P) lift
  | _, _, _, _, .external _ => PUnit.unit
  | _, _, _, _, .identity _ _ _ => lift

end Opening

/-- A finite interleaving of actual positive, external Π and member
    identity openings. The domain of a later field is checked in
    the exact lexical scope left by the preceding fields. -/
inductive History (host : Host.{u}) {a : Scope.{u}} (start : Site P a) :
    {b : Scope.{u}} → Site P b → Type _ where
  | nil : History host start start
  | snoc {b c : Scope.{u}} {middle : Site P b} {finish : Site P c}
      (previous : History host start middle) (step : Opening host middle finish) : History host start finish

namespace History

variable {host : Host.{u}} {a b : Scope.{u}} {start : Site P a} {finish : Site P b}
  (history : History host start finish)

def projectionToStart : {c : Scope.{u}} → {whereAt : Site P c} →
    History host start whereAt → Morphism whereAt.input start.input
  | _, _, .nil => Morphism.id _
  | _, _, .snoc previous step => step.forget.thenMap (projectionToStart previous)

variable (entry : Endpoint start.input)

def endpoint : {c : Scope.{u}} → {whereAt : Site P c} →
    History host start whereAt → Endpoint whereAt.input
  | _, _, .nil => entry
  | _, _, .snoc previous step => reindex (endpoint previous) step.forget

variable (motion : Motions entry)

def motionOf : {c : Scope.{u}} → {whereAt : Site P c} →
    (steps : History host start whereAt) → Motions (endpoint entry steps)
  | _, _, .nil => motion
  | _, _, .snoc previous step => reindexMotions (endpoint entry previous) step.forget (motionOf previous)

def retained (Z : C.Obj) : {c : Scope.{u}} → {whereAt : Site P c} →
    (steps : History host start whereAt) →
    FamilyMap ((endpoint entry steps).family Z).family.projection (entry.family Z).family.projection
      ((projectionToStart steps).map Z)
  | _, _, .nil => FamilyMap.identityFamily _
  | _, _, .snoc previous step => (includeFamily (endpoint entry previous) step.forget Z).thenFamily (retained Z previous)

variable {X Y : C.Obj} (f : C.Hom X Y) (kind : Kind)

abbrev original := Kind.matching f entry motion kind
abbrev current := Kind.matching f (endpoint entry history) (motionOf entry motion history) kind

/-- The original matching problems along the actual mixed history
    compose by the Cartesian comparison of the actual requests. -/
def chart : {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) →
    Chart (matchingArgument (current steps entry motion f kind)) (matchingArgument (original entry motion f kind))
  | _, _, .nil => ⟨Map.identityMap _, FamilyMap.identityFamily _, FamilyMap.identityLift _⟩
  | _, _, .snoc previous step =>
    (Kind.chart f (endpoint entry previous) (motionOf entry motion previous) step.forget kind).compose (chart previous)

theorem chart_reads {d : Nat} (point : (Kind.Request kind f (endpoint entry history)).At d) :
    ((chart entry motion f kind history).request.apply point).val =
      ((Kind.parameterMap f history.projectionToStart kind).apply point.val.1, (retained entry Y history).value.apply point.val.2) := by
  induction history with
  | nil => exact Prod.ext (Kind.parameter_id kind f point.val.1).symm rfl
  | @snoc middleScope endScope middle finish previous step induction =>
    let part := Kind.chart f (endpoint entry previous) (motionOf entry motion previous) step.forget kind
    have read := Kind.chart_request kind f (endpoint entry previous) (motionOf entry motion previous) step.forget point
    change ((chart entry motion f kind previous).request.apply (part.request.apply point)).val = _
    exact (induction (part.request.apply point)).trans (Prod.ext
      ((congrArg (Kind.parameterMap f previous.projectionToStart kind).apply (congrArg Prod.fst read)).trans
        (Kind.parameter_comp kind f step.forget previous.projectionToStart point.val.1).symm)
      (congrArg (retained entry Y previous).value.apply (congrArg Prod.snd read)))

abbrev directEndpoint := reindex entry history.projectionToStart
abbrev direct := Kind.chart f entry motion history.projectionToStart kind

private def normalizeTarget :
    FamilyMap ((endpoint entry history).family Y).family.projection
      ((directEndpoint history entry).family Y).family.projection (Map.identityMap (finish.input.space Y)) where
  value := liftMap ((entry.family Y).family.reindexLift (history.projectionToStart.map Y))
    ((endpoint entry history).family Y).family.projection (retained entry Y history).value (retained entry Y history).over
  over point := ((entry.family Y).family.reindexLift (history.projectionToStart.map Y)).lift_parameter _ _
    ((retained entry Y history).over point)

/-- Preserve the current parameter and normalize the target member
    using its original name in the ambient matching problem. -/
def normalizeRequest :
    Map (Kind.Request kind f (endpoint entry history)) (Kind.Request kind f (directEndpoint history entry)) :=
  requests (sourceBase := Map.identityMap _) (normalizeTarget history entry (Y := Y)) (Map.equal_of_apply_eq fun _ => rfl)

theorem request_composes :
    (chart entry motion f kind history).request = (normalizeRequest history entry f kind).thenMap (direct history entry motion f kind).request := by
  apply Map.equal_of_apply_eq
  intro d point
  let normalized := (normalizeRequest history entry f kind).apply point
  have directRead := Kind.chart_request kind f entry motion history.projectionToStart normalized
  apply Subtype.ext
  calc
    _ = ((Kind.parameterMap f history.projectionToStart kind).apply point.val.1,
        (retained entry Y history).value.apply point.val.2) :=
      chart_reads history entry motion f kind point
    _ = ((Kind.parameterMap f history.projectionToStart kind).apply normalized.val.1,
        (includeFamily entry history.projectionToStart Y).value.apply normalized.val.2) :=
      Prod.ext rfl (((entry.family Y).family.reindexLift (history.projectionToStart.map Y)).lift_value _ _
        ((retained entry Y history).over point.val.2)).symm
    _ = _ := directRead.symm

/-- The single comparison of the iterated and direct original
    matching problems in the actual final lexical scope. -/
def comparison :=
  compare (chart entry motion f kind history) (direct history entry motion f kind)
    (normalizeRequest history entry f kind) (request_composes history entry motion f kind)

def comparisonLift : (comparison history entry motion f kind).Lift :=
  compareLift (chart entry motion f kind history) (direct history entry motion f kind)
    (normalizeRequest history entry f kind) (request_composes history entry motion f kind)

theorem member_composes :
    (comparison history entry motion f kind).value.thenMap (direct history entry motion f kind).member.value =
      (chart entry motion f kind history).member.value :=
  compare_member (chart entry motion f kind history) (direct history entry motion f kind)
    (normalizeRequest history entry f kind) (request_composes history entry motion f kind)

variable (chosen : ArgumentSection (original entry motion f kind))

def iterated : {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) →
    ArgumentSection (current steps entry motion f kind)
  | _, _, .nil => chosen
  | _, _, .snoc previous step => Kind.transport f (endpoint entry previous) (motionOf entry motion previous)
      step.forget kind (iterated previous)

private theorem sameSection {A D S T : Context.{u}} {a : Map S A} {b : Map T D} {over : Map A D}
    {map : FamilyMap a b over} {first next : ArgumentSection map} (equal : first.choose = next.choose) : first = next := by
  cases first
  cases next
  cases equal
  rfl

theorem iterated_reads :
    (iterated entry motion f kind chosen history).choose = (chart entry motion f kind history).choose chosen.choose chosen.reads := by
  induction history with
  | nil => exact Map.equal_of_apply_eq fun _ => rfl
  | @snoc middleScope endScope middle finish previous step induction =>
    let previousChoice := iterated entry motion f kind chosen previous
    let earlier := chart entry motion f kind previous
    let part := Kind.chart f (endpoint entry previous) (motionOf entry motion previous) step.forget kind
    have receipt : previousChoice = ⟨earlier.choose chosen.choose chosen.reads, earlier.choose_request chosen.choose chosen.reads⟩ :=
      sameSection induction
    exact (Kind.transport_selects kind f (endpoint entry previous) (motionOf entry motion previous) step.forget previousChoice).trans
      ((congrArg (fun equal : ArgumentSection (current previous entry motion f kind) => part.choose equal.choose equal.reads)
        receipt).trans (part.choose_then earlier chosen.choose chosen.reads).symm)

/-- Sequential and direct transport agree on every chosen ordinary,
    signed, or full-clock matching member. -/
theorem choices_compose :
    (iterated entry motion f kind chosen history).choose.thenMap (comparison history entry motion f kind).value =
      (normalizeRequest history entry f kind).thenMap (Kind.transport f entry motion history.projectionToStart kind chosen).choose := by
  rw [iterated_reads, Kind.transport_selects]
  exact compare_choose (chart entry motion f kind history) (direct history entry motion f kind)
    (normalizeRequest history entry f kind) (request_composes history entry motion f kind) chosen.choose chosen.reads


section GraphAndSigns

variable (ordinary : ArgumentSection (entry.change f)) (anchor : ArgumentSection (originalClock entry motion f))

/-- Retain graph agreement throughout the actual lexical interleaving. -/
theorem graph_iterates (checked : GraphArguments (start.input.motion f) (motion.value f) (motion.projects f)
    (entry.change (P f).graph) (entry.change f) anchor ordinary) :
    GraphArguments (finish.input.motion f) ((motionOf entry motion history).value f) ((motionOf entry motion history).projects f)
      ((endpoint entry history).change (P f).graph) ((endpoint entry history).change f)
      (iterated entry motion f .clock anchor history) (iterated entry motion f .ordinary ordinary history) := by
  induction history with
  | nil => exact checked
  | @snoc middleScope endScope middle finish previous step induction =>
    exact reindexedGraph (endpoint entry previous) (motionOf entry motion previous) step.forget f
      (iterated entry motion f .ordinary ordinary previous) (iterated entry motion f .clock anchor previous) induction

theorem signed_iterates (side : Bool) (signed : ArgumentSection (signedMap entry f side))
    (checked : SignedChoiceAgreement (start.input.motion f) (motion.value f) (motion.projects f)
      side (signedMap entry f side) (signed_base_read (S := start.input) f side) anchor signed) :
    SignedChoiceAgreement (finish.input.motion f) ((motionOf entry motion history).value f) ((motionOf entry motion history).projects f)
      side (signedMap (endpoint entry history) f side) (signed_base_read (S := finish.input) f side)
      (iterated entry motion f .clock anchor history) (iterated entry motion f (.signed side) signed history) := by
  induction history with
  | nil => exact checked
  | @snoc middleScope endScope middle finish previous step induction =>
    exact reindexedSignedAgreement (endpoint entry previous) (motionOf entry motion previous) step.forget f
      (iterated entry motion f .clock anchor previous) side (iterated entry motion f (.signed side) signed previous) induction

end GraphAndSigns

section CubicalHistory

variable (anchor : ArgumentSection (originalClock entry motion f))

/-- The precise graph-Cartesian receipts for each actual opening. -/
def GraphTests : {c : Scope.{u}} → {whereAt : Site P c} → History host start whereAt → Type (u+1)
  | _, _, .nil => PUnit
  | _, _, .snoc previous step => GraphTests previous × step.GraphTest f

/-- When the common native carrier lift is available, the same
    actual lift supplies all receipts in the mixed history. -/
def testsOfCarrier (lift : (ambient (projection P) (P f).graph).Lift) :
    {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) → GraphTests f steps
  | _, _, .nil => PUnit.unit
  | _, _, .snoc previous step => ⟨testsOfCarrier lift previous, step.testOfCarrier f lift⟩

/-- The two original graph legs still form a Cartesian square
    after the whole interleaving. -/
def graphCartesian : {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) →
    GraphTests f steps → Cartesian (P f).graph steps.projectionToStart
  | _, _, .nil, _ => SignatureNativeCheckedOpeningCartesian.identity (P f).graph _
  | _, _, .snoc previous step, evidence =>
    SignatureNativeCheckedOpeningCartesian.thenMap (P f).graph step.forget previous.projectionToStart
      (step.graphCartesian f evidence.2) (graphCartesian previous evidence.1)

/-- Membership in the original union of both signed faces and the
    stationary graph is preserved and reflected across the finite
    mixed sequence at every generalized request. -/
theorem boundary_iterates (evidence : GraphTests f history) {d : Nat}
    (point : (Kind.Request .clock f (endpoint entry history)).At d) :
    (boundaryFace (V := (endpoint entry history).family Y)
      (finish.input.motion f) (finish.input.motion_graph f)).Holds point ↔
    (boundaryFace (V := entry.family Y) (start.input.motion f) (start.input.motion_graph f)).Holds
      ((chart entry motion f .clock history).request.apply point) := by
  induction history with
  | nil => exact Iff.rfl
  | @snoc middleScope endScope middle finish previous step induction =>
    let localChart := Kind.chart f (endpoint entry previous) (motionOf entry motion previous) step.forget .clock
    exact (boundary_iff (endpoint entry previous) (motionOf entry motion previous) step.forget f point
      (step.graphCartesian f evidence.2)).trans (induction evidence.1 (localChart.request.apply point))

abbrev OriginalSpace := space (start.input.motion f) (motion.value f) (motion.projects f) (start.input.motion_graph f) anchor

abbrev IteratedSpace :=
  space (finish.input.motion f) ((motionOf entry motion history).value f) ((motionOf entry motion history).projects f)
    (finish.input.motion_graph f) (iterated entry motion f .clock anchor history)

/-- Use all-rank prescribed choice transport at each real lexical
    opening, retaining every staged original face and request. -/
def transportCubes : {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) →
    GraphTests f steps → Map (OriginalSpace entry motion f anchor) (IteratedSpace steps entry motion f anchor)
  | _, _, .nil, _ => Map.identityMap _
  | _, _, .snoc previous step, evidence =>
    (transportCubes previous evidence.1).thenMap
      (nativeChoices (endpoint entry previous) (motionOf entry motion previous) step.forget f
        (step.graphCartesian f evidence.2) (iterated entry motion f .clock anchor previous))

theorem transportCubes_reads (evidence : GraphTests f history) {rank : Nat}
    (cube : (OriginalSpace entry motion f anchor).At rank) :
    ((transportCubes entry motion f anchor history evidence).apply cube).cube.thenMap (chart entry motion f .clock history).member.value =
      (parameterMap (chart entry motion f .clock history) rank).thenMap cube.cube := by
  induction history with
  | nil => exact Map.equal_of_apply_eq fun _ => rfl
  | @snoc middleScope endScope middle finish previous step induction =>
    let earlier := chart entry motion f .clock previous
    let part := Kind.chart f (endpoint entry previous) (motionOf entry motion previous) step.forget .clock
    let previousCube := (transportCubes entry motion f anchor previous evidence.1).apply cube
    have read := nativeChoices_reads (endpoint entry previous) (motionOf entry motion previous) step.forget f
      (step.graphCartesian f evidence.2) (iterated entry motion f .clock anchor previous) previousCube
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg earlier.member.value.apply (congrArg (fun map => map.apply point) read)).trans
      (congrArg (fun map => map.apply ((parameterMap part rank).apply point)) (induction evidence.1))

def directCubes (evidence : GraphTests f history) :=
  nativeChoices entry motion history.projectionToStart f (graphCartesian f history evidence) anchor

open SignatureAlgebraMapCubes (Parameters) in
/-- Normalize the request while keeping the exterior cube unchanged. -/
def normalizeParameters (rank : Nat) :
    Map (Parameters (Kind.Request .clock f (endpoint entry history)) rank)
      (Parameters (Kind.Request .clock f (directEndpoint history entry)) rank) where
  apply point := ((normalizeRequest history entry f .clock).apply point.1, point.2)
  natural point sub := Prod.ext ((normalizeRequest history entry f .clock).natural point.1 sub) rfl

/-- The whole cubical families obtained by successive and direct
    transport agree through the actual Cartesian matching comparison. -/
theorem cubes_compose (evidence : GraphTests f history) {rank : Nat}
    (cube : (OriginalSpace entry motion f anchor).At rank) :
    ((transportCubes entry motion f anchor history evidence).apply cube).cube.thenMap
      (comparison history entry motion f .clock).value =
    (normalizeParameters history entry f rank).thenMap
      ((directCubes history entry motion f anchor evidence).apply cube).cube := by
  apply Map.equal_of_apply_eq
  intro d point
  let iterated := (transportCubes entry motion f anchor history evidence).apply cube
  let selected := (directCubes history entry motion f anchor evidence).apply cube
  let bridge := comparison history entry motion f .clock
  let reparam := (normalizeRequest history entry f .clock).apply point.1
  refine (direct history entry motion f .clock).lift.ext ?_ ?_
  · exact (bridge.over (iterated.cube.apply point)).trans
      ((congrArg (normalizeRequest history entry f .clock).apply (iterated.projects point)).trans
        (selected.projects (reparam, point.2)).symm)
  · have oldRead := congrArg (fun map => map.apply (iterated.cube.apply point)) (member_composes history entry motion f .clock)
    have iteratedRead := congrArg (fun map => map.apply point) (transportCubes_reads history entry motion f anchor evidence cube)
    have directRead := congrArg (fun map => map.apply (reparam, point.2))
      (nativeChoices_reads entry motion history.projectionToStart f (graphCartesian f history evidence) anchor cube)
    have sameRequest := congrArg (fun map => map.apply point.1) (request_composes history entry motion f .clock)
    exact oldRead.trans (iteratedRead.trans
      ((congrArg (fun request => cube.cube.apply (request, point.2)) sameRequest).trans directRead.symm))

abbrev Extents := cofibrations (V := (endpoint entry history).family Y) (finish.input.motion f) (finish.input.motion_graph f)

variable (fill : UniformFillers (over := matchingArgument (originalClock entry motion f))
  (cofibrations (V := entry.family Y) (start.input.motion f) (start.input.motion_graph f)))

/-- The exact local class of graph extents is maintained throughout
    the mixed checked spine. -/
def uniform : {c : Scope.{u}} → {whereAt : Site P c} → (steps : History host start whereAt) →
    GraphTests f steps → UniformFillers (over := matchingArgument (current steps entry motion f .clock)) (Extents steps entry f)
  | _, _, .nil, _ => fill
  | _, _, .snoc previous step, evidence =>
    nativeUniform (endpoint entry previous) (motionOf entry motion previous) step.forget f
      (step.graphCartesian f evidence.2) (uniform previous evidence.1)

/-- Contract the entire resulting prescribed space at the actual
    final open site with its original signed and graph equations. -/
def contractedChoices (evidence : GraphTests f history) :=
  contracted (finish.input.motion f) ((motionOf entry motion history).value f) ((motionOf entry motion history).projects f)
    (finish.input.motion_graph f) (iterated entry motion f .clock anchor history) (uniform entry motion f fill history evidence)

end CubicalHistory

end History

section Diagonal

open SignatureNativeDiagonalCarrierClock (prefixModel)
open SignatureNativeCheckedIdentityClockChoices (diagonalCarrierLift)

variable {base : Context.{u}} {host : Host.{u}} {a b : Scope.{u}}
  {start : Site (prefixModel base).paths a} {finish : Site (prefixModel base).paths b}
  {X Y : (prefixModel base).models.Obj} (f : (prefixModel base).models.Hom X Y)
  (history : History host start finish)

/-- Every interleaving has its graph receipts on the concrete
    varying-index diagonal prefix. -/
def diagonalTests : History.GraphTests f history :=
  History.testsOfCarrier f (diagonalCarrierLift base ((prefixModel base).paths f).graph) history

end Diagonal

end
end NatCubical.Glue.Sections.SignatureNativeMixedCheckedClockHistory
