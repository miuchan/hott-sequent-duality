import CubicalSignatureNativeCheckedClockChoiceReindex
import CubicalSignatureNativePrefixProductBinderSections
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceComposition

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeCheckedClockChoiceReindex (requests matchingSquare matchingLift)
open SignatureNativePiClockReindex (cartesianFourth)
open DependentProduct (ArgumentSection matchingArgument)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u x y
noncomputable section
set_option maxHeartbeats 1800000

/-- A change of the original matching problem, with its actual Cartesian
    map of lifts over the named request map. -/
structure Chart {S A T B : Context.{u}} (p : Map S A) (q : Map T B) where
  request : Map A B
  member : FamilyMap p q request
  lift : member.Lift

namespace Chart

variable {S A T B U D : Context.{u}} {p : Map S A} {q : Map T B} {r : Map U D}

/-- The usual relative matching square, retaining both input coordinates. -/
def relative {K₀ K₁ L₀ L₁ V₀ V₁ W₀ W₁ : Context.{u}}
    {source₀ : Map V₀ K₀} {source₁ : Map V₁ K₁} {target₀ : Map W₀ L₀} {target₁ : Map W₁ L₁}
    {base₀ : Map K₀ L₀} {base₁ : Map K₁ L₁} {sourceBase : Map K₀ K₁} {targetBase : Map L₀ L₁}
    (here : FamilyMap source₀ target₀ base₀) (old : FamilyMap source₁ target₁ base₁)
    (source : FamilyMap source₀ source₁ sourceBase) (target : FamilyMap target₀ target₁ targetBase)
    (bases : base₀.thenMap targetBase = sourceBase.thenMap base₁)
    (values : here.value.thenMap target.value = source.value.thenMap old.value)
    (sourceLift : source.Lift) (targetLift : target.Lift) :
    Chart (matchingArgument here) (matchingArgument old) :=
  ⟨requests target bases, matchingSquare here old source target bases values,
    matchingLift here old source target bases values sourceLift targetLift⟩

/-- Successive pullbacks of the matching problem retain the same
    original request and member by literal map composition. -/
def compose (first : Chart p q) (next : Chart q r) : Chart p r :=
  ⟨first.request.thenMap next.request, first.member.thenFamily next.member, first.lift.thenLift next.lift⟩

variable (chart : Chart p q) (choice : Map B T) (named : choice.thenMap q = Map.identityMap B)

include named in
private theorem namedFits {d : Nat} (point : A.At d) :
    q.apply (choice.apply (chart.request.apply point)) = chart.request.apply point :=
  congrArg (fun map => map.apply (chart.request.apply point)) named

def choose : Map A S :=
  liftMap chart.lift (Map.identityMap A) (chart.request.thenMap choice) (namedFits chart choice named)

theorem choose_request : (chart.choose choice named).thenMap p = Map.identityMap A :=
  Map.equal_of_apply_eq fun point => chart.lift.lift_parameter point _ (namedFits chart choice named point)

theorem choose_member : (chart.choose choice named).thenMap chart.member.value = chart.request.thenMap choice :=
  Map.equal_of_apply_eq fun point => chart.lift.lift_value point _ (namedFits chart choice named point)

theorem choose_unique {candidate : Map A S}
    (retains : candidate.thenMap p = Map.identityMap A)
    (observed : candidate.thenMap chart.member.value = chart.request.thenMap choice) :
    candidate = chart.choose choice named := by
  apply Map.equal_of_apply_eq
  intro d point
  exact chart.lift.ext
    (congrArg (fun map => map.apply point) (retains.trans (chart.choose_request choice named).symm))
    (congrArg (fun map => map.apply point) (observed.trans (chart.choose_member choice named).symm))

/-- Pasting is strict on the actual chosen matching values, with the
    same local requests and nowhere a fresh choice of fillers. -/
theorem choose_then (next : Chart q r) (ambient : Map D U) (fits : ambient.thenMap r = Map.identityMap D) :
    (chart.compose next).choose ambient fits =
      chart.choose (next.choose ambient fits) (next.choose_request ambient fits) := by
  symm
  apply (chart.compose next).choose_unique ambient fits
  · exact chart.choose_request _ _
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg next.member.value.apply (congrArg (fun map => map.apply point)
      (chart.choose_member (next.choose ambient fits) (next.choose_request ambient fits)))).trans
      (congrArg (fun map => map.apply (chart.request.apply point)) (next.choose_member ambient fits))

end Chart

section Comparison

variable {S A T B U D : Context.{u}} {p : Map S A} {q : Map T B} {r : Map U D}
variable (first : Chart p r) (direct : Chart q r) (request : Map A B)
  (commutes : first.request = request.thenMap direct.request)

/-- The canonical comparison from two presentations of the same
    requests. It remembers the literal original matching value. -/
def compare : FamilyMap p q request where
  value := liftMap direct.lift (p.thenMap request) first.member.value fun point =>
    (first.member.over point).trans (congrArg (fun map => map.apply (p.apply point)) commutes)
  over point := direct.lift.lift_parameter _ _
    ((first.member.over point).trans (congrArg (fun map => map.apply (p.apply point)) commutes))

theorem compare_member : (compare first direct request commutes).value.thenMap direct.member.value = first.member.value :=
  Map.equal_of_apply_eq fun point => direct.lift.lift_value _ _
    ((first.member.over point).trans (congrArg (fun map => map.apply (p.apply point)) commutes))

/-- The structural comparison transports successive and direct choices
    to exactly the same value at every generalized request. -/
theorem compare_choose (ambient : Map D U) (fits : ambient.thenMap r = Map.identityMap D) :
    (first.choose ambient fits).thenMap (compare first direct request commutes).value =
      request.thenMap (direct.choose ambient fits) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply direct.lift.ext
  · exact ((compare first direct request commutes).over _).trans
      (congrArg request.apply (congrArg (fun map => map.apply point) (first.choose_request ambient fits))) |>.trans
      (congrArg (fun map => map.apply (request.apply point)) (direct.choose_request ambient fits)).symm
  · exact (congrArg (fun map => map.apply ((first.choose ambient fits).apply point))
      (compare_member first direct request commutes)).trans
      ((congrArg (fun map => map.apply point) (first.choose_member ambient fits)).trans
        ((congrArg ambient.apply (congrArg (fun map => map.apply point) commutes)).trans
          (congrArg (fun map => map.apply (request.apply point)) (direct.choose_member ambient fits)).symm))

def compareLift : (compare first direct request commutes).Lift :=
  cartesianFourth (FamilyMap.identityFamily p) first.member direct.member (compare first direct request commutes)
    commutes (compare_member first direct request commutes).symm
    { lift := fun _ value _ => value
      lift_parameter := fun _ _ equation => equation
      lift_value := fun _ _ _ => rfl
      ext := fun _ same => same }
    first.lift direct.lift

end Comparison

section Pasting

variable {S A T B U D V H : Context.{u}}
  {p : Map S A} {q : Map T B} {r : Map U D} {w : Map V H}
  (first : Chart p q) (next : Chart q r) (direct : Chart w r)
  (request : Map A H) (same : first.request.thenMap next.request = request.thenMap direct.request)

def paste : FamilyMap p w request := compare (first.compose next) direct request same

theorem paste_member : (paste first next direct request same).value.thenMap direct.member.value =
    first.member.value.thenMap next.member.value :=
  compare_member (first.compose next) direct request same

def pasteLift : (paste first next direct request same).Lift :=
  compareLift (first.compose next) direct request same

theorem paste_choose (ambient : Map D U) (fits : ambient.thenMap r = Map.identityMap D) :
    (first.choose (next.choose ambient fits) (next.choose_request ambient fits)).thenMap
      (paste first next direct request same).value =
    request.thenMap (direct.choose ambient fits) := by
  rw [← first.choose_then next ambient fits]
  exact compare_choose (first.compose next) direct request same ambient fits

end Pasting


section Evaluated

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativeThinIndexClockSections (signedBase signedMap)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePiClockComparison (clocked lowerDrop lowerDropLift argumentClock evaluate evaluate_post evaluate_pre)
open SignatureNativePiClockReindex (originalClock localClock cartesianFourth)
open SignatureNativeCheckedClockChoiceReindex (reindexedOrdinary reindexedSigned reindexedClockChoice)
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (entry : Endpoint D) (site : Morphism A D) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev retainLift (Z : C.Obj) := (entry.family Z).family.reindexLift (site.map Z)

/-- The relative matching problem of the actual original ordinary map. -/
def ordinary : Chart (matchingArgument ((reindex entry site).change f)) (matchingArgument (entry.change f)) :=
  Chart.relative ((reindex entry site).change f) (entry.change f) (includeFamily entry site X) (includeFamily entry site Y)
    (site.natural f).symm (change_reads entry site f) (retainLift entry site X) (retainLift entry site Y)

theorem ordinary_choice (ambient : ArgumentSection (entry.change f)) :
    (ordinary entry site f).choose ambient.choose ambient.reads = (reindexedOrdinary entry site f ambient).choose := rfl

private theorem signedBases (side : Bool) :
    (signedBase (S := A) f side).thenMap (site.map Y) =
      (site.map (P f).apex).thenMap (signedBase (S := D) f side) := by
  cases side
  · exact (congrArg (A.change (P f).left).thenMap (site.natural f).symm).trans
      (congrArg (fun map => map.thenMap (D.change f)) (site.natural (P f).left).symm)
  · exact (site.natural (P f).right).symm

private theorem signedValues (side : Bool) :
    (signedMap (reindex entry site) f side).value.thenMap (includeFamily entry site Y).value =
      (includeFamily entry site (P f).apex).value.thenMap (signedMap entry f side).value := by
  cases side
  · exact (congrArg ((reindex entry site).change (P f).left).value.thenMap (change_reads entry site f)).trans
      (congrArg (fun map => map.thenMap (entry.change f).value) (change_reads entry site (P f).left))
  · exact change_reads entry site (P f).right

/-- The relative matching problem at either actual original signed end. -/
def signed (side : Bool) :
    Chart (matchingArgument (signedMap (reindex entry site) f side)) (matchingArgument (signedMap entry f side)) :=
  Chart.relative _ _ (includeFamily entry site (P f).apex) (includeFamily entry site Y)
    (signedBases site f side) (signedValues entry site f side) (retainLift entry site (P f).apex) (retainLift entry site Y)

theorem signed_choice (side : Bool) (ambient : ArgumentSection (signedMap entry f side)) :
    (signed entry site f side).choose ambient.choose ambient.reads =
      (reindexedSigned entry site f side ambient).choose := rfl

private abbrev ambientApex := entry.family (P f).apex
private abbrev localApex := (reindex entry site).family (P f).apex

private def clockSource :
    FamilyMap (clocked (localApex entry site f)).family.projection (clocked (ambientApex entry f)).family.projection
      (cylinderMap (site.map (P f).apex)) where
  value := liftMap (lowerDropLift (ambientApex entry f))
    ((clocked (localApex entry site f)).family.projection.thenMap (cylinderMap (site.map (P f).apex)))
    ((lowerDrop (localApex entry site f)).value.thenMap (includeFamily entry site (P f).apex).value)
    (fun point => (includeFamily entry site (P f).apex).over ((lowerDrop (localApex entry site f)).value.apply point))
  over point := (lowerDropLift (ambientApex entry f)).lift_parameter _ _
    ((includeFamily entry site (P f).apex).over ((lowerDrop (localApex entry site f)).value.apply point))

private theorem clockSource_lower :
    (clockSource entry site f).value.thenMap (lowerDrop (ambientApex entry f)).value =
      (lowerDrop (localApex entry site f)).value.thenMap (includeFamily entry site (P f).apex).value :=
  Map.equal_of_apply_eq fun point => (lowerDropLift (ambientApex entry f)).lift_value _ _
    ((includeFamily entry site (P f).apex).over ((lowerDrop (localApex entry site f)).value.apply point))

private def clockSourceLift : (clockSource entry site f).Lift :=
  cartesianFourth (lowerDrop (localApex entry site f)) (includeFamily entry site (P f).apex)
    (lowerDrop (ambientApex entry f)) (clockSource entry site f) (Map.equal_of_apply_eq fun _ => rfl)
    (clockSource_lower entry site f).symm (lowerDropLift (localApex entry site f))
    (retainLift entry site (P f).apex) (lowerDropLift (ambientApex entry f))

private theorem clockBases :
    (evaluate (A.motion f)).thenMap (site.map Y) =
      (cylinderMap (site.map (P f).apex)).thenMap (evaluate (D.motion f)) :=
  (evaluate_post (A.motion f) (site.map Y)).symm.trans
    ((congrArg evaluate (site.preserves f).symm).trans (evaluate_pre (site.map (P f).apex) (D.motion f)))

private theorem clockValues (motion : Motions entry) :
    (localClock entry motion site f).value.thenMap (includeFamily entry site Y).value =
      (clockSource entry site f).value.thenMap (originalClock entry motion f).value := by
  let moved := (reindexMotions entry site motion).value f
  have values : (evaluate moved).thenMap (includeFamily entry site Y).value =
      (cylinderMap (includeFamily entry site (P f).apex).value).thenMap (evaluate (motion.value f)) :=
    (evaluate_post moved (includeFamily entry site Y).value).symm.trans
      ((congrArg evaluate (reindexMotions_reads entry site motion f)).trans
        (evaluate_pre (includeFamily entry site (P f).apex).value (motion.value f)))
  have coordinates : (clockSource entry site f).value.thenMap (argumentClock (ambientApex entry f)) =
      (argumentClock (localApex entry site f)).thenMap (cylinderMap (includeFamily entry site (P f).apex).value) :=
    Map.equal_of_apply_eq fun point => Prod.ext
      (congrArg (fun map => map.apply point) (clockSource_lower entry site f))
      (congrArg (fun p : (Cylinder (D.space (P f).apex)).At _ => p.2) ((clockSource entry site f).over point))
  change (argumentClock (localApex entry site f)).thenMap ((evaluate moved).thenMap (includeFamily entry site Y).value) =
    ((clockSource entry site f).value.thenMap (argumentClock (ambientApex entry f))).thenMap (evaluate (motion.value f))
  exact (congrArg (argumentClock (localApex entry site f)).thenMap values).trans
    (congrArg (fun map => map.thenMap (evaluate (motion.value f))) coordinates).symm

/-- The relative matching problem of the actual whole native clock. -/
def clock (motion : Motions entry) :
    Chart (matchingArgument (localClock entry motion site f)) (matchingArgument (originalClock entry motion f)) :=
  Chart.relative _ _ (clockSource entry site f) (includeFamily entry site Y) (clockBases site f)
    (clockValues entry site f motion) (clockSourceLift entry site f) (retainLift entry site Y)

theorem clock_choice (motion : Motions entry) (ambient : ArgumentSection (originalClock entry motion f)) :
    (clock entry site f motion).choose ambient.choose ambient.reads =
      (reindexedClockChoice entry motion site f ambient).choose := rfl


section Successive

variable {H : Shape P} (inner : Morphism H A)

private abbrev twice := reindex (reindex entry site) inner
private abbrev once := reindex entry (inner.thenMap site)

private abbrev retainTwice (Z : C.Obj) :=
  (includeFamily (reindex entry site) inner Z).thenFamily (includeFamily entry site Z)

/-- The actual original displayed family, including its chosen
    composition, is the same for successive and composite reindexing. -/
theorem family_compose (Z : C.Obj) : (twice entry site inner).family Z = (once entry site inner).family Z :=
  (entry.family Z).reindex_compose (site.map Z) (inner.map Z)

/-- Normalize an actual retained input, holding its local parameter
    and its member at the original model fixed. -/
def normalize (Z : C.Obj) :
    FamilyMap ((twice entry site inner).family Z).family.projection
      ((once entry site inner).family Z).family.projection (Map.identityMap (H.space Z)) where
  value := liftMap (retainLift entry (inner.thenMap site) Z)
    ((twice entry site inner).family Z).family.projection (retainTwice entry site inner Z).value
    (retainTwice entry site inner Z).over
  over point := (retainLift entry (inner.thenMap site) Z).lift_parameter _ _ ((retainTwice entry site inner Z).over point)

theorem normalize_retains (Z : C.Obj) :
    (normalize entry site inner Z).value.thenMap (includeFamily entry (inner.thenMap site) Z).value =
      (retainTwice entry site inner Z).value :=
  Map.equal_of_apply_eq fun point =>
    (retainLift entry (inner.thenMap site) Z).lift_value _ _ ((retainTwice entry site inner Z).over point)

private abbrev lastTwice := ((twice entry site inner).family Y).family
private abbrev lastOnce := ((once entry site inner).family Y).family

/-- Transport the actual request without changing its original local
    parameter or the final argument as read in the original family. -/
def normalizeRequests {K : Context.{u}} (localBase : Map K (H.space Y)) :
    Map ((lastTwice entry site inner (Y := Y)).projection.pullback localBase)
      ((lastOnce entry site inner (Y := Y)).projection.pullback localBase) :=
  requests (sourceBase := Map.identityMap K) (oldBase := localBase)
    (normalize entry site inner Y) (Map.equal_of_apply_eq fun _ => rfl)

theorem normalizeRequests_parameter {K : Context.{u}} (localBase : Map K (H.space Y))
    {d : Nat} (point : ((lastTwice entry site inner (Y := Y)).projection.pullback localBase).At d) :
    ((normalizeRequests entry site inner localBase).apply point).val.1 = point.val.1 := rfl

theorem normalizeRequests_retains {K : Context.{u}} (localBase : Map K (H.space Y))
    {d : Nat} (point : ((lastTwice entry site inner (Y := Y)).projection.pullback localBase).At d) :
    (includeFamily entry (inner.thenMap site) Y).value.apply
      ((normalizeRequests entry site inner localBase).apply point).val.2 =
    ((retainTwice entry site inner Y).value).apply point.val.2 :=
  congrArg (fun map => map.apply point.val.2) (normalize_retains entry site inner Y)

private theorem ordinary_requests :
    (ordinary (reindex entry site) inner f).request.thenMap (ordinary entry site f).request =
      (normalizeRequests entry site inner (H.change f)).thenMap (ordinary entry (inner.thenMap site) f).request :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (normalizeRequests_retains entry site inner (H.change f) point).symm)

private theorem signed_requests (side : Bool) :
    (signed (reindex entry site) inner f side).request.thenMap (signed entry site f side).request =
      (normalizeRequests entry site inner (signedBase (S := H) f side)).thenMap
        (signed entry (inner.thenMap site) f side).request :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (normalizeRequests_retains entry site inner (signedBase (S := H) f side) point).symm)

private theorem clock_requests (motion : Motions entry) :
    (clock (reindex entry site) inner f (reindexMotions entry site motion)).request.thenMap
      (clock entry site f motion).request =
      (normalizeRequests entry site inner (evaluate (H.motion f))).thenMap
        (clock entry (inner.thenMap site) f motion).request :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (Prod.ext rfl (normalizeRequests_retains entry site inner (evaluate (H.motion f)) point).symm)

/-- Comparison of the original ordinary matching problem across the
    two possible decompositions of a checked arity change. -/
def ordinaryComparison :=
  paste (ordinary (reindex entry site) inner f) (ordinary entry site f)
    (ordinary entry (inner.thenMap site) f) (normalizeRequests entry site inner (H.change f))
    (ordinary_requests entry site f inner)

/-- Comparison of original matching requests at either literal sign. -/
def signedComparison (side : Bool) :=
  paste (signed (reindex entry site) inner f side) (signed entry site f side)
    (signed entry (inner.thenMap site) f side) (normalizeRequests entry site inner (signedBase (S := H) f side))
    (signed_requests entry site f inner side)

/-- Comparison of original entire-clock matching requests, preserving
    the exact exterior parameter and clock at each generalized probe. -/
def clockComparison (motion : Motions entry) :=
  paste (clock (reindex entry site) inner f (reindexMotions entry site motion)) (clock entry site f motion)
    (clock entry (inner.thenMap site) f motion) (normalizeRequests entry site inner (evaluate (H.motion f)))
    (clock_requests entry site f inner motion)

def ordinaryComparisonLift : (ordinaryComparison entry site f inner).Lift :=
  pasteLift _ _ _ _ (ordinary_requests entry site f inner)

def signedComparisonLift (side : Bool) : (signedComparison entry site f inner side).Lift :=
  pasteLift _ _ _ _ (signed_requests entry site f inner side)

def clockComparisonLift (motion : Motions entry) : (clockComparison entry site f inner motion).Lift :=
  pasteLift _ _ _ _ (clock_requests entry site f inner motion)

theorem ordinary_composes (ambient : ArgumentSection (entry.change f)) :
    (reindexedOrdinary (reindex entry site) inner f (reindexedOrdinary entry site f ambient)).choose.thenMap
      (ordinaryComparison entry site f inner).value =
      (normalizeRequests entry site inner (H.change f)).thenMap
        (reindexedOrdinary entry (inner.thenMap site) f ambient).choose :=
  paste_choose _ _ _ _ (ordinary_requests entry site f inner) ambient.choose ambient.reads

theorem signed_composes (side : Bool) (ambient : ArgumentSection (signedMap entry f side)) :
    (reindexedSigned (reindex entry site) inner f side (reindexedSigned entry site f side ambient)).choose.thenMap
      (signedComparison entry site f inner side).value =
      (normalizeRequests entry site inner (signedBase (S := H) f side)).thenMap
        (reindexedSigned entry (inner.thenMap site) f side ambient).choose :=
  paste_choose _ _ _ _ (signed_requests entry site f inner side) ambient.choose ambient.reads

theorem clock_composes (motion : Motions entry) (ambient : ArgumentSection (originalClock entry motion f)) :
    (reindexedClockChoice (reindex entry site) (reindexMotions entry site motion) inner f
      (reindexedClockChoice entry motion site f ambient)).choose.thenMap
        (clockComparison entry site f inner motion).value =
      (normalizeRequests entry site inner (evaluate (H.motion f))).thenMap
        (reindexedClockChoice entry motion (inner.thenMap site) f ambient).choose :=
  paste_choose _ _ _ _ (clock_requests entry site f inner motion) ambient.choose ambient.reads

end Successive

section CheckedBinders

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixProductBinderSections (positiveSite)

variable {scope : Scope.{u}} {site₀ : Site P scope} {host : Host.{u}}
  {domain nextDomain : RawTerm} (first : CodeRead host site₀ domain)
  (second : CodeRead host (positiveSite first) nextDomain)

private abbrev oldPositive : Morphism (positiveSite first).input site₀.input :=
  site₀.selectedOld first.index

private abbrev oldSecond : Morphism (positiveSite second).input (positiveSite first).input :=
  (positiveSite first).selectedOld second.index

/-- Two actual written positive binders. The second domain is checked
    in the scope with the first member already opened. -/
abbrev checkedProjection : Morphism (positiveSite second).input site₀.input :=
  (oldSecond first second).thenMap (oldPositive first)

variable (entry₀ : Endpoint site₀.input) {M N : C.Obj} (g : C.Hom M N)

/-- On two successively checked positive binders, the ordinary
    matching choice agrees with composite transport at the original
    named request, through the actual Cartesian matching comparison. -/
theorem checkedOrdinary (ambient : ArgumentSection (entry₀.change g)) :
    (reindexedOrdinary (reindex entry₀ (oldPositive first)) (oldSecond first second) g
      (reindexedOrdinary entry₀ (oldPositive first) g ambient)).choose.thenMap
        (ordinaryComparison entry₀ (oldPositive first) g (oldSecond first second)).value =
    (normalizeRequests entry₀ (oldPositive first) (oldSecond first second) ((positiveSite second).input.change g)).thenMap
      (reindexedOrdinary entry₀ (checkedProjection first second) g ambient).choose :=
  ordinary_composes entry₀ (oldPositive first) g (oldSecond first second) ambient

/-- Each original signed choice survives the same two real openings,
    while keeping its sign and original target argument. -/
theorem checkedSigned (side : Bool) (ambient : ArgumentSection (signedMap entry₀ g side)) :
    (reindexedSigned (reindex entry₀ (oldPositive first)) (oldSecond first second) g side
      (reindexedSigned entry₀ (oldPositive first) g side ambient)).choose.thenMap
        (signedComparison entry₀ (oldPositive first) g (oldSecond first second) side).value =
    (normalizeRequests entry₀ (oldPositive first) (oldSecond first second)
      (signedBase (S := (positiveSite second).input) g side)).thenMap
      (reindexedSigned entry₀ (checkedProjection first second) g side ambient).choose :=
  signed_composes entry₀ (oldPositive first) g (oldSecond first second) side ambient

/-- The transported whole-clock section after two dependent checked
    openings is the direct transported section on the same retained
    generalized requests. -/
theorem checkedClock (motion : Motions entry₀) (ambient : ArgumentSection (originalClock entry₀ motion g)) :
    (reindexedClockChoice (reindex entry₀ (oldPositive first)) (reindexMotions entry₀ (oldPositive first) motion)
      (oldSecond first second) g (reindexedClockChoice entry₀ motion (oldPositive first) g ambient)).choose.thenMap
        (clockComparison entry₀ (oldPositive first) g (oldSecond first second) motion).value =
    (normalizeRequests entry₀ (oldPositive first) (oldSecond first second) (evaluate ((positiveSite second).input.motion g))).thenMap
      (reindexedClockChoice entry₀ motion (checkedProjection first second) g ambient).choose :=
  clock_composes entry₀ (oldPositive first) g (oldSecond first second) motion ambient

end CheckedBinders

end Evaluated

end
end NatCubical.Glue.Sections.SignatureNativeCheckedClockChoiceComposition
