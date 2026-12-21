import CubicalSignatureNativeClockMatchingFactorization
import CubicalSignatureNativeVariableClockTransport
import CubicalSignatureNativeRelativeMappingPathContraction
import CubicalSignatureNativePathLiftSpans

namespace NatCubical.Glue.Sections.SignatureNativeClockTrackHomotopy

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCompactPiPathAssembly (drop)
open SignatureNativePiClockComparison (evaluate)
open SignatureNativeVariableClockTransport (narrowLine narrowLine_natural narrowLine_map narrowLine_lower narrowLine_upper)
open SignatureNativePathInputRule (evaluateCube)
open SignatureNativePathLiftSpans (Lifts End atEnd uniform)
open SignatureNativeRelativeMappingPathContraction (Path)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

/-- A relative inverse of a raw map, with homotopies over the actual
    common parameter. Its presentations need not use a chosen display. -/
structure RelativeInverse {B S T : Context.{u}} {overS : Map S B} {overT : Map T B}
    (f : FamilyMap overS overT (Map.identityMap B)) where
  inverse : FamilyMap overT overS (Map.identityMap B)
  unit : Path overS overS (f.value.thenMap inverse.value) (Map.identityMap S)
  counit : Path overT overT (inverse.value.thenMap f.value) (Map.identityMap T)

namespace RelativeInverse

variable {B S T R : Context.{u}} {overS : Map S B} {overT : Map T B} {overR : Map R B}
  {f : FamilyMap overS overT (Map.identityMap B)} {g : FamilyMap overT overR (Map.identityMap B)}

def ofUniform (filled : UniformFillers (over := f.value) Cofibrations.original) : RelativeInverse f := by
  let contracted := filled.contractedFibres
  let inverse := Path.centreMap f contracted
  have split : inverse.value.thenMap f.value = Map.identityMap T :=
    Map.equal_of_apply_eq contracted.sectionAt
  exact ⟨inverse, Path.contraction f contracted,
    split.symm ▸ Path.constant (FamilyMap.identityFamily overT)⟩

def thenMap (first : RelativeInverse f) (next : RelativeInverse g)
    (sourceKan : Kan Cofibrations.original overS) (targetKan : Kan Cofibrations.original overR) :
    RelativeInverse (f.thenFamily g) where
  inverse := next.inverse.thenFamily first.inverse
  unit := ((next.unit.pre f).post first.inverse).append sourceKan first.unit
  counit := ((first.counit.pre next.inverse).post g).append targetKan next.counit

/-- The two originally uniform lower observations give a relative inverse
    of the intervening map. -/
def ofUniformTriangle
    (composite : UniformFillers (over := (f.thenFamily g).value) Cofibrations.original)
    (final : UniformFillers (over := g.value) Cofibrations.original)
    (middleKan : Kan Cofibrations.original overT) : RelativeInverse f := by
  let p := composite.contractedFibres
  let q := final.contractedFibres
  let centre := Path.centreMap (f.thenFamily g) p
  let inverse := g.thenFamily centre
  let move := inverse.thenFamily f
  let qpath := Path.contraction g q
  have fixes : move.value.thenMap g.value = g.value :=
    Map.equal_of_apply_eq fun point => p.sectionAt (g.value.apply point)
  have equalCentre : move.value.thenMap (g.value.thenMap q.centre) = g.value.thenMap q.centre :=
    congrArg (·.thenMap q.centre) fixes
  have fromCentre : Path overT overT (g.value.thenMap q.centre) move.value :=
    equalCentre ▸ qpath.pre move
  exact ⟨inverse, Path.contraction (f.thenFamily g) p, fromCentre.reverse.append middleKan qpath⟩

end RelativeInverse

section Tracks

variable {B E K : Context.{u}} (p : Map E K) (q : Map B (paths K))

theorem evaluation_at {d : Nat} (point : (Cylinder B).At d) :
    (evaluate q).apply point = evaluateCube K (q.apply point.1) point.2 := by
  obtain ⟨parameter, time⟩ := point
  induction time using Quot.ind
  rfl

/-- The exterior parameter contains the chosen clock, while the retained
    target path still runs over the whole original index line. -/
def whole : NamedLine (Cylinder B) K where
  value point := q.apply point.1
  natural point sub := q.natural point.1 sub
  endpoint side := ((drop B).thenMap q).thenMap (endpoint K side)
  end_at _ _ := rfl

/-- The moving subinterval retains the original lower observation and
    reaches the original target value at the chosen clock. -/
def narrowed : NamedLine (Cylinder B) K where
  value point := narrowLine K (q.apply point.1) point.2
  natural point sub := (narrowLine_natural K (q.apply point.1) point.2 sub).trans
    (congrArg (fun path => narrowLine K path ((representable 1).restrict point.2 sub))
      (q.natural point.1 sub))
  endpoint
    | false => (whole q).endpoint false
    | true => evaluate q
  end_at point side := by
    cases side
    · exact narrowLine_lower K (q.apply point.1) point.2
    · exact (narrowLine_upper K (q.apply point.1) point.2).trans (evaluation_at q point).symm

abbrev trackBase := (applyPaths p).pullbackProjection ((drop B).thenMap q)
abbrev requestBase := p.pullbackProjection (evaluate q)
private abbrev narrowBase := (applyPaths p).pullbackProjection (SignatureNativePathLiftSpans.baseLine (narrowed q))
private abbrev endBase (line : NamedLine (Cylinder B) K) (side : Bool) :=
  p.pullbackProjection (line.endpoint side)

def projectEnd (line : NamedLine (Cylinder B) K) (side : Bool) :
    FamilyMap ((applyPaths p).pullbackProjection (SignatureNativePathLiftSpans.baseLine line))
      (endBase p line side) (Map.identityMap (Cylinder B)) :=
  ⟨atEnd p line side, fun _ => rfl⟩

/-- Restrict an entire target trajectory to the moving meet of the
    chosen clock and the path parameter. -/
def restrictTrack : FamilyMap (trackBase p q) (narrowBase p q) (Map.identityMap (Cylinder B)) where
  value := {
    apply point := ⟨(point.val.1, narrowLine E point.val.2 point.val.1.2),
      (narrowLine_map p point.val.2 point.val.1.2).trans
        (congrArg (fun path => narrowLine K path point.val.1.2) point.property)⟩
    natural point sub := Subtype.ext (Prod.ext rfl (narrowLine_natural E point.val.2 point.val.1.2 sub)) }
  over _ := rfl

theorem restrict_lower :
    (restrictTrack p q).thenFamily (projectEnd p (narrowed q) false) = projectEnd p (whole q) false :=
  FamilyMap.equal_of_value_eq fun point => Subtype.ext (Prod.ext rfl (narrowLine_lower E point.val.2 point.val.1.2))

/-- Evaluate the original target track, with the exact target request
    base parameter and the original clock coordinate. -/
def evaluateTrack : FamilyMap (trackBase p q) (requestBase p q) (Map.identityMap (Cylinder B)) :=
  (restrictTrack p q).thenFamily (projectEnd p (narrowed q) true)

theorem evaluateTrack_value {d : Nat} (point : ((applyPaths p).pullback ((drop B).thenMap q)).At d) :
    ((evaluateTrack p q).value.apply point).val.2 = evaluateCube E point.val.2 point.val.1.2 :=
  narrowLine_upper E point.val.2 point.val.1.2

private def trackKan (line : NamedLine (Cylinder B) K) (kan : Kan Cofibrations.original p) :
    Kan Cofibrations.original ((applyPaths p).pullbackProjection (SignatureNativePathLiftSpans.baseLine line)) :=
  DependentSum.composedKan ((p.pullbackLift (line.endpoint false)).liftKan kan) ((uniform p line kan false).kan)

private def restrictInverse (kan : Kan Cofibrations.original p) : RelativeInverse (restrictTrack p q) :=
  RelativeInverse.ofUniformTriangle (g := projectEnd p (narrowed q) false)
    ((restrict_lower p q).symm ▸ uniform p (whole q) kan false)
    (uniform p (narrowed q) kan false) (trackKan p (narrowed q) kan)

/-- Variable-clock target path evaluation has a relative homotopy
    inverse for any fibrant target projection. -/
def inverse (kan : Kan Cofibrations.original p) : RelativeInverse (evaluateTrack p q) :=
  (restrictInverse p q kan).thenMap
    (RelativeInverse.ofUniform (uniform p (narrowed q) kan true)) (trackKan p (whole q) kan)
    ((p.pullbackLift (evaluate q)).liftKan kan)

end Tracks

section Native

open SignatureNativePrefixPaths (Paths Index Total)
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open SignatureNativeClockMatchingFactorization (TargetTracks ClockRequests trackMatching)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier)
  {X Y : C.Obj} (f : C.Hom X Y)

abbrev trackProjection : Map (TargetTracks P f) (Cylinder (Index (carrier.obj (P f).apex))) :=
  trackBase (carrier.obj Y).projection.value (P f).indexLine

abbrev requestProjection : Map (ClockRequests P f) (Cylinder (Index (carrier.obj (P f).apex))) :=
  requestBase (carrier.obj Y).projection.value (P f).indexLine

abbrev trackArrow := evaluateTrack (carrier.obj Y).projection.value (P f).indexLine

/-- The whole target evaluation is the literal previously defined
    matching map, with its original generalized clock. -/
theorem trackArrow_value : (trackArrow P f).value = trackMatching P f := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (evaluateTrack_value (carrier.obj Y).projection.value (P f).indexLine point))

def trackInverse : RelativeInverse (trackArrow P f) :=
  inverse (carrier.obj Y).projection.value (P f).indexLine (carrier.obj Y).kan

/-- Both endpoints of the relative inverse live in the literal native
    track and clock-request presheaves of the matching factorization. -/
def matchingArrow : FamilyMap (trackProjection P f) (requestProjection P f)
    (Map.identityMap (Cylinder (Index (carrier.obj (P f).apex)))) :=
  ⟨trackMatching P f, fun _ => rfl⟩

def matchingInverse : RelativeInverse (matchingArrow P f) := by
  have same : trackArrow P f = matchingArrow P f :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (trackArrow_value P f)
  exact same ▸ trackInverse P f

end Native

end
end NatCubical.Glue.Sections.SignatureNativeClockTrackHomotopy
