import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureNativeCodeProjectionUniform
import CubicalSignatureNativePrefixCodeLineTerminalObstruction
import CubicalSignatureNativeUniverseEquivalenceRoofs
import CubicalSignatureMarkedRoofSourceChange

namespace NatCubical.Glue.Sections.SignatureNativeReachableCodeLineInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineCanonicalTables (model chart whole signedTable include_reads
  chart_base_forward chart_base_backward atSigned_low_name atSigned_high_name)
open SignatureNativePrefixCodeLineCanonicalArrows (into into_ext into_low into_high)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeCodeLinePairedMatching (component component_over pairUniform relabelUniform)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeCodeProjectionUniform (sourceUniform)
open SignatureNativePrefixCodeLineContractedRoofs (wholeUniform reindexUniform)
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)
open SignatureNativeUniverseEquivalenceRoofs (equivalenceRoof)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (inverts)
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

abbrev Fill (X : P.models.Obj) (side : Bool) :=
  UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original

section Matching

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)
  (source : ∀ side, Fill (ends := ends) X side) (target : ∀ side, Fill (ends := ends) Y side)

private abbrev actual := into (model X source) f target
private abbrev display {Z : P.models.Obj} (fills : ∀ side, Fill (ends := ends) Z side) :=
  whole (S.space Z) (fun side => (ends side).family Z) fills
private abbrev parts {Z : P.models.Obj} (fills : ∀ side, Fill (ends := ends) Z side) :=
  signedTable (S.space Z) (fun side => (ends side).family Z) fills
private abbrev signedMap (side : Bool) := SignatureNativeCodeLineSignedMatching.arrow (S.change f) side ((ends side).change f)

private def transported : FamilyMap (display source).family.projection (display target).family.projection
    ((cylinder S).change f) where
  value := (chart X source).forward.thenMap ((actual f source target).native.value.value.thenMap (chart Y target).backward)
  over point := (chart_base_backward Y target _).trans
    (((actual f source target).native.value.over _).trans
      (congrArg ((cylinder S).change f).apply (chart_base_forward X source point)))

private def throughTable (side : Bool) :
    FamilyMap (model X source).native.projection ((parts target side).family.projection) ((cylinder S).change f) where
  value := ((chart X source).backward.thenMap (component (K := parts source) side)).thenMap (signedMap (ends := ends) f side).value
  over point := ((signedMap (ends := ends) f side).over _).trans (congrArg ((cylinder S).change f).apply
    ((component_over side ((chart X source).backward.apply point)).trans (chart_base_backward X source point)))

private theorem throughTable_exact (side : Bool) :
    throughTable f source target side = SignatureNativePrefixCodeLineTableMaps.map (model X source) f side := by
  apply SignatureNativePrefixCodeLineTableMaps.map_unique
  apply Map.equal_of_apply_eq
  intro d point
  cases side with
  | false =>
    apply Eq.trans (congrArg (fun x => (signedMap f false).value.apply ((component (K := parts source) false).apply x))
      (include_reads X source false point))
    exact (congrArg (signedMap f false).value.apply (atSigned_low_name _ _ source point)).trans
      (congrArg (fun map => map.apply point)
        (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) false ((ends false).change f)))
  | true =>
    apply Eq.trans (congrArg (fun x => (signedMap f true).value.apply ((component (K := parts source) true).apply x))
      (include_reads X source true point))
    exact (congrArg (signedMap f true).value.apply (atSigned_high_name _ _ source point)).trans
      (congrArg (fun map => map.apply point)
        (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) true ((ends true).change f)))

private theorem transported_reads (side : Bool) {d : Nat} (point : (display source).family.total.At d) :
    (component (K := parts target) side).apply ((transported f source target).value.apply point) =
      (signedMap f side).value.apply ((component (K := parts source) side).apply point) := by
  let x := (chart X source).forward.apply point
  have names : (SignatureNativePrefixCodeLineTableMaps.map (model X source) f side).value.apply x = _ :=
    (congrArg (fun map => map.value.apply x) (throughTable_exact f source target side)).symm.trans
      (congrArg (fun raw => (signedMap f side).value.apply ((component (K := parts source) side).apply raw))
        ((chart X source).backward_forward point))
  cases side with
  | false => exact (into_low (model X source) f target x).trans names
  | true => exact (into_high (model X source) f target x).trans names

/-- A canonical arrow needs absolute fillers only at its two objects
    and relative fillers at the actual signed comparison. -/
def arrowUniform (filled : ∀ side,
    UniformFillers (over := matching ((ends side).change f)) Cofibrations.original) :
    UniformFillers (over := matchingMap (actual f source target).native) Cofibrations.original := by
  let sourceChart := chart X source
  let targetChart := chart Y target
  have commutes : (actual f source target).native.value.value.thenMap targetChart.backward =
      sourceChart.backward.thenMap (transported f source target).value :=
    Map.equal_of_apply_eq fun point => (congrArg (fun p => targetChart.backward.apply ((actual f source target).native.value.value.apply p))
      (sourceChart.forward_backward point)).symm
  exact relabelUniform (actual f source target).native.value (transported f source target) sourceChart.symm targetChart.symm
    (Map.equal_of_apply_eq (chart_base_backward X source)) (Map.equal_of_apply_eq (chart_base_backward Y target)) commutes
    (pairUniform (F := parts source) (G := parts target) (signedMap f) (transported f source target)
      (transported_reads f source target)
      (fun side => SignatureNativeCodeLineSignedMatching.uniform (S.change f) side ((ends side).change f) (filled side)))

theorem into_marked (mark : P.Marked f) (relative : ∀ side, Preserves (P := P) (ends side)) :
    Marked P ends (actual f source target) :=
  ⟨mark, ⟨arrowUniform f source target (fun side => Classical.choice (relative side f mark))⟩⟩

end Matching

/-- A single filled endpoint of the actual line suffices. Transport to
    the whole cylinder and pull back along the other literal inclusion. -/
def lineFill (X : Model ends) (lower : Fill (ends := ends) X.old false) (side : Bool) :
    Fill (ends := ends) X.old side := by
  have uniform := reindexUniform X.family ((signed S side).map X.old) (wholeUniform X lower)
  rw [X.atEnd side] at uniform
  exact uniform

private def descendFill {A : Context.{u}} {F G : Fibrant.{u+1,u} A}
    (leg : SignatureNativeUniverseRoofs.Arrow F G)
    (fill : UniformFillers (over := F.family.projection) Cofibrations.original)
    (marked : UniformFillers (over := leg.value) Cofibrations.original) :
    UniformFillers (over := G.family.projection) Cofibrations.original := by
  let sectionOf := marked.contractedFibres
  exact UniformFillers.retract (larger := F.family.projection) {
    intoDomain := sectionOf.centre
    backDomain := leg.value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare point := (leg.over (sectionOf.centre.apply point)).symm.trans
      (congrArg G.family.projection.apply (sectionOf.sectionAt point))
    backSquare := leg.over
    domainCancel := sectionOf.sectionAt
    baseCancel _ := rfl } fill

/-- In the actual line, uniformity of the upper endpoint also implies
    uniformity of the lower endpoint, via the two original marked legs
    representing its original relative transport. -/
def lowerOfUpper (X : Model ends) (upper : Fill (ends := ends) X.old true) :
    Fill (ends := ends) X.old false := by
  let roof := equivalenceRoof (SignatureNativePrefixCodeLineTerminalObstruction.endpointEquivalence X)
  let right := Classical.choice roof.property
  have over : roof.val.right.value.thenMap (((ends true).family X.old).family.projection) =
      roof.val.apex.family.projection := Map.equal_of_apply_eq roof.val.right.over
  exact descendFill roof.val.left (over ▸ right.compose upper) (Classical.choice roof.val.cover)

theorem eitherEndpoint (X : Model ends) :
    Nonempty (Fill (ends := ends) X.old false) ↔ Nonempty (Fill (ends := ends) X.old true) :=
  ⟨fun found => ⟨lineFill X (Classical.choice found) true⟩, fun found => ⟨lowerOfUpper X (Classical.choice found)⟩⟩

section Roofs

variable {start finish : P.models.Obj}
  (sourceFill : ∀ side, Fill (ends := ends) start side)
  (targetFill : ∀ side, Fill (ends := ends) finish side)
  (relative : ∀ side, Preserves (P := P) (ends side))

private abbrev OldRoof (start finish : P.models.Obj) := Cocycle (D := P.models) P.Marked start finish
private abbrev LineRoof (first next : Model ends) := Cocycle (D := category ends) (Marked P ends) first next

/-- Every apex in an outgoing old roof inherits both absolute lifts
    from the reached model, using only the two original marked lifts. -/
def roofApexFill (roof : OldRoof start finish) (side : Bool) : Fill (ends := ends) roof.apex side :=
  sourceUniform (ends side) roof.left (sourceFill side) (Classical.choice (relative side roof.left roof.cover))

private def liftRoof (roof : OldRoof start finish) : LineRoof (model start sourceFill) (model finish targetFill) :=
  let filled := roofApexFill sourceFill relative roof
  ⟨model roof.apex filled, into (model roof.apex filled) roof.left sourceFill,
    into (model roof.apex filled) roof.right targetFill, into_marked roof.left filled sourceFill roof.cover relative⟩

private def liftMove {first next : OldRoof start finish} (move : Cocycle.Refinement P.Marked first next) :
    Cocycle.Refinement (D := category ends) (Marked P ends)
      (liftRoof sourceFill targetFill relative first) (liftRoof sourceFill targetFill relative next) :=
  ⟨into (model first.apex (roofApexFill sourceFill relative first)) move.value (roofApexFill sourceFill relative next),
    into_ext (fills := sourceFill) move.left, into_ext (fills := targetFill) move.right⟩

/-- Lift an entire old roof category while keeping its strict apices,
    original left/right arrows, and arbitrary strict refinements. -/
def liftRoofs : Functor (Cocycle.category (D := P.models) P.Marked start finish)
    (Cocycle.category (D := category ends) (Marked P ends) (model start sourceFill) (model finish targetFill)) where
  obj := liftRoof sourceFill targetFill relative
  map := liftMove sourceFill targetFill relative
  map_id roof := Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    (into_ext (fills := roofApexFill sourceFill relative roof) rfl)
  map_comp {_ _ last} _ _ := Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    (into_ext (fills := roofApexFill sourceFill relative last) rfl)

abbrev readRoofs (first next : Model ends) :=
  render (forget ends) (Marked P ends) P.Marked (fun _ mark => mark.1) first next

theorem liftRoofs_reads :
    (liftRoofs sourceFill targetFill relative).comp (readRoofs (model start sourceFill) (model finish targetFill)) =
      Nerve.identity (Cocycle.category (D := P.models) P.Marked start finish) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- Reading then lifting has a comparison over the identity of each
    actual original roof apex. Its two triangles use the canonical
    target uniqueness, including for arbitrary original refinements. -/
def compareRoofs : Transformation
    (Nerve.identity (Cocycle.category (D := category ends) (Marked P ends) (model start sourceFill) (model finish targetFill)))
    ((readRoofs (model start sourceFill) (model finish targetFill)).comp (liftRoofs sourceFill targetFill relative)) where
  component roof :=
    ⟨into roof.apex (P.models.id roof.apex.old)
        (roofApexFill sourceFill relative ((readRoofs (model start sourceFill) (model finish targetFill)).obj roof)),
      into_ext (fills := sourceFill) (P.models.id_then _),
      into_ext (fills := targetFill) (P.models.id_then _)⟩
  natural {_ last} _ := Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    (into_ext (fills := roofApexFill sourceFill relative
      ((readRoofs (model start sourceFill) (model finish targetFill)).obj last))
      ((P.models.then_id _).trans (P.models.id_then _).symm))

end Roofs

section Initiality

variable {start : P.models.Obj} (sourceFill : ∀ side, Fill (ends := ends) start side)
  (relative : ∀ side, Preserves (P := P) (ends side))
  (covers : HypercoverSystem (D := category ends) (Marked P ends))

/-- Contract the actual outgoing roof nerve to a target with a filled
    lower endpoint. Other earlier models need no absolute lifts. -/
def outgoing (prior : InitialAt (C := P.models) P.Marked start) (target : Model ends)
    (lower : Fill (ends := ends) target.old false) :
    SignatureCocycleNerveInitiality.Contraction
      (Cocycle.category (D := category ends) (Marked P ends) (model start sourceFill) target) := by
  let filled := lineFill target lower
  let canonical := model target.old filled
  let restored := (prior target.old).retractAlong (readRoofs (model start sourceFill) canonical)
    (liftRoofs sourceFill filled relative)
    (.reverse (.step (Nerve.transformationHomotopy (compareRoofs sourceFill filled relative))))
  let collapse := into target (P.models.id target.old) filled
  have marked := SignatureNativePrefixCodeLineCanonicalCollapse.marked target filled collapse rfl
  let change := SignatureRoofPostLocalization.ofInverse (C := category ends) (Marked P ends) (model start sourceFill)
    covers collapse (inverts (D := category ends) (Marked P ends) collapse marked)
  exact restored.retractAlong (post (C := category ends) (Marked P ends) (model start sourceFill) collapse)
    change.back change.before

/-- Test lower endpoint uniformity only where an actual target line
    exists; the reached source gets both original lifts. -/
def initial (prior : InitialAt (C := P.models) P.Marked start)
    (targets : ∀ target : Model ends, Nonempty (Fill (ends := ends) target.old false)) :
    InitialAt (C := category ends) (Marked P ends) (model start sourceFill) :=
  fun target => outgoing sourceFill relative covers prior target (Classical.choice (targets target))

end Initiality

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawNamedCodeIdentity (Checked)

section Installation

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
  (checked : Checked host site first last) (prior : SignatureNativeRawRoofInitiality.Model P)
  (relative : ∀ side, Preserves (P := P) (checked.ends side))

/-- Install the written head while using matching lifts on the old
    marks and a single filled sign at every actual new target. -/
def installNamed
    (start : ∀ side, Fill (ends := checked.ends) prior.object side)
    (targets : ∀ target : Model checked.ends, Nonempty (Fill (ends := checked.ends) target.old false)) :
    SignatureNativeRawRoofInitiality.Model checked.next :=
  ⟨model prior.object start, initial start relative checked.next.hypercovers prior.outgoing targets⟩

theorem installNamed_old
    (start : ∀ side, Fill (ends := checked.ends) prior.object side)
    (targets : ∀ target : Model checked.ends, Nonempty (Fill (ends := checked.ends) target.old false)) :
    (installNamed checked prior relative start targets).object.old = prior.object := rfl

open SignatureMarkedRoofSourceChange (push pull unit)

variable {source : Model checked.ends}

/-- Preserve a supplied whole code line at the reached model. The
    comparison to the canonical line uses an original marked collapse
    and the original source change on every outgoing roof nerve. -/
def installExisting (retains : source.old = prior.object)
    (lower : Fill (ends := checked.ends) source.old false)
    (targets : ∀ target : Model checked.ends, Nonempty (Fill (ends := checked.ends) target.old false)) :
    SignatureNativeRawRoofInitiality.Model checked.next := by
  let filled := lineFill source lower
  let collapse := into source (P.models.id source.old) filled
  have marked := SignatureNativePrefixCodeLineCanonicalCollapse.marked source filled collapse rfl
  let covers := checked.next.hypercovers
  let comparison := initial filled relative covers (retains.symm ▸ prior.outgoing) targets
  refine ⟨source, fun target => ?_⟩
  exact (comparison target).retractAlong
    (push (C := category checked.ends) (Marked P checked.ends) covers collapse marked target)
    (pull (C := category checked.ends) (Marked P checked.ends) covers collapse target)
    (.reverse (.step (Nerve.transformationHomotopy
      (unit (C := category checked.ends) (Marked P checked.ends) covers collapse marked target))))

/-- Global structural uniformity of just the upper written endpoint
    suffices when the reached model already has the original line.
    The lower endpoint need not be uniform at old models lacking a line. -/
def installWithUniformUpper (retains : source.old = prior.object)
    (upper : SignatureNativeCodeProjectionUniform.Modelwise (P := P) (checked.ends true)) :
    SignatureNativeRawRoofInitiality.Model checked.next :=
  installExisting checked prior relative retains (lowerOfUpper source (Classical.choice (upper source.old)))
    (fun target => ⟨lowerOfUpper target (Classical.choice (upper target.old))⟩)

theorem installWithUniformUpper_reads (retains : source.old = prior.object)
    (upper : SignatureNativeCodeProjectionUniform.Modelwise (P := P) (checked.ends true)) :
    (installWithUniformUpper checked prior relative retains upper).object = source := rfl

end Installation

end
end NatCubical.Glue.Sections.SignatureNativeReachableCodeLineInitiality
