import CubicalSignatureNativePrefixNamedBoundaryRectification
import CubicalSignatureNativeGuardedCellCornerKan

namespace NatCubical.Glue.Sections.SignatureNativePathLiftSpans

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers ContractedFibres)
open CubicalMaps (Iso)

universe u

variable {P E D : Context.{u}} (f : Map E D) (line : NamedLine P D)

abbrev baseLine : Map P (paths D) := ⟨line.value, line.natural⟩

/-- Whole lifts retain both the named exterior parameter and the entire
    lift of the prescribed path, in the original presheaves. -/
abbrev Lifts := (applyPaths f).pullback (baseLine line)

abbrev End (side : Bool) := f.pullback (line.endpoint side)

variable {Q : Context.{u}} (change : Map Q P)

/-- Substituting the exterior parameters pulls back the literal endpoint
    fibre, retaining both its original witness and reindexed parameter. -/
def substituteEndIso (side : Bool) : Iso (End f (line.substitute change) side)
    (((f.pullbackProjection (line.endpoint side))).pullback change) where
  forward := ⟨fun value => ⟨(value.val.1, ⟨(change.apply value.val.1, value.val.2), value.property⟩), rfl⟩,
    fun value sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (change.natural value.val.1 sub) rfl)))⟩
  backward := ⟨fun value => ⟨(value.val.1, value.val.2.val.2), value.val.2.property.trans
    (congrArg (line.endpoint side).apply value.property)⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward value := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext value.property.symm rfl)))

def atEnd (side : Bool) : Map (Lifts f line) (End f line side) where
  apply pair := ⟨(pair.val.1, (endpoint E side).apply pair.val.2),
    ((f.natural pair.val.2 (CubeSub.close side)).symm.trans
      (congrArg (fun path => D.restrict path (CubeSub.close side)) pair.property)).trans (line.end_at pair.val.1 side)⟩
  natural pair sub := Subtype.ext (Prod.ext rfl ((endpoint E side).natural pair.val.2 sub))

private def orient (X : Context.{u}) (side : Bool) : Map (paths X) (paths X) :=
  if side then ⟨fun {d} value => X.restrict value (reverseLineSub d), fun value sub => restrict_reverseLine_lift _ value sub⟩
  else Map.identityMap _

private theorem orient_apply {X Y : Context.{u}} (g : Map X Y) (side : Bool) {d : Nat}
    (value : X.At (d+1)) :
    g.apply ((orient X side).apply (d := d) value) = (orient Y side).apply (d := d) (g.apply value) := by
  cases side
  · rfl
  · exact (g.natural value (reverseLineSub d)).symm

private theorem orient_lower (X : Context.{u}) (side : Bool) {d : Nat} (value : X.At (d+1)) :
    (endpoint X false).apply ((orient X side).apply (d := d) value) = (endpoint X side).apply value := by
  cases side
  · rfl
  · exact restrict_reverseLine_close X value false

private theorem orient_involutive (X : Context.{u}) (side : Bool) {d : Nat} (value : X.At (d+1)) :
    (orient X side).apply ((orient X side).apply (d := d) value) = value := by
  cases side
  · rfl
  · exact restrict_reverseLine_twice X value

private def request (side : Bool) : Map (End f line side) ((endpoint D false).pullback f) where
  apply pair := ⟨(pair.val.2, (orient D side).apply (line.value pair.val.1)),
    ((orient_lower D side (line.value pair.val.1)).trans (line.end_at pair.val.1 side)).trans pair.property.symm⟩
  natural pair sub := Subtype.ext (Prod.ext rfl
    (((orient D side).natural (line.value pair.val.1) sub).trans
      (congrArg (orient D side).apply (line.natural pair.val.1 sub))))

private abbrev compat (side : Bool) := (relativeLower f).pullback (request f line side)

private def pack (side : Bool) : Map (Lifts f line) (compat f line side) where
  apply p := ⟨((atEnd f line side).apply p, (orient E side).apply p.val.2), Subtype.ext
    (Prod.ext (orient_lower E side p.val.2)
      ((orient_apply f side p.val.2).trans (congrArg (orient D side).apply p.property)))⟩
  natural p sub := Subtype.ext (Prod.ext ((atEnd f line side).natural p sub) ((orient E side).natural p.val.2 sub))

private def unpack (side : Bool) : Map (compat f line side) (Lifts f line) where
  apply p := ⟨(p.val.1.val.1, (orient E side).apply p.val.2),
    ((orient_apply f side p.val.2).trans
      (congrArg (orient D side).apply (congrArg (fun entry => entry.val.2) p.property))).trans
        (orient_involutive D side (line.value p.val.1.val.1))⟩
  natural p sub := Subtype.ext (Prod.ext rfl ((orient E side).natural p.val.2 sub))

private theorem unpack_end (side : Bool) (p : (compat f line side).At d) :
    (atEnd f line side).apply ((unpack f line side).apply p) = p.val.1 :=
  Subtype.ext (Prod.ext rfl
    (((orient_lower E side ((orient E side).apply p.val.2)).symm.trans
      (congrArg (endpoint E false).apply (orient_involutive E side p.val.2))).trans
        (congrArg (fun entry => entry.val.1) p.property)))

private theorem unpack_pack (side : Bool) (p : (Lifts f line).At d) :
    (unpack f line side).apply ((pack f line side).apply p) = p :=
  Subtype.ext (Prod.ext rfl (orient_involutive E side p.val.2))

/-- Both endpoint observations of the whole lift are pullbacks of
    relative lower-endpoint lifting, after orientation reversal at one. -/
def endpointChart (side : Bool) : Iso (Lifts f line) (compat f line side) where
  forward := pack f line side
  backward := unpack f line side
  backward_forward := unpack_pack f line side
  forward_backward p := Subtype.ext (Prod.ext (unpack_end f line side p) (orient_involutive E side p.val.2))

def uniform (kan : Kan Cofibrations.original f) (side : Bool) :
    UniformFillers (over := atEnd f line side) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeLower f).pullbackProjection (request f line side))
    { intoDomain := pack f line side
      backDomain := unpack f line side
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := unpack_end f line side
      domainCancel := unpack_pack f line side
      baseCancel := fun _ => rfl }
    ((relativeLowerUniform f kan).pullback (request f line side))

/-- A natural section and a vertical contraction on every strict fibre
    of each endpoint map of the whole lift span. -/
def contracted_ends (kan : Kan Cofibrations.original f) (side : Bool) : ContractedFibres (atEnd f line side) :=
  (uniform f line kan side).contractedFibres

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixDerivedArityReplacement (Model)
open SignatureNativePrefixNamedBoundaryRectification (lower_fibration lower_weak)
open SignatureNativePrefixTestEndpointCorner (TestLifting)

theorem chosen_weak_ends {test : Tests.{u}} (laws : Laws test) (kan : Kan Cofibrations.original f) (side : Bool) :
    test.weak (atEnd f line side) := by
  let projection := atEnd f line side
  let contraction := contracted_ends f line kan side
  let homotopy : RelativeMapHomotopy projection projection :=
    ⟨contraction.line, contraction.overLine, contraction.natural⟩
  have start : (homotopy.atEnd false).value = projection.thenMap contraction.centre :=
    Map.equal_of_apply_eq contraction.lower
  have finish : (homotopy.atEnd true).value = Map.identityMap _ :=
    Map.equal_of_apply_eq contraction.upper
  have sectionEq : contraction.centre.thenMap projection = Map.identityMap _ :=
    Map.equal_of_apply_eq contraction.sectionAt
  exact laws.inverseWeak projection contraction.centre
    (start ▸ (laws.sameCylinder homotopy).mpr (finish.symm ▸ laws.identity _)) (sectionEq.symm ▸ laws.identity _)

def TrivialFibrationPullback (test : Tests.{u}) : Prop :=
  ∀ {S T B : Context.{u}} (projection : Map S B) (change : Map T B),
    test.relative projection → test.weak projection → test.weak (projection.pullbackProjection change)

/-- Under the ambient test laws the two endpoint maps of the complete
    lift span are weak equivalences. This compares the full lift spaces. -/
theorem weak_ends {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) (model : Model test)
    (lifting : TestLifting test) (pullback : TrivialFibrationPullback test) (fib : test.relative f) (side : Bool) :
    test.weak (atEnd f line side) := by
  let chart := endpointChart f line side
  have backward : chart.forward.thenMap chart.backward = Map.identityMap _ := Map.equal_of_apply_eq chart.backward_forward
  have forward : chart.backward.thenMap chart.forward = Map.identityMap _ := Map.equal_of_apply_eq chart.forward_backward
  have weakChart := laws.inverseWeak chart.forward chart.backward
    (backward.symm ▸ laws.identity _) (forward.symm ▸ laws.identity _)
  exact proper.compose chart.forward ((relativeLower f).pullbackProjection (request f line side)) weakChart
    (pullback (relativeLower f) (request f line side) (lower_fibration f proper model lifting fib)
      (lower_weak f laws proper model))

end NatCubical.Glue.Sections.SignatureNativePathLiftSpans
