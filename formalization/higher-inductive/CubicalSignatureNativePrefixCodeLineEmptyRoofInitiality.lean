import CubicalSignatureNativeMixedCodeLineExtension
import CubicalSignatureNativePrefixCodeLineKanRealignment
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEmptyRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativePrefixCodeLineKanRealignment (fibrant atEnd)
open SignatureNativeSignedDisplayRealignment (EndpointIso wholeIso)
open SignatureNativeRawTapeCompiler (Head RepresentedLine)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} (ends : Bool → Endpoint D)

/-- Emptiness of the two actual endpoint totals at the indicated old model. -/
def EmptyEnds (X : P.models.Obj) : Prop :=
  ∀ (side : Bool) {d : Nat}, ((ends side).family X).family.total.At d → False

abbrev EmptyWhole (X : Model ends) : Prop := ∀ {d : Nat}, X.native.total.At d → False

theorem emptyEnds_ofWhole {X : Model ends} (empty : EmptyWhole ends X) : EmptyEnds ends X.old :=
  fun side _ value => empty ((X.includeEnd side).value.apply value)

theorem emptyEnds_along {X Y : P.models.Obj} (f : P.models.Hom X Y) (empty : EmptyEnds ends Y) :
    EmptyEnds ends X := fun side _ value => empty side (((ends side).change f).value.apply value)

section EmptyModel

variable (X : P.models.Obj) (empty : EmptyEnds ends X)

private abbrev displayed := emptyFamily (Cylinder (D.space X))

private def emptyIso (side : Bool) : EndpointIso (displayed X (D := D)).family
    (fun tag => ((ends tag).family X).family) side where
  iso := ⟨⟨fun value => value.2.elim, fun value _ => value.2.elim⟩,
    ⟨fun value => (empty side value).elim, fun value _ => (empty side value).elim⟩,
    fun value => value.2.elim, fun value => (empty side value).elim⟩
  over := Map.equal_of_apply_eq fun value => value.2.elim

/-- An empty cylinder is realigned to the original chosen signed displays
    and Kan operations, including when their codes differ. -/
def emptyModel : Model ends where
  native := ⟨X, fibrant (displayed X (D := D)) (fun side => (ends side).family X) (emptyIso ends X empty)⟩
  atEnd side := atEnd (displayed X (D := D)) (fun tag => (ends tag).family X) (emptyIso ends X empty) side

theorem emptyWhole_model : EmptyWhole ends (emptyModel ends X empty) := fun {_} value =>
  ((wholeIso (displayed X (D := D)).family (fun side => ((ends side).family X).family)
    (emptyIso ends X empty)).backward.apply value).2.elim

end EmptyModel

section Arrows

variable {X Y : Model ends} (empty : EmptyWhole ends X)

/-- A prescribed old arrow has a unique strict whole map out of an
    empty code line. Its signed restrictions are the old endpoint maps. -/
def emptyArrow (f : P.models.Hom X.old Y.old) : Arrow X Y where
  native := ⟨f, ⟨⟨fun value => (empty value).elim, fun value _ => (empty value).elim⟩,
    fun value => (empty value).elim⟩⟩
  atEnd side := Map.equal_of_apply_eq fun value => (emptyEnds_ofWhole ends empty side value).elim

include empty in
theorem emptyArrow_ext {f g : Arrow X Y} (old : f.native.old = g.native.old) : f = g :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun value => (empty value).elim))

variable (P)

/-- The new matching target is empty because it contains an actual
    value of the empty target line. The old mark is the only remaining one. -/
theorem marked_toEmpty (f : Arrow X Y) (emptyTarget : EmptyWhole ends Y) (old : P.Marked f.native.old) :
    Marked P ends f :=
  ⟨old, ⟨{
    lifts := fun _ _ point _ _ => (emptyTarget point.val.1).elim
    natural := fun _ point _ _ _ _ => (emptyTarget point.val.1).elim }⟩⟩

end Arrows

section Roofs

variable (P) (source target : Model ends) (empty : EmptyWhole ends source)

private abbrev OldRoof := Cocycle (D := P.models) P.Marked source.old target.old
private abbrev LineRoof := Cocycle (D := category ends) (Marked P ends) source target

def forgetRoofs := render (forget ends) (Marked P ends) P.Marked (fun _ marked => marked.1) source target

private def liftedModel (roof : OldRoof P ends source target) : Model ends :=
  emptyModel ends roof.apex (emptyEnds_along ends roof.left (emptyEnds_ofWhole ends empty))

private theorem liftedEmpty (roof : OldRoof P ends source target) :
    EmptyWhole ends (liftedModel P ends source target empty roof) := emptyWhole_model _ _ _

private def liftRoof (roof : OldRoof P ends source target) : LineRoof P ends source target :=
  let apex := liftedModel P ends source target empty roof
  let isEmpty : EmptyWhole ends apex := liftedEmpty P ends source target empty roof
  let left : Arrow apex source := emptyArrow ends isEmpty roof.left
  ⟨apex, left, emptyArrow ends isEmpty roof.right, marked_toEmpty P ends left empty roof.cover⟩

private def liftRefinement {first next : OldRoof P ends source target}
    (move : Cocycle.Refinement P.Marked first next) :
    Cocycle.Refinement (D := category ends) (Marked P ends)
      (liftRoof P ends source target empty first) (liftRoof P ends source target empty next) where
  value := emptyArrow ends (liftedEmpty P ends source target empty first) move.value
  left := emptyArrow_ext ends (liftedEmpty P ends source target empty first) move.left
  right := emptyArrow_ext ends (liftedEmpty P ends source target empty first) move.right

/-- Lift the entire earlier roof and its strict refinements by empty
    code lines on the original earlier apices. -/
def liftRoofs : Functor (Cocycle.category (D := P.models) P.Marked source.old target.old)
    (Cocycle.category (D := category ends) (Marked P ends) source target) where
  obj := liftRoof P ends source target empty
  map := liftRefinement P ends source target empty
  map_id roof := Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    (emptyArrow_ext ends (liftedEmpty P ends source target empty roof) rfl)
  map_comp {_ _ _} _ _ := Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    (emptyArrow_ext ends (liftedEmpty P ends source target empty _) rfl)

/-- The lifted roof refines the actual roof over the identity of its
    old apex. Both triangles and naturality use the unique empty map. -/
def comparison : Transformation ((forgetRoofs P ends source target).comp (liftRoofs P ends source target empty))
    (Nerve.identity (Cocycle.category (D := category ends) (Marked P ends) source target)) where
  component roof := by
    let original := (forgetRoofs P ends source target).obj roof
    let apex := liftedModel P ends source target empty original
    let isEmpty : EmptyWhole ends apex := liftedEmpty P ends source target empty original
    exact ⟨emptyArrow ends isEmpty (Y := roof.apex) (P.models.id roof.apex.old),
      emptyArrow_ext ends isEmpty (P.models.id_then _), emptyArrow_ext ends isEmpty (P.models.id_then _)⟩
  natural {first next} edge := by
    apply Cocycle.Refinement.ext (D := category ends) (Marked P ends)
    apply emptyArrow_ext ends (liftedEmpty P ends source target empty ((forgetRoofs P ends source target).obj first))
    change P.models.thenDo edge.value.native.old (P.models.id next.apex.old) =
      P.models.thenDo (P.models.id first.apex.old) edge.value.native.old
    exact (P.models.then_id _).trans (P.models.id_then _).symm

end Roofs

variable (P) in
/-- The comparison works for any chosen line with empty total. -/
def initialOfEmpty (source : Model ends) (prior : InitialAt P.Marked source.old) (empty : EmptyWhole ends source) :
    InitialAt (C := category ends) (Marked P ends) source :=
  fun target => (prior target.old).retract (forgetRoofs P ends source target)
    (liftRoofs P ends source target empty) (comparison P ends source target empty)

variable (P) in
/-- Empty endpoints are needed at the earlier chosen object. Each roof
    has its own apex and the target may have arbitrary signed families. -/
def initial (prior : SignatureNativeRawRoofInitiality.Model P) (empty : EmptyEnds ends prior.object) :
    InitialAt (C := category ends) (Marked P ends) (emptyModel ends prior.object empty) :=
  initialOfEmpty P ends (emptyModel ends prior.object empty) prior.outgoing (emptyWhole_model ends prior.object empty)

/-- Use exactly the signed families installed by the represented line
    head, including endpoints read by a computed code derivation. -/
def representedStep {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {left right : RawTerm}
    (head : RepresentedLine host site left right) (prior : SignatureNativeRawRoofInitiality.Model P)
    (empty : EmptyEnds (lineEnds head.lower.evaluate head.upper.evaluate) prior.object) :
    SignatureNativeRawRoofInitiality.Model (Head.codeLine head).next :=
  ⟨emptyModel _ prior.object empty, initial P _ prior empty⟩

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEmptyRoofInitiality
