import CubicalSignatureNativeCheckedTwoPointsFree
import CubicalSignatureNativeCodeLineTransportSpans
import CubicalSignatureNativeSignedDisplayRealignment
import CubicalSignatureRankedSectionedRoofEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteCodeLineObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativePrefixCodeLinePairPath (includeEnd_eq)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedTwoPointsFree (labels label)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeLinePathSpans (displayed trajectory projection map map_endpoint_value)
open SignatureNativeSignedDisplayRealignment (EndpointIso fibrant fibrant_atEnd wholeIso prescribedInclude prescribedInclude_exact)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureRankedSectionedRoofNerve (discrete)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (paths : Paths carrier)
  (A : Context.{u})

/-- Both evaluated endpoints are the very same discrete Boolean family. -/
def ends : Bool → Endpoint (external paths A) := fun _ =>
  { family := fun _ => labels A
    change := fun _ => FamilyMap.identityFamily _
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

variable {paths A}

private abbrev Span (X : Model (ends paths A)) := (displayed (clock A) X.family).total

private theorem endpointFamily (X : Model (ends paths A)) (side : Bool) :
    (clock A).endType X.family side = labels A :=
  (congrArg X.family.reindex (clock_endpoint A side)).trans (X.atEnd side)

private def endRead (X : Model (ends paths A)) (side : Bool) : Map (Span X) (labels A).family.total :=
  (projection (clock A) X.family side).value.thenMap (readSame (endpointFamily X side).symm)

private theorem castIncludes {K : Context.{u}} (F : Fibrant.{u+1,u} K) {first next : Map A K}
    (agrees : first = next) (ending : Fibrant.{u+1,u} A) (endEq : F.reindex next = ending) :
    (readSame (((congrArg F.reindex agrees).trans endEq).symm)).thenMap
      (F.family.realizedMap next (congrArg Fibrant.family endEq)).value =
      (F.family.reindexFamilyMap first).value := by
  cases agrees
  cases endEq
  rfl

private theorem endpoint_read (X : Model (ends paths A)) (side : Bool) :
    (readSame (endpointFamily X side).symm).thenMap (X.includeEnd side).value =
      ((clock A).endInclude X.family side).value := by
  exact (congrArg (fun (f : FamilyMap (labels A).family.projection X.native.projection (endpointMap A side)) =>
    (readSame (endpointFamily X side).symm).thenMap f.value)
    (includeEnd_eq X side)).trans (castIncludes X.family (clock_endpoint A side) _ (X.atEnd side))

private theorem include_read (X : Model (ends paths A)) (side : Bool) {d : Nat} (p : (Span X).At d) :
    (X.includeEnd side).value.apply ((endRead X side).apply p) =
      X.native.total.restrict ((trajectory (clock A) X.family).apply p) (CubeSub.close side) :=
  (congrArg (fun (f : Map ((clock A).endType X.family side).family.total X.native.total) =>
    f.apply ((projection (clock A) X.family side).value.apply p)) (endpoint_read X side)).trans
    (SignatureNativeLinePathSpans.atEnd_value (clock A) X.family side p)

private def lower (X : Model (ends paths A)) (point : A.At 0) :=
  (readSame (endpointFamily X false)).apply ((label A false).apply point)

private abbrev contraction (X : Model (ends paths A)) :=
  (SignatureNativeLinePathSpans.uniform (clock A) X.family false).contractedFibres

private def chosen (X : Model (ends paths A)) (point : A.At 0) : (Span X).At 0 :=
  (contraction X).centre.apply (lower X point)

private theorem read_cancel (first next : Fibrant.{u+1,u} A) (same : first = next) {d : Nat}
    (point : next.family.total.At d) : (readSame same.symm).apply ((readSame same).apply point) = point := by
  cases same
  rfl

private theorem chosen_lower (X : Model (ends paths A)) (point : A.At 0) :
    (endRead X false).apply (chosen X point) = (label A false).apply point :=
  (congrArg (readSame (endpointFamily X false).symm).apply ((contraction X).sectionAt (lower X point))).trans
    (read_cancel _ _ (endpointFamily X false) _)

/-- Transport is read as the upper Boolean label of a whole lift from
    the lower false label, with no choice of a code representation. -/
def transportBit (X : Model (ends paths A)) (point : A.At 0) : Bool :=
  ((endRead X true).apply (chosen X point)).2.down

private theorem contraction_bit (X : Model (ends paths A)) (p : (Span X).At 0) :
    ((endRead X true).apply p).2.down =
      ((endRead X true).apply ((contraction X).centre.apply ((projection (clock A) X.family false).value.apply p))).2.down := by
  let read := endRead X true
  let line := (contraction X).line p
  have atFace (side : Bool) : (read.apply ((Span X).restrict line (CubeSub.close side))).2.down =
      (read.apply line).2.down :=
    (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) (read.natural line (CubeSub.close side))).symm
  exact ((congrArg (fun cube : (Span X).At 0 => (read.apply cube).2.down) ((contraction X).upper p)).symm.trans
    (atFace true)).trans ((atFace false).symm.trans
      (congrArg (fun cube : (Span X).At 0 => (read.apply cube).2.down) ((contraction X).lower p)))

private theorem bit_of_lift (X : Model (ends paths A)) (point : A.At 0) (p : (Span X).At 0)
    (known : (endRead X false).apply p = (label A false).apply point) :
    ((endRead X true).apply p).2.down = transportBit X point := by
  have atLower : (projection (clock A) X.family false).value.apply p = lower X point := by
    change (readSame (endpointFamily X false).symm).apply
      ((projection (clock A) X.family false).value.apply p) = _ at known
    exact (read_cancel _ _ (endpointFamily X false).symm _).symm.trans (congrArg (readSame (endpointFamily X false)).apply known)
  exact (contraction_bit X p).trans (congrArg
    (fun point => ((endRead X true).apply ((contraction X).centre.apply point)).2.down) atLower)

private def wholeMap {X Y : Model (ends paths A)} (f : Arrow X Y) :
    SignatureNativeUniverseRoofs.Arrow X.family Y.family :=
  ⟨f.native.value.value, f.native.value.over⟩

private theorem include_injective (X : Model (ends paths A)) (side : Bool) {d : Nat}
    {v w : (labels A).family.total.At d}
    (same : (X.includeEnd side).value.apply v = (X.includeEnd side).value.apply w) : v = w := by
  apply (X.includeEnd_lift side).ext _ same
  exact congrArg Prod.fst (((X.includeEnd side).over v).symm.trans
    ((congrArg X.native.projection.apply same).trans ((X.includeEnd side).over w)))

private theorem map_read {X Y : Model (ends paths A)} (f : Arrow X Y) (side : Bool) (p : (Span X).At 0) :
    (endRead Y side).apply ((map (clock A) (wholeMap f)).value.apply p) = (endRead X side).apply p := by
  apply include_injective Y side
  refine (include_read Y side ((map (clock A) (wholeMap f)).value.apply p)).trans ?_
  refine ((SignatureNativeLinePathSpans.map_endpoint_value (clock A) (wholeMap f) side p).trans ?_)
  have old := congrArg (fun (m : Map ((clock A).endType X.family side).family.total X.native.total) =>
    m.apply ((projection (clock A) X.family side).value.apply p)) (endpoint_read X side)
  exact (congrArg (wholeMap f).value.apply old.symm).trans
    (congrArg (fun m => m.apply ((endRead X side).apply p)) (f.atEnd side))

/-- A strict arrow preserving the two evaluated endpoint inclusions
    preserves the discrete transport bit. -/
theorem transportBit_natural {X Y : Model (ends paths A)} (f : Arrow X Y) (point : A.At 0) :
    transportBit X point = transportBit Y point :=
  let lift := (map (clock A) (wholeMap f)).value.apply (chosen X point)
  (congrArg (fun cube : (labels A).family.total.At 0 => cube.2.down) (map_read f true (chosen X point))).symm.trans
    (bit_of_lift Y point lift ((map_read f false (chosen X point)).trans (chosen_lower X point)))

private def permute (twist bit : Bool) : Bool := if twist then !bit else bit

private theorem permute_twice (twist bit : Bool) : permute twist (permute twist bit) = bit := by
  cases twist <;> cases bit <;> rfl

private abbrev original (A : Context.{u}) := labels (Cylinder A)
private abbrev prescribed (A : Context.{u}) (_ : Bool) := labels A

private def signedIso (A : Context.{u}) (twist side : Bool) :
    EndpointIso (original A).family (fun tag => (prescribed A tag).family) side where
  iso := {
    forward := ⟨fun point => ⟨point.1, ⟨permute (twist && side) point.2.down⟩⟩, fun _ _ => rfl⟩
    backward := ⟨fun point => ⟨point.1, ⟨permute (twist && side) point.2.down⟩⟩, fun _ _ => rfl⟩
    backward_forward point := Sigma.ext rfl (heq_of_eq (congrArg ULift.up (permute_twice (twist && side) point.2.down)))
    forward_backward point := Sigma.ext rfl (heq_of_eq (congrArg ULift.up (permute_twice (twist && side) point.2.down))) }
  over := rfl

private theorem signed_preserves (A : Context.{u}) (twist side : Bool) :
    (signedIso A twist side).backwardFamily.Preserves (labels A).kan
      ((original A).reindex (endpointMap A side)).kan := by
  intro d box allowed
  let face := endpointMap A side
  let back := (signedIso A twist side).backwardFamily
  let original := original A
  let reindexed := original.reindex face
  let mapped := back.mapBox box
  apply (original.family.reindexLift face).ext
  · exact (back.over _).trans
      (((labels A).kan.atUpper box allowed).trans (reindexed.kan.atUpper mapped allowed).symm)
  · refine Eq.trans ?_ (original.reindex_preserves face mapped allowed).symm
    exact Sigma.ext (face.natural box.parameter (CubeSub.close true)).symm HEq.rfl

/-- Relabel the upper signed display by the chosen Boolean permutation.
    The two signed endpoint types and Kan operations stay identical. -/
def turned (old : C.Obj) (twist : Bool) : Model (ends paths A) where
  native := ⟨old, fibrant (original A) (fun side => (prescribed A side).family) (signedIso A twist)⟩
  atEnd side := fibrant_atEnd (original A) (prescribed A) (signedIso A twist) side (signed_preserves A twist side)

private abbrev chart (A : Context.{u}) (twist : Bool) :=
  wholeIso (original A).family (fun side => (prescribed A side).family) (signedIso A twist)

private theorem realizedByCast {K : Context.{u}} (F : Displayed.{u+1,u} K) (change : Map A K)
    {G : Displayed.{u+1,u} A} (same : F.reindex change = G) :
    F.realizedMap change same = cast (congrArg (fun display => FamilyMap display.projection F.projection change) same)
      (F.reindexFamilyMap change) := by
  cases same
  rfl

private theorem turnedInclude (old : C.Obj) (twist side : Bool) :
    ((turned (paths := paths) (A := A) old twist).includeEnd side).value =
      (prescribedInclude (original A).family (fun tag => (prescribed A tag).family) (signedIso A twist) side).value :=
  let X := turned (paths := paths) (A := A) old twist
  congrArg FamilyMap.value ((includeEnd_eq X side).trans
    ((realizedByCast X.family.family (endpointMap A side) (congrArg Fibrant.family (X.atEnd side))).trans
      (prescribedInclude_exact (original A).family (fun tag => (prescribed A tag).family) (signedIso A twist) side).symm))

private theorem turned_bit (old : C.Obj) (twist side : Bool) {d : Nat}
    (p : (labels A).family.total.At d) :
    ((chart A twist).backward.apply (((turned (paths := paths) (A := A) old twist).includeEnd side).value.apply p)).2.down =
      permute (twist && side) p.2.down := by
  let X := turned (paths := paths) (A := A) old twist
  refine (congrArg (fun (m : Map (labels A).family.total X.native.total) =>
    ((chart A twist).backward.apply (m.apply p)).2.down) (turnedInclude old twist side)).trans ?_
  exact congrArg (fun q : (original A).family.total.At d => q.2.down)
    ((chart A twist).backward_forward ⟨(endpointMap A side).apply p.1, ⟨permute (twist && side) p.2.down⟩⟩)

/-- Identity and transposition cylinders are distinguished by their
    actual transport with both signed labels held fixed. -/
theorem turned_transport (old : C.Obj) (twist : Bool) (point : A.At 0) :
    transportBit (turned (paths := paths) old twist) point = twist := by
  let X := turned (paths := paths) (A := A) old twist
  let p := chosen X point
  let line := (trajectory (clock A) X.family).apply p
  let oldMap := (chart A twist).backward
  have atSide (side : Bool) : permute (twist && side) ((endRead X side).apply p).2.down = (oldMap.apply line).2.down := by
    refine (turned_bit (paths := paths) old twist side ((endRead X side).apply p)).symm.trans ?_
    have face : oldMap.apply ((X.includeEnd side).value.apply ((endRead X side).apply p)) =
        (original A).family.total.restrict (oldMap.apply line) (CubeSub.close side) :=
      (congrArg oldMap.apply (include_read X side p)).trans (oldMap.natural line (CubeSub.close side)).symm
    exact congrArg (fun q : (original A).family.total.At 0 => q.2.down) face
  have zero : permute (twist && false) false = false := by cases twist <;> rfl
  have bit : permute (twist && true) (transportBit X point) = false :=
    (atSide true).trans ((atSide false).symm.trans
      ((congrArg (fun q : (labels A).family.total.At 0 => permute (twist && false) q.2.down)
        (chosen_lower X point)).trans zero))
  change transportBit X point = twist
  cases twist with
  | false => exact bit
  | true => cases eq : transportBit X point <;> simp [permute, eq] at bit ⊢

private def transportFunctor (point : A.At 0) : Functor (category (ends paths A)) (discrete Bool) where
  obj X := transportBit X point
  map f := ⟨transportBit_natural f point⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def discreteInverse {first next : Bool} (f : (discrete Bool).Hom first next) : Inverse (E := discrete Bool) f :=
  ⟨⟨f.down.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Every strict arrow preserves the Boolean transport, so the invariant
    continues to any marked localization of this code-line category. -/
def localizedTransport (point : A.At 0) (mark : ∀ {X Y : Model (ends paths A)}, Arrow X Y → Prop) :
    Functor (Localization.category (D := category (ends paths A)) mark) (discrete Bool) :=
  Localization.descend mark (transportFunctor point) (fun f _ => discreteInverse ((transportFunctor point).map f))

/-- At inhabited discrete endpoints, compatibility of the chosen signed
    displays alone does not imply local initiality. Already the ordinary
    localization cannot have an object reaching both transport choices. -/
theorem no_weakly_initial (old : C.Obj) (point : A.At 0)
    (mark : ∀ {X Y : Model (ends paths A)}, Arrow X Y → Prop) :
    ¬ ∃ source : Model (ends paths A), ∀ target : Model (ends paths A),
      Nonempty ((Localization.category (D := category (ends paths A)) mark).Hom source target) := by
  rintro ⟨source, outgoing⟩
  obtain ⟨left⟩ := outgoing (turned (paths := paths) old false)
  obtain ⟨right⟩ := outgoing (turned (paths := paths) old true)
  let F := localizedTransport point mark
  have same := (F.map left).down.symm.trans (F.map right).down
  exact Bool.noConfusion ((turned_transport (paths := paths) old false point).symm.trans
    (same.trans (turned_transport (paths := paths) old true point)))

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteCodeLineObstruction
