import CubicalSignatureNativeVaryingRigidProfileLines
import CubicalSignatureNativeMarkedTransportRowLifts

namespace NatCubical.Glue.Sections.SignatureNativeRigidProfileModels

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan includeFixed)
open SignatureNativeVaryingSpanFixedComparison (readSpan readSpan_install)
open SignatureNativeRigidTransportProfiles (Rigid Profile profile graph graph_profile read_legs)
open SignatureNativeCodeLineFixedFibre (fixedEnds)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SyntacticCwF.Hammock (Marking)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}

/-- Retain both actual earlier endpoint diagrams. Each held model
has vertical endpoint rigidity, while earlier maps can move the
entire fibrant families and their base. -/
structure RigidEndpoints (S : Shape P.paths) where
  entries : Bool → Endpoint S
  rigid : ∀ X : P.models.Obj, Rigid (fixedEnds entries X)

abbrev evaluated (E : RigidEndpoints S) := E.entries

namespace RigidEndpoints

variable (E : RigidEndpoints S)

abbrev change (i : Bool) {X Y : P.models.Obj} (f : P.models.Hom X Y) := (E.entries i).change f
abbrev change_id (i : Bool) (X : P.models.Obj) := (E.entries i).map_id X
abbrev change_comp (i : Bool) {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z) :=
  (E.entries i).map_comp f g

end RigidEndpoints

structure Object (E : RigidEndpoints S) where
  old : P.models.Obj
  profile : Profile (fixedEnds E.entries old)

variable (E : RigidEndpoints S)

/-- The earlier arrow determines both sides. The single remaining
condition is their strict commutation with transport. -/
structure Move (X Y : Object E) where
  old : P.models.Hom X.old Y.old
  square : X.profile.val.value.thenMap (E.change true old).value =
    (E.change false old).value.thenMap Y.profile.val.value

theorem Move.ext {X Y : Object E} {f g : Move E X Y} (same : f.old = g.old) : f = g := by
  cases f
  cases g
  cases same
  rfl

private theorem idSquare (X : Object E) :
    X.profile.val.value.thenMap (E.change true (P.models.id X.old)).value =
      (E.change false (P.models.id X.old)).value.thenMap X.profile.val.value := by
  rw [E.change_id, E.change_id]
  rfl

private theorem composeSquare {X Y Z : Object E} (f : Move E X Y) (g : Move E Y Z) :
    X.profile.val.value.thenMap (E.change true (P.models.thenDo f.old g.old)).value =
      (E.change false (P.models.thenDo f.old g.old)).value.thenMap Z.profile.val.value := by
  rw [E.change_comp, E.change_comp]
  exact (congrArg (fun m => m.thenMap (E.change true g.old).value) f.square).trans
    (congrArg (E.change false f.old).value.thenMap g.square)

def category : SortCategory.{u+1,u+1} where
  Obj := Object E
  Hom := Move E
  id X := ⟨P.models.id X.old, idSquare E X⟩
  thenDo f g := ⟨P.models.thenDo f.old g.old, composeSquare E f g⟩
  id_then f := Move.ext E (P.models.id_then f.old)
  then_id f := Move.ext E (P.models.then_id f.old)
  assoc f g h := Move.ext E (P.models.assoc f.old g.old h.old)

def marks : Marking (category E) where
  weak f := P.Marked f.old
  identity X := P.identityMarked X.old
  compose := P.composeMarked

private abbrev ends := evaluated E
private abbrev spans := SignatureNativeVaryingReedySpans.category (ends E)

/-- Read exact transport on all actual varying span maps, retaining
the earlier arrow, even when neither endpoint map is invertible. -/
def fromSpans : Functor (spans E) (category E) where
  obj X := ⟨X.span.middle.old, profile (readSpan (ends E) X.span) (E.rigid X.span.middle.old)⟩
  map {X Y} f := ⟨f.middle.old, by
    let first := readSpan (ends E) X.span
    let next := readSpan (ends E) Y.span
    have side (i : Bool) : (first.leg i).thenFamily (E.change i f.middle.old) =
        f.middle.value.thenFamily (next.leg i) :=
      FamilyMap.equal_of_value_eq fun p => congrArg (fun a => a.value.value.apply p) (f.signed i).symm
    exact congrArg FamilyMap.value (SignatureNativeRigidTransportProfiles.profileSquare
      (S.change f.middle.old) (fun i => E.change i f.middle.old) first next f.middle.value side (E.rigid X.span.middle.old) (E.rigid Y.span.middle.old))⟩
  map_id _ := Move.ext E rfl
  map_comp _ _ := Move.ext E rfl

private abbrev graphObj (X : Object E) :=
  (includeFixed (ends E) X.old).obj (graph X.profile (E.rigid X.old true))

private def graphMove {X Y : Object E} (f : Move E X Y) : (spans E).Hom (graphObj E X) (graphObj E Y) where
  middle := ⟨f.old, E.change false f.old⟩
  signed side := SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.then_id f.old).trans (P.models.id_then f.old).symm)
    (by cases side
        · rfl
        · exact f.square.symm)

/-- Install the genuine chosen Kan graph at each earlier model.
Its middle action is the original lower endpoint map. -/
def intoSpans : Functor (category E) (spans E) where
  obj := graphObj E
  map := graphMove E
  map_id X := SignatureNativeVaryingSignedSpanCategory.Move.ext _
    (SignatureNativePrefixUniverseModels.Arrow.ext rfl (E.change_id false X.old))
  map_comp f g := SignatureNativeVaryingSignedSpanCategory.Move.ext _
    (SignatureNativePrefixUniverseModels.Arrow.ext rfl (E.change_comp false f.old g.old))

private def spanCollapse (X : JointSpan (ends E)) :
    (spans E).Hom X ((intoSpans E).obj ((fromSpans E).obj X)) where
  middle := X.span.leg false
  signed side := by
    let old := X.span.middle.old
    refine SignatureNativePrefixUniverseModels.Arrow.ext
      (((congrArg (fun t => P.models.thenDo t (P.models.id old)) (X.span.overId false)).trans
        ((P.models.id_then _).trans (P.models.then_id _).symm)).trans
        ((congrArg (fun a => P.models.thenDo a (X.span.leg false).old) (X.span.overId side)).trans
          (congrArg (P.models.thenDo (P.models.id old)) (X.span.overId false))).symm) ?_
    have original := congrArg FamilyMap.value (read_legs (readSpan (ends E) X.span) false (E.rigid old true))
    cases side with
    | false =>
      exact (congrArg (X.span.leg false).value.value.thenMap
        ((congrArg (fun e => (E.change false e).value) (X.span.overId false)).trans (E.change_id false old))).symm
    | true =>
      exact original.trans
        (congrArg (X.span.leg true).value.value.thenMap
          ((congrArg (fun e => (E.change true e).value) (X.span.overId false)).trans (E.change_id true old))).symm

/-- The canonical collapse is strictly natural on all varying
arrows and keeps the actual marked lower leg at each object. -/
def spanUnit : Transformation (Nerve.identity (spans E)) ((fromSpans E).comp (intoSpans E)) where
  component := spanCollapse E
  natural f := SignatureNativeVaryingSignedSpanCategory.Move.ext _ (f.signed false)

theorem spanUnit_marked (X : JointSpan (ends E)) :
    SignatureNativeVaryingSignedSpanCategory.Marked (ends E) ((spanUnit E).component X) :=
  X.span.legMarked false

private theorem graph_reads (X : Object E) : (fromSpans E).obj ((intoSpans E).obj X) = X := by
  cases X with
  | mk old value =>
    apply congrArg (Object.mk old)
    change profile (readSpan (ends E) (SignatureNativeVaryingSpanFixedComparison.install (ends E) old (graph value (E.rigid old true)).span)) (E.rigid old) = value
    exact (congrArg (fun span => profile span (E.rigid old))
      (readSpan_install (P := P) (S := S) (ends E) old (graph value (E.rigid old true)).span)).trans (graph_profile value (E.rigid old true) (E.rigid old))

/-- The other round trip is the identity, including the original
earlier arrow of every comparison. -/
theorem span_round : (intoSpans E).comp (fromSpans E) = Nerve.identity (category E) := by
  refine Functor.ext_pointwise (graph_reads E) ?_
  intro X Y f
  refine moveHeq (graph_reads E X) (graph_reads E Y) ?_
  exact HEq.rfl
where
  moveHeq {X Y X' Y' : Object E} (source : X = X') (target : Y = Y') {f : Move E X Y} {g : Move E X' Y'}
      (same : HEq f.old g.old) : HEq f g := by
    cases source
    cases target
    exact heq_of_eq (Move.ext E (eq_of_heq same))

end
end NatCubical.Glue.Sections.SignatureNativeRigidProfileModels
