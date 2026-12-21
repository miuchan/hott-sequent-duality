import CubicalSignatureNativeCoarseFactorizationContraction
import CubicalSignatureNativeVaryingMarkedTransportRows
import CubicalSignatureRelativeQuillenRealization

namespace NatCubical.Glue.Sections.SignatureNativeCoarseRoofTransportEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (transport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves GuardedCarrierReflection
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialRealization (Realization)
open SignatureCocycleNerveInitiality (Contraction)
open SignatureGraphRoofPostcomparison (render)
open OperationalHypercovers (Cocycle)
open SignatureNativeVaryingMarkedTransportRows (lineMarks spanMarks transport_earlier_marked)
open SignatureNativeCoarseFactorizationEvaluation (Marked)

universe u v w
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (X Y : Model ends)

private abbrev lin := SignatureNativePrefixCodeLineModels.category ends
private abbrev spa := SignatureNativeVaryingReedySpans.category ends
private abbrev L {X Y : Model ends} (f : (lin (ends := ends)).Hom X Y) := (lineMarks ends).weak f
private abbrev W {X Y : (spa (ends := ends)).Obj} (f : (spa (ends := ends)).Hom X Y) := (spanMarks ends).weak f

/-- Map the actual global coarse roofs, retaining both complete
    outgoing arrows and the original earlier mark on the left. -/
abbrev compare :=
  render (transport ends) L W (transport_earlier_marked ends) X Y

variable (roof : Cocycle (D := spa (ends := ends)) W ((transport ends).obj X) ((transport ends).obj Y))

private def targets : Bool → Model ends
  | false => X
  | true => Y

private def routes (i : Bool) : (spa (ends := ends)).Hom roof.apex ((transport ends).obj (targets X Y i)) :=
  match i with
  | false => roof.left
  | true => roof.right

private abbrev Pset := Marked roof.apex (routes X Y roof)
private abbrev Factor := SignatureStrictTransportFactorizations.category (Pset X Y roof)
private abbrev Comma := MarkedComma.category (compare X Y) roof

private def leg (r : (Comma X Y roof).Obj) (i : Bool) : (lin (ends := ends)).Hom r.model.apex (targets X Y i) :=
  match i with
  | false => r.model.left
  | true => r.model.right

private def toObj (r : (Comma X Y roof).Obj) : (Factor X Y roof).Obj :=
  ⟨⟨r.model.apex, r.route.value, leg X Y roof r,
    fun i => match i with
      | false => r.route.left
      | true => r.route.right⟩, r.model.cover⟩

/-- The actual under-comma and the strict factorization category
    read the same two triangles and the same source route. -/
def into : Functor (Comma X Y roof) (Factor X Y roof) where
  obj := toObj X Y roof
  map f := ⟨f.val.value,
    congrArg (fun move => move.value) f.property,
    fun i => match i with
      | false => f.val.left
      | true => f.val.right⟩
  map_id _ := SignatureStrictTransportFactorizations.Move.ext rfl
  map_comp _ _ := SignatureStrictTransportFactorizations.Move.ext rfl

private def fromObj (r : (Factor X Y roof).Obj) : (Comma X Y roof).Obj :=
  ⟨⟨r.val.apex, r.val.leg false, r.val.leg true, r.property⟩,
    ⟨r.val.route, r.val.agrees false, r.val.agrees true⟩⟩

def out : Functor (Factor X Y roof) (Comma X Y roof) where
  obj := fromObj X Y roof
  map f := ⟨⟨f.value, f.side false, f.side true⟩, Cocycle.Refinement.ext W f.route⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem into_out :
    (into X Y roof).comp (out X Y roof) = Nerve.identity _ := rfl

private theorem factorDataExt {r s : (Factor X Y roof).Obj}
    (apex : r.val.apex = s.val.apex) (route : HEq r.val.route s.val.route)
    (outgoing : HEq r.val.leg s.val.leg) : r = s := by
  rcases r with ⟨⟨r, rr, rl, ra⟩, rw⟩
  rcases s with ⟨⟨s, sr, sl, sa⟩, sw⟩
  dsimp at apex route outgoing
  cases apex
  cases route
  cases outgoing
  rfl

private theorem sameLegs (x : (Factor X Y roof).Obj) :
    ((out X Y roof).comp (into X Y roof)).obj x = x :=
  factorDataExt X Y roof rfl HEq.rfl (heq_of_eq (funext fun i => by cases i <;> rfl))

private theorem factorMoveHEq {r s r' s' : (Factor X Y roof).Obj} (first : r = r') (next : s = s')
    {f : (Factor X Y roof).Hom r s} {g : (Factor X Y roof).Hom r' s'}
    (same : HEq f.value g.value) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (SignatureStrictTransportFactorizations.Move.ext (eq_of_heq same))

theorem out_into :
    (out X Y roof).comp (into X Y roof) = Nerve.identity _ :=
  Functor.ext_pointwise (sameLegs X Y roof) (fun {_ _} _ =>
    factorMoveHEq X Y roof (sameLegs X Y roof _) (sameLegs X Y roof _) HEq.rfl)

private def chartInv : Inverse (nativeRealization.nerveFunctor.map (into X Y roof)) := by
  let E := nativeRealization.nerveFunctor
  exact ⟨E.map (out X Y roof),
    (E.map_comp _ _).symm.trans ((congrArg E.map (into_out X Y roof)).trans (E.map_id _)),
    (E.map_comp _ _).symm.trans ((congrArg E.map (out_into X Y roof)).trans (E.map_id _))⟩

/-- Every under-comma of the actual coarse-roof transport has
    contractible realized nerve, with no condition on earlier
    arrows of the refinements or on the right roof leg. -/
def realizedComma : Inverse (nativeRealization.roofPoint (Comma X Y roof)) :=
  nativeRealization.pointNaturality (into X Y roof) ▸
    composeInverse (chartInv X Y roof)
      (SignatureNativeCoarseFactorizationContraction.realizedPoint roof.apex (routes X Y roof) roof.cover)

private def identityComma {D : SortCategory.{u,u}} (x : D.Obj) :
    Contraction (MarkedComma.category (Nerve.identity D) x) := by
  let initial : (MarkedComma.category (Nerve.identity D) x).Obj := ⟨x, D.id x⟩
  exact ⟨initial, .reverse (.step (Nerve.transformationHomotopy {
    component y := ⟨y.route, D.id_then _⟩
    natural f := Subtype.ext ((D.id_then _).trans f.property.symm) }))⟩

private def fromPoints {A D : SortCategory.{u,u}} {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (F : Functor A D)
    (points : ∀ x, Inverse (eval.roofPoint (MarkedComma.category F x))) :
    Inverse (eval.nerveFunctor.map F) := by
  let change : Transformation F (F.comp (Nerve.identity D)) :=
    ⟨fun x => D.id (F.obj x), fun _ => (D.then_id _).trans (D.id_then _).symm⟩
  apply SignatureRelativeQuillenRealization.realizedInverse F (Nerve.identity D) F change eval
  intro x
  let row := MarkedComma.replace F x F change
  exact InvertibleSquare.top ((eval.pointNaturality row).trans (T.then_id _).symm)
    (points x) (eval.nervePoint (identityComma x))
    ⟨T.id _, T.id_then _, T.id_then _⟩

/-- Native transport preserves the realized nerves of the full
    global coarse roof categories, with arbitrary right legs and
    refinements. -/
def realizedInverse : Inverse (nativeRealization.nerveFunctor.map (compare X Y)) :=
  fromPoints nativeRealization (compare X Y) (realizedComma X Y)

end
end NatCubical.Glue.Sections.SignatureNativeCoarseRoofTransportEquivalence
