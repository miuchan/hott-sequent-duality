import CubicalSignatureNativeVaryingMarkedLineSpans

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSignedSpanCategory

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativeVaryingCodeLineSpans (totalFunctor totalMap endpointArrow endpointMarked endpointTransformation)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection.Localization (descend includeMaps inverts)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)

private abbrev universes (S : Shape P.paths) := (P.adjoinUniverse S).models

/-- A strict span of the two evaluated endpoints at its actual prefix.
    Both legs retain the original relative matching mark. -/
structure Span where
  middle : Model S
  leg : ∀ side, Arrow middle ((ends side).asModel middle.old)
  overId : ∀ side, (leg side).old = P.models.id middle.old
  legMarked : ∀ side, (P.adjoinUniverse S).Marked (leg side)

theorem Span.ext {X Y : Span ends} (middle : X.middle = Y.middle) (legs : HEq X.leg Y.leg) : X = Y := by
  cases X
  cases Y
  cases middle
  cases legs
  rfl

structure Move (first next : Span ends) where
  middle : Arrow first.middle next.middle
  signed : ∀ side,
    (universes S).thenDo middle (next.leg side) =
      (universes S).thenDo (first.leg side) ((ends side).asFunctor.map middle.old)

theorem Move.ext {X Y : Span ends} {f g : Move ends X Y} (agrees : f.middle = g.middle) : f = g := by
  cases f
  cases g
  cases agrees
  rfl

def category : SortCategory.{u+1,u+1} where
  Obj := Span ends
  Hom := Move ends
  id X := ⟨(universes S).id X.middle, fun side => by
    let U := universes S
    let F := (ends side).asFunctor
    change U.thenDo (U.id X.middle) (X.leg side) = U.thenDo (X.leg side) (F.map (P.models.id X.middle.old))
    exact (U.id_then _).trans
      ((U.then_id _).symm.trans (congrArg (U.thenDo (X.leg side)) (F.map_id _).symm))⟩
  thenDo {X _ Z} first next := ⟨(universes S).thenDo first.middle next.middle, fun side => by
    let U := universes S
    let F := (ends side).asFunctor
    change U.thenDo (U.thenDo first.middle next.middle) (Z.leg side) =
      U.thenDo (X.leg side) (F.map (P.models.thenDo first.middle.old next.middle.old))
    exact (U.assoc _ _ _).trans
      ((congrArg (U.thenDo first.middle) (next.signed side)).trans
        ((U.assoc _ _ _).symm.trans
          ((congrArg (fun m => U.thenDo m (F.map next.middle.old)) (first.signed side)).trans
            ((U.assoc _ _ _).trans (congrArg (U.thenDo (X.leg side)) (F.map_comp _ _).symm)))))⟩
  id_then f := Move.ext ends ((universes S).id_then f.middle)
  then_id f := Move.ext ends ((universes S).then_id f.middle)
  assoc f g h := Move.ext ends ((universes S).assoc f.middle g.middle h.middle)

def middle : Functor (category ends) (universes S) where
  obj X := X.middle
  map f := f.middle
  map_id _ := rfl
  map_comp _ _ := rfl

def forget : Functor (category ends) P.models :=
  (middle ends).comp (SignatureNativePrefixUniverseModels.forget S)

abbrev Marked {X Y : Span ends} (f : Move ends X Y) := (P.adjoinUniverse S).Marked f.middle

/-- The chosen whole-trajectory construction acts functorially on
    both endpoints and on the actual varying earlier model. -/
def transport : Functor (SignatureNativePrefixCodeLineModels.category ends) (category ends) where
  obj X := ⟨(totalFunctor ends).obj X, endpointArrow X, fun _ => rfl, endpointMarked X⟩
  map f := ⟨totalMap f, fun side => (endpointTransformation side).natural f⟩
  map_id X := Move.ext ends ((totalFunctor ends).map_id X)
  map_comp f g := Move.ext ends ((totalFunctor ends).map_comp f g)

theorem transport_forget :
    (transport ends).comp (forget ends) = SignatureNativePrefixCodeLineModels.forget ends :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

theorem transport_marked {X Y : SignatureNativePrefixCodeLineModels.Model ends}
    (f : SignatureNativePrefixCodeLineModels.Arrow X Y)
    (mark : SignatureNativeMixedCodeLineExtension.Marked P ends f) :
    Marked ends ((transport ends).map f) :=
  SignatureNativeVaryingMarkedLineSpans.totalMap_marked f mark

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends

private abbrev lineMarks {X Y : (lines ends).Obj} (f : (lines ends).Hom X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f

abbrev LocalizedSpans := GuardedCarrierReflection.Localization.category (D := category ends) (Marked ends)

abbrev LocalizedLines := GuardedCarrierReflection.Localization.category (D := lines ends) (lineMarks ends)

def localizedTransport : Functor (LocalizedLines ends) (LocalizedSpans ends) :=
  descend (D := lines ends) (lineMarks ends)
    ((transport ends).comp (includeMaps (D := category ends) (Marked ends)))
    (fun f mark => inverts (D := category ends) (Marked ends) _ (transport_marked ends f mark))

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSignedSpanCategory
