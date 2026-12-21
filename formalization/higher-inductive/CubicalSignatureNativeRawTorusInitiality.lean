import CubicalSignatureNativeSmallAttachmentRelativeInitiality
import CubicalSignatureNativeRawTorusProduct

namespace NatCubical.Glue.Sections.SignatureNativeRawTorusInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Localized free localizedInitial)
open SignatureNativePrefixRelativeMapSpaces (Product fst tensor)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativePathInputRule (Clock)
open SignatureNativeRawTorusProduct (Torus Circle clock clock_surjective productIso
  firstLoop secondLoop square kFace jFace square_k square_j)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths)

/-- The literal raw torus is attached over every parameter of the
    earlier arity. Moving an earlier model changes those parameters. -/
def attached : Attachment arity where
  total X := Product (arity.space X) Torus.{u}
  project X := fst (arity.space X) Torus.{u}
  map f := ⟨tensor (arity.change f) (Map.identityMap _), fun _ => rfl⟩
  map_id X := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.change_id X)) rfl
  map_comp f g := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point.1) (arity.change_comp f g)) rfl

theorem clockSmall : Small.{u} Clock.{u} := fun d =>
  ⟨⟨ULift.{u,0} ((representable 1).At d), fun code => ⟨code.down⟩, fun point => ⟨⟨point.down⟩, rfl⟩⟩⟩

theorem circleSmall : Small.{u} Circle.{u} := fun d =>
  SmallAt.of_surjective (@clock.{u}.apply d) (clock_surjective d) (clockSmall d)

theorem torusSmall : Small.{u} Torus.{u} := fun d =>
  SmallAt.of_surjective (@productIso.{u}.backward.apply d) (fun point => ⟨_, productIso.backward_forward point⟩)
    ((circleSmall d).product (circleSmall d))

theorem attachedSmall (X : P.models.Obj) (small : Small.{u} (arity.space X)) : Small.{u} ((attached arity).total X) :=
  fun d => (small d).product (torusSmall d)

variable {arity}

def readGenerator {K : Context.{u}} (X : Model (attached arity)) (generator : Map K Torus.{u}) :
    Map (Product (arity.space X.old) K) X.total :=
  (tensor (Map.identityMap _) generator).thenMap X.name.value

theorem signed_k (X : Model (attached arity)) (side : Bool) :
    (tensor (Map.identityMap _) (kFace side)).thenMap (readGenerator X square) = readGenerator X firstLoop :=
  congrArg (fun generator => readGenerator X generator) (square_k side)

theorem signed_j (X : Model (attached arity)) (side : Bool) :
    (tensor (Map.identityMap _) (jFace side)).thenMap (readGenerator X square) = readGenerator X secondLoop :=
  congrArg (fun generator => readGenerator X generator) (square_j side)

theorem arrow_reads {X Y : Model (attached arity)} (f : Arrow X Y) {K : Context.{u}} (generator : Map K Torus.{u}) :
    (readGenerator X generator).thenMap f.value =
      (tensor (arity.change f.old) (Map.identityMap K)).thenMap (readGenerator Y generator) :=
  congrArg (tensor (Map.identityMap (arity.space X.old)) generator).thenMap f.reads

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (seed : P.models.Obj)

def model : Seeded (attached arity) seed := free (attached arity) seed base (attachedSmall arity seed (base seed))

/-- The raw torus has a small native realization with the whole four
    signed boundary maps. Its relative free property holds after
    localizing models with their specified earlier seed arrows. -/
def initial : Initial (D := Localized (attached arity) seed) (model base seed) :=
  localizedInitial (attached arity) seed base (attachedSmall arity seed (base seed))

end
end NatCubical.Glue.Sections.SignatureNativeRawTorusInitiality
