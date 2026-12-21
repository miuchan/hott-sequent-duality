import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentMappingFamilies

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativePointedChoiceFilling (Cube maps restrict postcompose)
open SignatureNativePrefixCellAttachment (pushout seed cell glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixSignedClockSystems (ClockCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {S D E P A : Context.{u}} (face : CofibrantParameterFace Cofibrations.original D)
  (boundary : Map (faceContext face) S) (over : Map E A)

abbrev Attachment := pushout (inclusion face) boundary

abbrev seedLeg := seed (inclusion face) boundary
abbrev cellLeg := cell (inclusion face) boundary

private def liftClock (T : Context.{u}) (rank : Nat) : Map (Parameters T rank) (Product T (ClockCube.{u} rank)) :=
  ⟨fun p => (p.1, ⟨p.2⟩), fun _ _ => rfl⟩

private def dropClock (T : Context.{u}) (rank : Nat) : Map (Product T (ClockCube.{u} rank)) (Parameters T rank) :=
  ⟨fun p => (p.1, p.2.down), fun _ _ => rfl⟩

section Cubes

variable {K : Context.{u}} (guard : Map K D) (attach : Map K S)
  {d : Nat} (old : Cube S E d) (fresh : Cube D E d)
  (compatible : (precompose attach E).apply old = (precompose guard E).apply fresh)

/-- Parameterized maps out of a literal attachment extend its two
    component maps along the original attaching boundary. -/
def joinCube : Cube (pushout guard attach) E d :=
  let first := (dropClock S d).thenMap old
  let next := (dropClock D d).thenMap fresh
  let fit : (tensor attach (Map.identityMap (ClockCube.{u} d))).thenMap first =
      (tensor guard (Map.identityMap (ClockCube.{u} d))).thenMap next :=
    congrArg (dropClock K d).thenMap compatible
  (liftClock (pushout guard attach) d).thenMap
    (descendProduct guard attach (ClockCube.{u} d) first next fit)

theorem joinCube_seed : (precompose (seed guard attach) E).apply (joinCube guard attach old fresh compatible) = old :=
  congrArg (liftClock S d).thenMap (descendProduct_seed guard attach (ClockCube.{u} d) _ _ _)

theorem joinCube_cell : (precompose (cell guard attach) E).apply (joinCube guard attach old fresh compatible) = fresh :=
  congrArg (liftClock D d).thenMap (descendProduct_cell guard attach (ClockCube.{u} d) _ _ _)

theorem joinCube_ext {first next : Cube (pushout guard attach) E d}
    (onSeed : (precompose (seed guard attach) E).apply first = (precompose (seed guard attach) E).apply next)
    (onCell : (precompose (cell guard attach) E).apply first = (precompose (cell guard attach) E).apply next) :
    first = next := by
  apply Map.equal_of_apply_eq
  rintro rank ⟨source, parameter⟩
  induction source using Quot.ind with
  | mk site =>
    cases site with
    | inl site => exact congrArg (fun map => map.apply (site, parameter)) onSeed
    | inr site => exact congrArg (fun map => map.apply (site, parameter)) onCell

end Cubes

/-- A parameter gives a named map on the old carrier and a compatible
    square request over its original result base. -/
structure Request (P : Context.{u}) where
  old : Map P (maps S E)
  new : Map P (Goal face over)
  fits : old.thenMap (precompose boundary E) = new.thenMap ⟨fun goal => goal.val.2, fun _ _ => rfl⟩

variable (request : Request face boundary over P)

private def observe : Map (maps (Attachment face boundary) E) (Product (maps S E) (maps D A)) where
  apply map := ((precompose (seedLeg face boundary) E).apply map,
    (postcompose D over).apply ((precompose (cellLeg face boundary) E).apply map))
  natural _ _ := rfl

private def wanted : Map P (Product (maps S E) (maps D A)) where
  apply parameter := (request.old.apply parameter, (request.new.apply parameter).val.1)
  natural parameter sub := Prod.ext (request.old.natural parameter sub)
    (congrArg (fun item => item.val.1) (request.new.natural parameter sub))

/-- An actual full map of the attached carrier under the named old
    map and over the named result base. -/
abbrev Extensions := (observe face boundary over).pullback (wanted face boundary over request)

abbrev Fillings := (corner face over).pullback request.new

private theorem atCorners {d : Nat} (cube : Cube (Attachment face boundary) E d) :
    (precompose (inclusion face) E).apply ((precompose (cellLeg face boundary) E).apply cube) =
      (precompose boundary E).apply ((precompose (seedLeg face boundary) E).apply cube) := by
  apply Map.equal_of_apply_eq
  intro e probe
  exact congrArg (fun site => cube.apply (site, probe.2))
    (congrArg (fun map => map.apply probe.1) (glue (inclusion face) boundary)).symm

def read : Map (Extensions face boundary over request) (Fillings face boundary over request) where
  apply point := ⟨(point.val.1, (precompose (cellLeg face boundary) E).apply point.val.2), by
    apply Subtype.ext
    refine Prod.ext (congrArg Prod.snd point.property) ?_
    exact (atCorners face boundary point.val.2).trans
      ((congrArg (precompose boundary E).apply (congrArg Prod.fst point.property)).trans
        (congrArg (fun map => map.apply point.val.1) request.fits))⟩
  natural _ _ := Subtype.ext rfl

private theorem nameFits {d : Nat} (point : (Fillings face boundary over request).At d) :
    (precompose boundary E).apply (request.old.apply point.val.1) =
      (precompose (inclusion face) E).apply point.val.2 :=
  (congrArg (fun map => map.apply point.val.1) request.fits).trans
    (congrArg (fun goal => goal.val.2) point.property).symm

private abbrev namedCube {d : Nat} (point : (Fillings face boundary over request).At d) :=
  joinCube (inclusion face) boundary (request.old.apply point.val.1) point.val.2 (nameFits face boundary over request point)

private theorem namedCube_seed {d : Nat} (point : (Fillings face boundary over request).At d) :
    (precompose (seedLeg face boundary) E).apply (namedCube face boundary over request point) = request.old.apply point.val.1 :=
  joinCube_seed (inclusion face) boundary _ _ (nameFits face boundary over request point)

private theorem namedCube_cell {d : Nat} (point : (Fillings face boundary over request).At d) :
    (precompose (cellLeg face boundary) E).apply (namedCube face boundary over request point) = point.val.2 :=
  joinCube_cell (inclusion face) boundary _ _ (nameFits face boundary over request point)

def name : Map (Fillings face boundary over request) (Extensions face boundary over request) where
  apply point := ⟨(point.val.1, namedCube face boundary over request point), Prod.ext
    (namedCube_seed face boundary over request point) ((congrArg (postcompose D over).apply (namedCube_cell face boundary over request point)).trans
      (congrArg (fun goal => goal.val.1) point.property))⟩
  natural point sub := by
    apply Subtype.ext
    refine Prod.ext rfl (joinCube_ext (inclusion face) boundary ?_ ?_)
    · exact (congrArg (fun cube => restrict cube sub) (namedCube_seed face boundary over request point)).trans
        ((request.old.natural point.val.1 sub).trans
          (namedCube_seed face boundary over request ((Fillings face boundary over request).restrict point sub)).symm)
    · exact (congrArg (fun cube => restrict cube sub) (namedCube_cell face boundary over request point)).trans
        (namedCube_cell face boundary over request ((Fillings face boundary over request).restrict point sub)).symm

/-- Exact natural comparison of full attachment maps with extensions
    of the original boundary over the entire named parameter family. -/
def iso : Iso (Extensions face boundary over request) (Fillings face boundary over request) where
  forward := read face boundary over request
  backward := name face boundary over request
  backward_forward point := Subtype.ext (Prod.ext rfl (joinCube_ext (inclusion face) boundary
    ((namedCube_seed face boundary over request ((read face boundary over request).apply point)).trans
      (congrArg Prod.fst point.property).symm)
    (namedCube_cell face boundary over request ((read face boundary over request).apply point))))
  forward_backward point := Subtype.ext (Prod.ext rfl (namedCube_cell face boundary over request point))

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentMappingFamilies
