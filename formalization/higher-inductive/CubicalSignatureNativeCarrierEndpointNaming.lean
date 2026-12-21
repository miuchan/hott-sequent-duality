import CubicalSignatureNativeOpenedMotiveSupport
import CubicalSignatureNativePrefixMemberIdentityPathNames
import CubicalSignatureNativeGuardedWholeFieldPaths

namespace NatCubical.Glue.Sections.SignatureNativeCarrierEndpointNaming

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixPaths (Name)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixNativePullbackDisplays (endpoint motion)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeGuardedWholeFieldPaths (applyPaths_end)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

private abbrev display := native P.paths
private abbrev unpack (X : P.models.Obj) := ((display P).unpack.map X)
private abbrev pack (X : P.models.Obj) := ((display P).pack.map X)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y) {A : Context.{u}}

private def requestUp (request : Request (display P).endpoint f A) :
    Name (P.carrier.map f) (P.carrier.map (P.paths f).left) (P.paths f).indexLine A where
  index := request.base
  value := request.cap.thenMap (unpack P X)
  line := request.full.thenMap (applyPaths (unpack P Y))
  over := (congrArg request.cap.thenMap ((display P).over X)).trans request.cap_over
  starts := (congrArg request.full.thenMap (applyPaths_end (unpack P Y) false)).trans
    ((congrArg (fun named => named.thenMap (unpack P Y)) request.starts).trans
      (congrArg request.cap.thenMap ((display P).unpack.natural f).symm))
  projects := (congrArg (fun named => request.full.thenMap (applyPaths named)) ((display P).over Y)).trans
    request.full_over

private def value (request : Request (display P).endpoint f A) :
    Map A ((display P).endpoint.family (P.paths f).apex).family.total :=
  ((P.paths f).read (requestUp P f request)).thenMap (pack P (P.paths f).apex)

private theorem value_base (request : Request (display P).endpoint f A) :
    (value P f request).thenMap ((display P).endpoint.family (P.paths f).apex).family.projection = request.base :=
  (congrArg ((P.paths f).read (requestUp P f request)).thenMap ((display P).backward_over (P.paths f).apex)).trans
    ((P.paths f).read_index (requestUp P f request))

private theorem value_cap (request : Request (display P).endpoint f A) :
    (value P f request).thenMap ((display P).endpoint.change (P.paths f).left).value = request.cap := by
  have transport := congrArg ((P.paths f).read (requestUp P f request)).thenMap
    ((display P).pack.natural (P.paths f).left)
  exact transport.trans ((congrArg (fun named => named.thenMap (pack P X)) ((P.paths f).read_left (requestUp P f request))).trans
    (Map.equal_of_apply_eq fun point => ((display P).read X).backward_forward (request.cap.apply point)))

private theorem value_full (request : Request (display P).endpoint f A) :
    (value P f request).thenMap ((display P).motions.value f) = request.full := by
  have transport := congrArg ((P.paths f).read (requestUp P f request)).thenMap ((display P).pack.preserves f)
  exact transport.trans ((congrArg (fun named => named.thenMap (applyPaths (pack P Y))) ((P.paths f).read_line (requestUp P f request))).trans
    (Map.equal_of_apply_eq fun point => ((display P).read Y).backward_forward (request.full.apply point)))

private def yoneda {G : Context.{u}} {d : Nat} (point : G.At d) : Map (cubeParameters.{u+1} d) G where
  apply cube := (nameMap point).apply cube.down
  natural cube sub := (nameMap point).natural cube.down sub

private theorem yoneda_then {G H : Context.{u}} {d : Nat} (point : G.At d) (move : Map G H) :
    (yoneda point).thenMap move = yoneda (move.apply point) := by
  apply Map.equal_of_apply_eq
  intro e cube
  rcases cube with ⟨cube⟩
  induction cube using Quot.ind with
  | mk sub => exact (move.natural point sub).symm

private theorem yoneda_generic {G : Context.{u}} {d : Nat} (point : G.At d) :
    (yoneda point).apply ⟨genericCube d⟩ = point :=
  nameMap_generic point

private theorem equal_from_coordinates {d : Nat}
    {a b : ((display P).endpoint.family (P.paths f).apex).family.total.At d}
    (base : ((display P).endpoint.family (P.paths f).apex).family.projection.apply a =
      ((display P).endpoint.family (P.paths f).apex).family.projection.apply b)
    (cap : ((display P).endpoint.change (P.paths f).left).value.apply a =
      ((display P).endpoint.change (P.paths f).left).value.apply b)
    (line : ((display P).motions.value f).apply a = ((display P).motions.value f).apply b) : a = b := by
  let x := (unpack P (P.paths f).apex).apply a
  let y := (unpack P (P.paths f).apex).apply b
  have reads {T : Context.{u}} (map : Map _ T) (same : map.apply x = map.apply y) :
      (yoneda x).thenMap map = (yoneda y).thenMap map :=
    (yoneda_then x map).trans ((congrArg yoneda same).trans (yoneda_then y map).symm)
  have matched : yoneda x = yoneda y :=
    (P.paths f).ext (reads _ (by
      exact (congrArg (fun map => map.apply a) ((display P).over (P.paths f).apex)).trans
        (base.trans (congrArg (fun map => map.apply b) ((display P).over (P.paths f).apex)).symm)))
      (reads _ (by
        exact (congrArg (fun map => map.apply a) ((display P).unpack.natural (P.paths f).left)).trans
          ((congrArg (unpack P X).apply cap).trans
            (congrArg (fun map => map.apply b) ((display P).unpack.natural (P.paths f).left)).symm)))
      (reads _ (by
        exact (congrArg (fun map => map.apply a) ((display P).unpack.preserves f)).trans
          ((congrArg (applyPaths (unpack P Y)).apply line).trans
            (congrArg (fun map => map.apply b) ((display P).unpack.preserves f)).symm)))
  have equal : x = y := (yoneda_generic x).symm.trans
    ((congrArg (fun map => map.apply ⟨genericCube d⟩) matched).trans (yoneda_generic y))
  exact (((display P).read (P.paths f).apex).backward_forward a).symm.trans
    ((congrArg (pack P (P.paths f).apex).apply equal).trans (((display P).read (P.paths f).apex).backward_forward b))

/-- The original strict native carrier names every compatible path request.
    The coordinates are conjugated by its actual small-display isomorphisms. -/
def nativeNaming : Naming (display P).endpoint (display P).motions where
  value := value P
  atBase := value_base P
  atCap := value_cap P
  atFull := value_full P
  ext := equal_from_coordinates P

/-- The terminal native projection has exactly one lift over each cube
    of the same index, using its selected strict section. -/
def nativeSingleton :
    SingletonAlong ((display P).endpoint.family P.terminal.obj).family.projection (Map.identityMap _) where
  chosen point := ⟨(pack P P.terminal.obj).apply (P.terminal.sectionMap.apply point),
    (congrArg (fun map => map.apply (P.terminal.sectionMap.apply point))
      ((display P).backward_over P.terminal.obj)).trans
        (congrArg (fun map => map.apply point) P.terminal.section_over)⟩
  thin {_} _ {first other} firstEq otherEq := by
    let x := (unpack P P.terminal.obj).apply first
    let y := (unpack P P.terminal.obj).apply other
    have equal : (P.carrier.obj P.terminal.obj).projection.value.apply x =
        (P.carrier.obj P.terminal.obj).projection.value.apply y :=
      (congrArg (fun map => map.apply first) ((display P).over P.terminal.obj)).trans
        (firstEq.trans (otherEq.symm.trans
          (congrArg (fun map => map.apply other) ((display P).over P.terminal.obj)).symm))
    have names : x = y :=
      (congrArg (fun map => map.apply x) P.terminal.retract).symm.trans
        ((congrArg P.terminal.sectionMap.apply equal).trans (congrArg (fun map => map.apply y) P.terminal.retract))
    exact (((display P).read P.terminal.obj).backward_forward _).symm.trans
      ((congrArg (pack P P.terminal.obj).apply names).trans (((display P).read P.terminal.obj).backward_forward _))

variable {scope : Scope.{u}} (site : Site P.paths scope)
  (index : Morphism site.input (indices P.paths))

/-- Every map into the actual native carrier on a generated input
    inherits its full naming, matching and terminal-fibre certificate. -/
def certificate : FibreCertificate (P := P) (endpoint index) (motion index) where
  naming := SignatureNativePrefixEndpointNamingSubstitution.naming (display P).endpoint index (display P).motions (nativeNaming P)
  support := SignatureNativeOpenedMotiveSupport.carrierSupport (site := site) index
  terminal := SignatureNativePrefixExternalPiTerminal.reindex _ (nativeSingleton P) (index.map P.terminal.obj)

end
end NatCubical.Glue.Sections.SignatureNativeCarrierEndpointNaming
