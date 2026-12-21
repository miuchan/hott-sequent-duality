import CubicalSignatureNativeMemberProofMatchingGraph

namespace NatCubical.Glue.Sections.SignatureNativeIndexedMemberProofGraph

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D S : Shape P.paths}

/-- The proof coordinate lies in an evaluated dependent arity over the
    original argument. Its read retains that argument. -/
structure Read (over : Morphism D S) (X : Model S) where
  name : Map X.total (D.space X.old)
  parameter : name.thenMap (over.map X.old) = X.projection

section Display

variable {over : Morphism D S} {X : Model S} (read : Read over X)

private abbrev localFamily := X.family.family.reindex (over.map X.old)
private abbrev localRead := X.family.family.reindexFamilyMap (over.map X.old)
private abbrev localLift := X.family.family.reindexLift (over.map X.old)

private abbrev readLocal := (localRead (over := over) (X := X)).value.thenMap read.name

private abbrev Fibre {d : Nat} (point : (D.space X.old).At d) :=
  {value : (localFamily (over := over) (X := X)).fibre point // (readLocal read).apply ⟨point, value⟩ = point}

private theorem fibre_ext {d : Nat} {first last : (D.space X.old).At d} (same : first = last)
    {a : Fibre read first} {b : Fibre read last} (value : HEq a.val b.val) : HEq a b := by
  cases same
  exact heq_of_eq (Subtype.ext (eq_of_heq value))

/-- Store the original small member at its exact dependent proof name. -/
def displayed : Displayed.{u+1,u} (D.space X.old) where
  fibre := Fibre read
  restrict {_ _ p} value sub :=
    ⟨(localFamily (over := over) (X := X)).restrict value.val sub,
      ((readLocal read).natural ⟨p, value.val⟩ sub).symm.trans
        (congrArg (fun name => (D.space X.old).restrict name sub) value.property)⟩
  identity value := fibre_ext read ((D.space X.old).identity _) ((localFamily (over := over) (X := X)).identity value.val)
  compose value first next := fibre_ext read ((D.space X.old).compose _ first next)
    ((localFamily (over := over) (X := X)).compose value.val first next)
  congruent {_ _ p} value _ _ same := fibre_ext read ((D.space X.old).congruent p same)
    ((localFamily (over := over) (X := X)).congruent value.val same)

private def erase : Map (displayed read).total (localFamily (over := over) (X := X)).total :=
  ⟨fun point => ⟨point.1, point.2.val⟩, fun _ _ => rfl⟩

def decode : Map (displayed read).total X.total :=
  (erase read).thenMap (localRead (over := over) (X := X)).value

theorem decode_name : (decode read).thenMap read.name = (displayed read).projection :=
  Map.equal_of_apply_eq fun point => point.2.property

theorem decode_parameter :
    (decode read).thenMap X.projection = (displayed read).projection.thenMap (over.map X.old) :=
  rfl

private theorem fitting {d : Nat} (point : X.total.At d) :
    X.projection.apply point = (over.map X.old).apply (read.name.apply point) :=
  (congrArg (fun map => map.apply point) read.parameter).symm

private def intoLocal : Map X.total (localFamily (over := over) (X := X)).total :=
  liftMap (localLift (over := over) (X := X)) read.name (Map.identityMap _) (fitting read)

private theorem into_parameter {d : Nat} (point : X.total.At d) :
    ((intoLocal read).apply point).1 = read.name.apply point :=
  (localLift (over := over) (X := X)).lift_parameter _ _ (fitting read point)

private theorem into_reads {d : Nat} (point : X.total.At d) :
    (localRead (over := over) (X := X)).value.apply ((intoLocal read).apply point) = point :=
  (localLift (over := over) (X := X)).lift_value _ _ (fitting read point)

def encode : Map X.total (displayed read).total where
  apply point :=
    ⟨((intoLocal read).apply point).1, ⟨((intoLocal read).apply point).2,
      (congrArg read.name.apply (into_reads read point)).trans (into_parameter read point).symm⟩⟩
  natural {_ e} point sub :=
    let same := (intoLocal read).natural point sub
    let base := congrArg (fun p : (localFamily (over := over) (X := X)).total.At e => p.1) same
    Sigma.ext base (fibre_ext read base (Sigma.ext_iff.mp same).2)

theorem encode_name : (encode read).thenMap (displayed read).projection = read.name :=
  Map.equal_of_apply_eq (into_parameter read)

private theorem erase_injective {d : Nat} {a b : (displayed read).total.At d}
    (same : (erase read).apply a = (erase read).apply b) : a = b :=
  let base := congrArg (fun p : (localFamily (over := over) (X := X)).total.At d => p.1) same
  Sigma.ext base (fibre_ext read base (Sigma.ext_iff.mp same).2)

/-- Every earlier member and its proof name are recovered literally. -/
def totalIso : Iso (displayed read).total X.total where
  forward := decode read
  backward := encode read
  forward_backward := into_reads read
  backward_forward point := by
    apply erase_injective read
    apply (localLift (over := over) (X := X)).ext
    · exact (into_parameter read ((decode read).apply point)).trans point.2.property
    · exact into_reads read ((decode read).apply point)

def model (joint : Kan Cofibrations.original read.name) : Model D :=
  ⟨X.old, ⟨displayed read, decode_name read ▸ (totalIso read).symm.moveKan read.name joint⟩⟩

end Display

section Comparison

variable {over : Morphism D S} {X Y : Model S} (f : Arrow X Y) (first : Read over X) (last : Read over Y)

/-- The actual change of admissible proof names over the earlier
    argument map. -/
def parameterMap : FamilyMap (over.map X.old) (over.map Y.old) (S.change f.old) :=
  ⟨D.change f.old, fun point => congrArg (fun m => m.apply point) (over.natural f.old).symm⟩

variable (readAlong : f.value.value.thenMap last.name = first.name.thenMap (D.change f.old))
  (firstKan : Kan Cofibrations.original first.name) (lastKan : Kan Cofibrations.original last.name)

def write : Arrow (model first firstKan) (model last lastKan) where
  old := f.old
  value := ⟨((decode first).thenMap f.value.value).thenMap (encode last), fun point =>
    (into_parameter last (f.value.value.apply ((decode first).apply point))).trans
      ((congrArg (fun m => m.apply ((decode first).apply point)) readAlong).trans
        (congrArg (D.change f.old).apply point.2.property))⟩

theorem write_member :
    (write f first last readAlong firstKan lastKan).value.value.thenMap (decode last) =
      (decode first).thenMap f.value.value :=
  Map.equal_of_apply_eq fun point => (totalIso last).forward_backward (f.value.value.apply ((decode first).apply point))

variable (cartesian : (parameterMap (over := over) f).Lift)

private abbrev Request := (D.change f.old).pullback (displayed last).projection
private abbrev oldValue := (S.change f.old).pullbackProjection Y.projection
private abbrev oldArgument := (S.change f.old).pullbackForget Y.projection

private theorem requestFits {d : Nat} (point : (matchingTarget f).At d) :
    (over.map Y.old).apply (last.name.apply point.val.1) = (S.change f.old).apply point.val.2 :=
  (congrArg (fun m => m.apply point.val.1) last.parameter).trans point.property.symm

private def proofArgument : Map (matchingTarget f) (D.space X.old) :=
  liftMap cartesian (oldArgument f) ((oldValue f).thenMap last.name) (requestFits f last)

private def toNames : Map (matchingTarget f) (Request f last) where
  apply point :=
    ⟨((encode last).apply point.val.1, (proofArgument f last cartesian).apply point),
      (cartesian.lift_value _ _ (requestFits f last point)).trans (into_parameter last point.val.1).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((encode last).natural point.val.1 sub)
    ((proofArgument f last cartesian).natural point sub))

private def fromNames : Map (Request f last) (matchingTarget f) where
  apply point :=
    ⟨((decode last).apply point.val.1, (over.map X.old).apply point.val.2),
      ((parameterMap (over := over) f).over point.val.2).symm.trans
        (congrArg (over.map Y.old).apply point.property)⟩
  natural point sub := Subtype.ext (Prod.ext ((decode last).natural point.val.1 sub) ((over.map X.old).natural point.val.2 sub))

/-- The actual Cartesian proof-parameter square gives precisely the
    new matching request for each original request. -/
def requestIso : Iso (matchingTarget f) (Request f last) where
  forward := toNames f last cartesian
  backward := fromNames f last
  backward_forward point := Subtype.ext (Prod.ext ((totalIso last).forward_backward point.val.1)
    (cartesian.lift_parameter _ _ (requestFits f last point)))
  forward_backward point := by
    apply Subtype.ext
    apply Prod.ext
    · exact (totalIso last).backward_forward point.val.1
    · apply cartesian.ext
      · exact cartesian.lift_parameter _ _ (requestFits f last ((fromNames f last).apply point))
      · exact (cartesian.lift_value _ _ (requestFits f last ((fromNames f last).apply point))).trans
          (point.val.1.2.property.trans point.property.symm)

private abbrev eraseRequest := fromNames f last
private abbrev addRequest := toNames f last cartesian

theorem matching_reads :
    (matchingMap (write f first last readAlong firstKan lastKan)).thenMap (eraseRequest f last) =
      (decode first).thenMap (matchingMap f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply point) (write_member f first last readAlong firstKan lastKan)) rfl)

private def flipRequest : Iso (Request f last) ((displayed last).projection.pullback (D.change f.old)) where
  forward := ⟨fun req => ⟨(req.val.2, req.val.1), req.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun req => ⟨(req.val.2, req.val.1), req.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private abbrev jointArgument :=
  (addRequest f last cartesian).thenMap ((D.change f.old).pullbackForget (displayed last).projection)

/-- Compute the source's joint chosen Kan using the target proof graph
    and the actual original relative matching fillers. -/
def sourceKan (relative : Kan Cofibrations.original (matchingMap f)) :
    Kan Cofibrations.original first.name := by
  have changed : Kan Cofibrations.original (jointArgument f last cartesian) :=
    (requestIso f last cartesian).symm.moveKan _
      ((flipRequest f last).readKan _
        (pullbackKan (displayed last).projection (D.change f.old) (model last lastKan).family.kan))
  have read : (matchingMap f).thenMap (jointArgument f last cartesian) = first.name := by
    apply Map.equal_of_apply_eq
    intro d point
    let req := (matchingMap f).apply point
    apply cartesian.ext
    · exact (cartesian.lift_parameter _ _ (requestFits f last req)).trans
        (congrArg (fun m => m.apply point) first.parameter).symm
    · exact (cartesian.lift_value _ _ (requestFits f last req)).trans (congrArg (fun m => m.apply point) readAlong)
  exact read ▸ DependentSum.composedKan changed relative

private theorem write_request_add {d : Nat} (point : X.total.At d) :
    (matchingMap (write f first last readAlong firstKan lastKan)).apply ((encode first).apply point) =
      (addRequest f last cartesian).apply ((matchingMap f).apply point) := by
  apply Function.LeftInverse.injective (fun req => (requestIso f last cartesian).forward_backward req)
  exact (congrArg (fun m => m.apply ((encode first).apply point))
      (matching_reads f first last readAlong firstKan lastKan)).trans
    ((congrArg (matchingMap f).apply ((totalIso first).forward_backward point)).trans
      ((requestIso f last cartesian).backward_forward ((matchingMap f).apply point)).symm)

/-- Original marks are transported along the actual Cartesian proof
    parameter map. -/
def matchingUniform (marked : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := matchingMap (write f first last readAlong firstKan lastKan)) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap f)
    { intoDomain := decode first
      backDomain := encode first
      intoBase := eraseRequest f last
      backBase := addRequest f last cartesian
      intoSquare point := (congrArg (fun m => m.apply point)
        (matching_reads f first last readAlong firstKan lastKan)).symm
      backSquare := write_request_add f first last readAlong firstKan lastKan cartesian
      domainCancel := (totalIso first).backward_forward
      baseCancel := (requestIso f last cartesian).forward_backward }
    marked

def originalUniform (marked : UniformFillers
    (over := matchingMap (write f first last readAlong firstKan lastKan)) Cofibrations.original) :
    UniformFillers (over := matchingMap f) Cofibrations.original :=
  UniformFillers.retract (larger := matchingMap (write f first last readAlong firstKan lastKan))
    { intoDomain := encode first
      backDomain := decode first
      intoBase := addRequest f last cartesian
      backBase := eraseRequest f last
      intoSquare := write_request_add f first last readAlong firstKan lastKan cartesian
      backSquare point := (congrArg (fun m => m.apply point)
        (matching_reads f first last readAlong firstKan lastKan)).symm
      domainCancel := (totalIso first).forward_backward
      baseCancel := (requestIso f last cartesian).backward_forward }
    marked

include cartesian in
theorem marked_iff :
    (P.adjoinUniverse D).Marked (write f first last readAlong firstKan lastKan) ↔ (P.adjoinUniverse S).Marked f :=
  ⟨fun mark => ⟨mark.1, mark.2.elim fun fills => ⟨originalUniform f first last readAlong firstKan lastKan cartesian fills⟩⟩,
    fun mark => ⟨mark.1, mark.2.elim fun fills => ⟨matchingUniform f first last readAlong firstKan lastKan cartesian fills⟩⟩⟩

end Comparison

end
end NatCubical.Glue.Sections.SignatureNativeIndexedMemberProofGraph
