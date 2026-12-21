import CubicalSignatureKaposiKovacsTerminalFields
import CubicalSignatureKaposiKovacsLargeGuardedFields

namespace NatCubical.Glue.Sections.SignatureNativeAlgebraMaps

open PrincipalMatching (SortCategory)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open ConstructorIdentityIntegration (NamedLine)
open SignatureKaposiKovacsTerminalFields (equivalence equivalence_forward_restrict)

universe u

noncomputable section

/-- A universe field gives the actual decoded family over the chosen parameter context. -/
structure UniverseField where
  base : Context.{u}
  code : Map base russellUniverse.{u}

namespace UniverseField

def family (field : UniverseField.{u}) : Fibrant.{u+1,u} field.base := Russell.decodeFibrant field.code

abbrev over (field : UniverseField.{u}) := field.family.family.projection

variable {source target : UniverseField.{u}}

/-- The fibre map lies over the actual argument substitution. It may change the universe code. -/
abbrev MapOver (source target : UniverseField.{u}) (base : Map source.base target.base) :=
  FamilyMap source.over target.over base

structure Hom (source target : UniverseField.{u}) where
  base : Map source.base target.base
  fibres : MapOver source target base

def identity (field : UniverseField.{u}) : Hom field field :=
  ⟨Map.identityMap field.base, FamilyMap.identityFamily field.over⟩

def thenMap {last : UniverseField.{u}} (first : Hom source target) (next : Hom target last) : Hom source last :=
  ⟨first.base.thenMap next.base, first.fibres.thenFamily next.fibres⟩

theorem Hom.ext {one two : Hom source target} (base : one.base = two.base)
    (atFibres : one.fibres.value = two.fibres.value) : one = two := by
  cases one
  cases two
  cases base
  have mapEq := FamilyMap.equal_of_value_eq (fun point => congrArg (fun map => map.apply point) atFibres)
  cases mapEq
  rfl

def category : SortCategory where
  Obj := UniverseField.{u}
  Hom := Hom
  id := identity
  thenDo := thenMap
  id_then _ := Hom.ext (Map.equal_of_apply_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)
  then_id _ := Hom.ext (Map.equal_of_apply_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)
  assoc _ _ _ := Hom.ext (Map.equal_of_apply_eq fun _ => rfl) (Map.equal_of_apply_eq fun _ => rfl)

variable (target : UniverseField.{u}) {X : Context.{u}} (change : Map X target.base)

def pull : UniverseField.{u} := ⟨X, change.thenMap target.code⟩

def projection : MapOver (target.pull change) target change := SignatureLexical.decodedMap change target.code

theorem pull_family : (target.pull change).family = target.family.reindex change :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose target.code change).symm

theorem pull_compare {d : Nat} {a b : (target.pull change).family.family.total.At d}
    (base : (target.pull change).over.apply a = (target.pull change).over.apply b)
    (fibres : (target.projection change).value.apply a = (target.projection change).value.apply b) : a = b :=
  (SignatureLexical.decodedLift change target.code).ext base fibres

variable {target} {Y D : Presheaf.{u+1}} {sourceOver : Map D Y}
  (arguments : Map Y X) (map : FamilyMap sourceOver target.over (arguments.thenMap change))

/-- Lift a family map through the original decoded pullback at the exact argument. -/
def factorFamily : FamilyMap sourceOver (target.pull change).over arguments where
  value := {
    apply point := (SignatureLexical.decodedLift change target.code).lift
      (arguments.apply (sourceOver.apply point)) (map.value.apply point) (map.over point)
    natural point sub := by
      let lift := SignatureLexical.decodedLift change target.code
      apply target.pull_compare change
      · exact (((target.pull change).over.natural _ sub).symm.trans
          (congrArg (fun named => X.restrict named sub) (lift.lift_parameter _ _ _))).trans
          ((arguments.natural (sourceOver.apply point) sub).trans
            ((congrArg arguments.apply (sourceOver.natural point sub)).trans (lift.lift_parameter _ _ _).symm))
      · exact (((target.projection change).value.natural _ sub).symm.trans
          (congrArg (fun named => target.family.family.total.restrict named sub) (lift.lift_value _ _ _))).trans
          ((map.value.natural point sub).trans (lift.lift_value _ _ _).symm) }
  over point := (SignatureLexical.decodedLift change target.code).lift_parameter _ _ (map.over point)

theorem factorFamily_projection : (factorFamily change arguments map).thenFamily (target.projection change) = map := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact (SignatureLexical.decodedLift change target.code).lift_value _ _ (map.over point)

theorem factorFamily_unique (other : FamilyMap sourceOver (target.pull change).over arguments)
    (over : other.thenFamily (target.projection change) = map) : other = factorFamily change arguments map := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  apply target.pull_compare change
  · exact (other.over point).trans ((factorFamily change arguments map).over point).symm
  · exact congrArg (fun f => f.value.apply point) (over.trans (factorFamily_projection change arguments map).symm)

variable {source : UniverseField.{u}}

/-- Every map from another decoded field factors through its actual decoded pullback. -/
def factor (arguments : Map source.base X) (map : MapOver source target (arguments.thenMap change)) :
    MapOver source (target.pull change) arguments := factorFamily change arguments map

theorem factor_projection (arguments : Map source.base X) (map : MapOver source target (arguments.thenMap change)) :
    (factor change arguments map).thenFamily (target.projection change) = map :=
  factorFamily_projection change arguments map

theorem factor_unique (arguments : Map source.base X) (map : MapOver source target (arguments.thenMap change))
    (other : MapOver source (target.pull change) arguments)
    (over : other.thenFamily (target.projection change) = map) : other = factor change arguments map :=
  factorFamily_unique change arguments map other over

end UniverseField

/-- The code-identity field retains its whole original universe line. Its endpoint families and
    the forward map are obtained from the same line. -/
structure IdentityField where
  base : Context.{u}
  line : NamedLine base russellUniverse.{u}

namespace IdentityField

abbrev endpoint (field : IdentityField.{u}) (side : Bool) : UniverseField.{u} := ⟨field.base, field.line.endpoint side⟩

def transport (field : IdentityField.{u}) : RelativeEquivalence (field.endpoint false).family (field.endpoint true).family :=
  equivalence field.line

variable {source target : IdentityField.{u}}

/-- Strict comparison of the actual two transport maps under arbitrary endpoint family maps. -/
structure Square (source target : IdentityField.{u}) (base : Map source.base target.base) where
  lower : UniverseField.MapOver (source.endpoint false) (target.endpoint false) base
  upper : UniverseField.MapOver (source.endpoint true) (target.endpoint true) base
  commutes : lower.value.thenMap target.transport.forward.value = source.transport.forward.value.thenMap upper.value

variable {change : Map source.base target.base}

theorem Square.ext {one two : Square source target change} (low : one.lower = two.lower) (high : one.upper = two.upper) :
    one = two := by
  cases one
  cases two
  cases low
  cases high
  rfl

def Square.identity (field : IdentityField.{u}) : Square field field (Map.identityMap field.base) :=
  ⟨FamilyMap.identityFamily _, FamilyMap.identityFamily _, Map.equal_of_apply_eq fun _ => rfl⟩

def Square.thenMap {endField : IdentityField.{u}} {move : Map target.base endField.base}
    (first : Square source target change) (next : Square target endField move) : Square source endField (change.thenMap move) :=
  ⟨first.lower.thenFamily next.lower, first.upper.thenFamily next.upper, Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (first.lower.value.apply point)) next.commutes).trans
      (congrArg next.upper.value.apply (congrArg (fun map => map.apply point) first.commutes))⟩

def pull (field : IdentityField.{u}) {X : Context.{u}} (change : Map X field.base) : IdentityField.{u} :=
  ⟨X, field.line.substitute change⟩

/-- Base change retains both original signed endpoint codes, with the actual cartesian maps
    on their decoded families forming a strict transport square. -/
def projection (field : IdentityField.{u}) {X : Context.{u}} (change : Map X field.base) :
    Square (field.pull change) field change :=
  ⟨(field.endpoint false).projection change, (field.endpoint true).projection change,
    (equivalence_forward_restrict field.line change).symm⟩

theorem pull_endpoints (field : IdentityField.{u}) {X : Context.{u}} (change : Map X field.base) (side : Bool) :
    (field.pull change).endpoint side = (field.endpoint side).pull change := rfl

/-- Both arbitrary endpoint maps factor through the decoded pullback. The original square
    implies the new square because the pullback compares each whole fibre map over its base. -/
def factor {X : Context.{u}} (parameters : Map X target.base) (arguments : Map source.base X)
    (square : Square source target (arguments.thenMap parameters)) : Square source (target.pull parameters) arguments := by
  let lower := UniverseField.factor (source := source.endpoint false) (target := target.endpoint false)
    parameters arguments square.lower
  let upper := UniverseField.factor (source := source.endpoint true) (target := target.endpoint true)
    parameters arguments square.upper
  let comparison := target.projection parameters
  refine ⟨lower, upper, Map.equal_of_apply_eq fun point => ?_⟩
  apply (target.endpoint true).pull_compare parameters
  · exact (((target.pull parameters).transport.forward.over (lower.value.apply point)).trans (lower.over point)).trans
      ((upper.over (source.transport.forward.value.apply point)).trans
        (congrArg arguments.apply (source.transport.forward.over point))).symm
  · have top := congrArg (fun map => map.value.apply point)
      (UniverseField.factor_projection (source := source.endpoint false) (target := target.endpoint false)
        parameters arguments square.lower)
    have bottom := congrArg (fun map => map.value.apply (source.transport.forward.value.apply point))
      (UniverseField.factor_projection (source := source.endpoint true) (target := target.endpoint true)
        parameters arguments square.upper)
    have pushed := congrArg (fun map => map.apply (lower.value.apply point)) comparison.commutes
    exact pushed.symm.trans ((congrArg target.transport.forward.value.apply top).trans
      ((congrArg (fun map => map.apply point) square.commutes).trans bottom.symm))

theorem factor_projection {X : Context.{u}} (parameters : Map X target.base) (arguments : Map source.base X)
    (square : Square source target (arguments.thenMap parameters)) :
    (factor parameters arguments square).thenMap (target.projection parameters) = square :=
  Square.ext
    (UniverseField.factor_projection (source := source.endpoint false) (target := target.endpoint false)
      parameters arguments square.lower)
    (UniverseField.factor_projection (source := source.endpoint true) (target := target.endpoint true)
      parameters arguments square.upper)

theorem factor_unique {X : Context.{u}} (parameters : Map X target.base) (arguments : Map source.base X)
    (square : Square source target (arguments.thenMap parameters)) (other : Square source (target.pull parameters) arguments)
    (reads : other.thenMap (target.projection parameters) = square) : other = factor parameters arguments square :=
  Square.ext
    (UniverseField.factor_unique (source := source.endpoint false) (target := target.endpoint false)
      parameters arguments square.lower _ (congrArg Square.lower reads))
    (UniverseField.factor_unique (source := source.endpoint true) (target := target.endpoint true)
      parameters arguments square.upper _ (congrArg Square.upper reads))

end IdentityField

end
end NatCubical.Glue.Sections.SignatureNativeAlgebraMaps
