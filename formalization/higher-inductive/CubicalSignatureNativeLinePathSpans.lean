import CubicalSignatureNativeUniverseRoofs
import CubicalNaturalLineEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeLinePathSpans

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Model Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint relativeLower relativeLowerUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)

universe u

noncomputable section

variable {B K : Context.{u}} (line : NaturalTypeLine B K) (family : Model K)

private theorem equal_cast {A C : Type u} (same : A = C) (value : A) :
    HEq (cast same value) value := by
  cases same
  rfl

private theorem sigma_second {X : Type (u+1)} {F : X → Type u} {a b : Sigma F}
    (same : a = b) : HEq a.2 b.2 := by
  cases same
  rfl

private def orient (X : Context.{u}) (side : Bool) : Map (paths X) (paths X) :=
  if side then ⟨fun {d} value => X.restrict value (reverseLineSub d),
    fun value sub => restrict_reverseLine_lift X value sub⟩ else Map.identityMap _

private theorem orient_natural {X Y : Context.{u}} (move : Map X Y) (side : Bool) {d : Nat}
    (value : X.At (d+1)) :
    move.apply ((orient X side).apply (d := d) value) =
      (orient Y side).apply (d := d) (move.apply value) := by
  cases side
  · rfl
  · exact (move.natural value (reverseLineSub d)).symm

private theorem orient_endpoint (X : Context.{u}) (side : Bool) {d : Nat} (value : X.At (d+1)) :
    (endpoint X false).apply ((orient X side).apply (d := d) value) = (endpoint X side).apply value := by
  cases side
  · rfl
  · exact restrict_reverseLine_close X value false

private theorem orient_cancel (X : Context.{u}) (side : Bool) {d : Nat} (value : X.At (d+1)) :
    (orient X side).apply ((orient X side).apply (d := d) value) = value := by
  cases side
  · rfl
  · exact restrict_reverseLine_twice X value

/-- The fibre consists of the entire small lift over the prescribed base line. -/
def displayed : Displayed.{u+1,u} B where
  fibre parameter := family.family.fibre (line.line parameter)
  restrict {d e parameter} value sub :=
    cast (congrArg family.family.fibre (line.natural parameter sub)) (family.family.restrict value sub.lift)
  identity value := by
    refine (equal_cast _ _).trans ?_
    rw [cube_lift_identity]
    exact family.family.identity value
  compose {d e f parameter} value one two := by
    refine (equal_cast _ _).trans
      ((family.family.restrict_heq (line.natural parameter one).symm (equal_cast _ _) two.lift).trans ?_)
    refine (family.family.compose value one.lift two.lift).trans ?_
    rw [CubeSub.lift_compose]
    exact (equal_cast _ _).symm
  congruent := by
    intro d e parameter value first next same
    exact (equal_cast _ _).trans
      ((family.family.congruent value same.lift).trans (equal_cast _ _).symm)

def trajectory : Map (displayed line family).total (paths family.family.total) where
  apply value := ⟨line.line value.1, value.2⟩
  natural value sub := Sigma.ext (line.natural value.1 sub) (equal_cast _ _).symm

/-- Name a whole lift whose base is the prescribed line. -/
def name {d : Nat} (parameter : B.At d) (value : family.family.total.At (d+1))
    (over : value.1 = line.line parameter) : (displayed line family).total.At d :=
  ⟨parameter, cast (congrArg family.family.fibre over) value.2⟩

theorem trajectory_name {d : Nat} (parameter : B.At d) (value : family.family.total.At (d+1))
    (over : value.1 = line.line parameter) :
    (trajectory line family).apply (name line family parameter value over) = value :=
  Sigma.ext over.symm (equal_cast _ _)

theorem ext {d : Nat} {first next : (displayed line family).total.At d} (base : first.1 = next.1)
    (whole : (trajectory line family).apply first = (trajectory line family).apply next) :
    first = next :=
  Sigma.ext base (sigma_second (a := (trajectory line family).apply first)
    (b := (trajectory line family).apply next) whole)

/-- Read an endpoint in its actual reindexed family. -/
def atEnd (side : Bool) :
    FamilyMap (displayed line family).projection (line.endType family side).family.projection (Map.identityMap B) :=
  ⟨⟨fun value => ⟨value.1, family.family.restrict value.2 (CubeSub.close side)⟩, fun value sub => by
    apply (line.endLift family side).ext
    · rfl
    let atSide := endpoint family.family.total side
    change (line.endInclude family side).value.apply
        ((line.endType family side).family.total.restrict ⟨value.1, family.family.restrict value.2 (CubeSub.close side)⟩ sub) =
      atSide.apply ((trajectory line family).apply ((displayed line family).total.restrict value sub))
    exact ((line.endInclude family side).value.natural _ sub).symm.trans
      ((atSide.natural ((trajectory line family).apply value) sub).trans
        (congrArg atSide.apply ((trajectory line family).natural value sub)))⟩, fun _ => rfl⟩

theorem atEnd_value (side : Bool) {d : Nat} (value : (displayed line family).total.At d) :
    (line.endInclude family side).value.apply ((atEnd line family side).value.apply value) =
      (endpoint family.family.total side).apply ((trajectory line family).apply value) :=
  rfl

private def request (side : Bool) :
    Map (line.endType family side).family.total ((endpoint K false).pullback family.family.projection) where
  apply value := ⟨((line.endInclude family side).value.apply value, (orient K side).apply (line.line value.1)),
    (orient_endpoint K side (line.line value.1))⟩
  natural value sub := Subtype.ext (Prod.ext ((line.endInclude family side).value.natural value sub)
    (((orient K side).natural (line.line value.1) sub).trans (congrArg (orient K side).apply (line.natural value.1 sub))))

private abbrev literal (side : Bool) :=
  (relativeLower family.family.projection).pullback (request line family side)

private def pack (side : Bool) : Map (displayed line family).total (literal line family side) where
  apply value :=
    ⟨((atEnd line family side).value.apply value, (orient family.family.total side).apply ((trajectory line family).apply value)),
      Subtype.ext (Prod.ext (orient_endpoint family.family.total side ((trajectory line family).apply value))
        (orient_natural family.family.projection side ((trajectory line family).apply value)))⟩
  natural value sub := Subtype.ext (Prod.ext ((atEnd line family side).value.natural value sub)
    (((orient family.family.total side).natural ((trajectory line family).apply value) sub).trans
      (congrArg (orient family.family.total side).apply ((trajectory line family).natural value sub))))

private abbrev payload (side : Bool) : Map (literal line family side) (paths family.family.total) :=
  (((relativeLower family.family.projection).pullbackForget (request line family side))).thenMap
    (orient family.family.total side)

private theorem payload_over (side : Bool) {d : Nat} (value : (literal line family side).At d) :
    ((payload line family side).apply value).1 = line.line value.val.1.1 :=
  (orient_natural family.family.projection side value.val.2).trans
    ((congrArg (orient K side).apply (congrArg (fun pair => pair.val.2) value.property)).trans
      (orient_cancel K side (line.line value.val.1.1)))

private def unpack (side : Bool) : Map (literal line family side) (displayed line family).total where
  apply value := name line family value.val.1.1 ((payload line family side).apply value) (payload_over line family side value)
  natural value sub := by
    apply ext line family
    · rfl
    exact ((trajectory line family).natural _ sub).symm.trans
      ((congrArg (fun whole => (paths family.family.total).restrict whole sub)
        (trajectory_name line family _ _ (payload_over line family side value))).trans
        (((payload line family side).natural value sub).trans
          (trajectory_name line family _ _ (payload_over line family side ((literal line family side).restrict value sub))).symm))

private theorem trajectory_unpack (side : Bool) {d : Nat} (value : (literal line family side).At d) :
    (trajectory line family).apply ((unpack line family side).apply value) = (payload line family side).apply value :=
  trajectory_name line family _ _ (payload_over line family side value)

private theorem unpack_endpoint (side : Bool) {d : Nat} (value : (literal line family side).At d) :
    (atEnd line family side).value.apply ((unpack line family side).apply value) = value.val.1 := by
  apply (line.endLift family side).ext
  · rfl
  refine (atEnd_value line family side _).trans ?_
  refine (congrArg (endpoint family.family.total side).apply (trajectory_unpack line family side value)).trans ?_
  have recover := (orient_endpoint family.family.total side ((payload line family side).apply value)).symm.trans
    (congrArg (endpoint family.family.total false).apply (orient_cancel family.family.total side value.val.2))
  exact recover.trans (congrArg (fun pair => pair.val.1) value.property)

/-- Either endpoint projection has genuine uniform original-face lifts. -/
def uniform (side : Bool) : UniformFillers (over := (atEnd line family side).value) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeLower family.family.projection).pullbackProjection (request line family side))
    { intoDomain := pack line family side
      backDomain := unpack line family side
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := unpack_endpoint line family side
      domainCancel := by
        intro d value
        apply ext line family
        · rfl
        let packed := (pack line family side).apply value
        exact (trajectory_unpack line family side packed).trans
          (orient_cancel family.family.total side ((trajectory line family).apply value))
      baseCancel := fun _ => rfl }
    ((relativeLowerUniform family.family.projection family.kan).pullback (request line family side))

def model : Model B :=
  ⟨displayed line family, DependentSum.composedKan (line.endType family false).kan (uniform line family false).kan⟩

abbrev projection (side : Bool) : Arrow (model line family) (line.endType family side) :=
  atEnd line family side

theorem marked (side : Bool) : Marked (projection line family side) := ⟨uniform line family side⟩

section Maps

variable {family target final : Model K}

/-- Postcompose the whole chosen lift, retaining its full base line. -/
def map (arrow : Arrow family target) : Arrow (model line family) (model line target) where
  value := {
    apply value := name line target value.1 (arrow.value.apply ((trajectory line family).apply value))
      (arrow.over ((trajectory line family).apply value))
    natural value sub := by
      apply ext line target
      · rfl
      exact ((trajectory line target).natural _ sub).symm.trans
        ((congrArg (fun cube => (paths target.family.total).restrict cube sub)
          (trajectory_name line target _ _ (arrow.over ((trajectory line family).apply value)))).trans
          ((arrow.value.natural _ sub.lift).trans
            ((congrArg arrow.value.apply ((trajectory line family).natural value sub)).trans
              (trajectory_name line target _ _ (arrow.over ((trajectory line family).apply
                ((displayed line family).total.restrict value sub)))).symm))) }
  over _ := rfl

theorem map_trajectory (arrow : Arrow family target) {d : Nat} (value : (model line family).family.total.At d) :
    (trajectory line target).apply ((map line arrow).value.apply value) =
      arrow.value.apply ((trajectory line family).apply value) :=
  trajectory_name line target _ _ (arrow.over ((trajectory line family).apply value))

theorem map_endpoint_value (arrow : Arrow family target) (side : Bool) {d : Nat}
    (value : (model line family).family.total.At d) :
    (line.endInclude target side).value.apply
        ((projection line target side).value.apply ((map line arrow).value.apply value)) =
      arrow.value.apply ((line.endInclude family side).value.apply ((projection line family side).value.apply value)) :=
  (congrArg (endpoint target.family.total side).apply (map_trajectory line arrow value)).trans
    (arrow.value.natural ((trajectory line family).apply value) (CubeSub.close side))

theorem map_id (family : Model K) :
    map line (FamilyMap.identityFamily family.family.projection) =
      FamilyMap.identityFamily (model line family).family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  apply ext line family
  · rfl
  exact map_trajectory line _ value

theorem map_then (one : Arrow family target) (two : Arrow target final) :
    map line (one.thenFamily two) = (map line one).thenFamily (map line two) := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  apply ext line final
  · rfl
  exact (map_trajectory line (one.thenFamily two) value).trans
    (((map_trajectory line two ((map line one).value.apply value)).trans
      (congrArg two.value.apply (map_trajectory line one value))).symm)

end Maps

section NameMaps

variable {S : Context.{u}} (base : Map S B) (whole : Map S (paths family.family.total))
    (over : ∀ {d} (probe : S.At d), (whole.apply probe).1 = line.line (base.apply probe))

/-- Naming natural whole lifts does not change the retained cubes. -/
def nameMap : FamilyMap (Map.identityMap S) (model line family).family.projection base where
  value := {
    apply probe := name line family (base.apply probe) (whole.apply probe) (over probe)
    natural probe sub := by
      apply ext line family
      · exact base.natural probe sub
      exact ((trajectory line family).natural _ sub).symm.trans
        ((congrArg (fun cube => (paths family.family.total).restrict cube sub)
          (trajectory_name line family _ _ (over probe))).trans
          ((whole.natural probe sub).trans (trajectory_name line family _ _ (over (S.restrict probe sub))).symm)) }
  over _ := rfl

theorem nameMap_trajectory {d : Nat} (probe : S.At d) :
    (trajectory line family).apply ((nameMap line family base whole over).value.apply probe) = whole.apply probe :=
  trajectory_name line family _ _ (over probe)

end NameMaps

section BaseChange

variable {P : Context.{u}} (change : Map P B)

def substitute : NaturalTypeLine P K :=
  ⟨fun point => line.line (change.apply point), fun point sub =>
    (line.natural (change.apply point) sub).trans (congrArg line.line (change.natural point sub))⟩

private theorem restrict_baseChange {d e : Nat} (point : ((model line family).reindex change).family.total.At d)
    (sub : CubeSub d e) :
    HEq (((model line family).reindex change).family.total.restrict point sub).2
      ((model (substitute line change) family).family.total.restrict ⟨point.1, point.2⟩ sub).2 :=
  ((displayed line family).reindex_restrict_heq change point.2 sub).trans
    ((equal_cast _ _).trans (equal_cast _ _).symm)

/-- Restricting the external parameter keeps the entire lifted line literally. -/
def reindexSpan : Arrow ((model line family).reindex change) (model (substitute line change) family) :=
  ⟨⟨fun value => ⟨value.1, value.2⟩, fun point sub => Sigma.ext rfl
    (restrict_baseChange line family change point sub).symm⟩, fun _ => rfl⟩

def reindexSpanInverse :
    Inverse (E := SignatureNativeUniverseRoofs.category P) (reindexSpan line family change) where
  inv := ⟨⟨fun value => ⟨value.1, value.2⟩, fun point sub => Sigma.ext rfl
    (restrict_baseChange line family change ⟨point.1, point.2⟩ sub)⟩, fun _ => rfl⟩
  forward_inv := FamilyMap.equal_of_value_eq fun point => by cases point; rfl
  inv_forward := FamilyMap.equal_of_value_eq fun point => by cases point; rfl

theorem reindexSpan_trajectory {d : Nat} (point : ((model line family).reindex change).family.total.At d) :
    (trajectory (substitute line change) family).apply ((reindexSpan line family change).value.apply point) =
      (trajectory line family).apply (((model line family).family.reindexFamilyMap change).value.apply point) :=
  rfl

end BaseChange

end
end NatCubical.Glue.Sections.SignatureNativeLinePathSpans
