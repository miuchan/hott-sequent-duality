import CubicalSignatureNativeAlgebraMaps
import CubicalHomotopyFibre
import CubicalEquivalenceOperationHomotopy

namespace NatCubical.Glue.Sections.SignatureAlgebraMapCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (UniverseField)

universe u

/-- Add a whole representable cube of parameters to the decoded source. -/
def Parameters (source : Presheaf.{u}) (rank : Nat) : Presheaf.{u} where
  At degree := source.At degree × (representable rank).At degree
  restrict point sub := (source.restrict point.1 sub, (representable rank).restrict point.2 sub)
  identity point := Prod.ext (source.identity _) ((representable rank).identity _)
  compose point first next := Prod.ext (source.compose _ first next) ((representable rank).compose _ first next)
  congruent := by
    intro degree target point first next same
    exact Prod.ext (source.congruent _ same) ((representable rank).congruent _ same)

def forget (source : Presheaf.{u}) (rank : Nat) : Map (Parameters source rank) source :=
  ⟨Prod.fst, fun _ _ => rfl⟩

def time (source : Presheaf.{u}) {rank degree : Nat} (sub : CubeSub rank degree) :
    Map (Parameters source degree) (Parameters source rank) :=
  ⟨fun point => (point.1, (cubeMap sub).apply point.2),
    fun point mov => Prod.ext rfl ((cubeMap sub).natural point.2 mov)⟩

variable {source target : UniverseField.{u}} (base : Map source.base target.base)

/-- A cube of algebra maps is a natural family map over the same base substitution, with a whole
    representable cube as parameter. Every cube of the decoded families is part of the datum. -/
abbrev At (rank : Nat) := FamilyMap ((forget source.family.family.total rank).thenMap source.over) target.over base

variable {base}

def restrict {d e : Nat} (value : At base d) (sub : CubeSub d e) : At base e :=
  ⟨(time source.family.family.total sub).thenMap value.value,
    fun point => value.over ((time source.family.family.total sub).apply point)⟩

theorem restrict_id {d : Nat} (value : At base d) : restrict value CubeSub.identity = value := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  have fixed : (cubeMap (CubeSub.identity : CubeSub d d)).apply point.2 = point.2 :=
    congrArg (fun value => value.apply point.2) (cubeMap_identity d)
  exact congrArg value.value.apply (Prod.ext rfl fixed)

theorem restrict_compose {d e f : Nat} (value : At base d) (one : CubeSub d e) (two : CubeSub e f) :
    restrict (restrict value one) two = restrict value (one.thenDo two) := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  have exactTime := congrArg (fun move => move.apply point.2) (cubeMap_compose one two)
  exact congrArg value.value.apply (Prod.ext rfl exactTime.symm)

theorem restrict_congruent {d e : Nat} (value : At base d) {one two : CubeSub d e} (same : CubeEquivalent one two) :
    restrict value one = restrict value two := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  exact congrArg value.value.apply (Prod.ext rfl (congrArg (fun move => move.apply point.2) (cubeMap_congruent same)))

def maps (base : Map source.base target.base) : Presheaf.{u+1} where
  At := At base
  restrict := restrict
  identity := restrict_id
  compose := restrict_compose
  congruent := restrict_congruent

def constant {rank : Nat} (map : UniverseField.MapOver source target base) : At base rank :=
  ⟨(forget source.family.family.total rank).thenMap map.value, fun point => map.over point.1⟩

theorem constant_restrict {d e : Nat} (map : UniverseField.MapOver source target base) (sub : CubeSub d e) :
    restrict (constant map) sub = constant map := rfl

private theorem zero_unique {d : Nat} (first next : (representable 0).At d) : first = next := by
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next =>
      have same : first = next := funext fun coordinate => coordinate.elim0
      cases same
      rfl

def atZero (cube : At base 0) : UniverseField.MapOver source target base where
  value := {
    apply point := cube.value.apply (point, (SignatureInferredResultRealization.pointParameter _).apply point)
    natural point sub := (cube.value.natural (point, (SignatureInferredResultRealization.pointParameter _).apply point) sub).trans
      (congrArg (fun pair => cube.value.apply pair) (Prod.ext rfl (zero_unique _ _))) }
  over point := cube.over (point, (SignatureInferredResultRealization.pointParameter _).apply point)

theorem atZero_constant (map : UniverseField.MapOver source target base) : atZero (constant map) = map :=
  FamilyMap.equal_of_value_eq fun _ => rfl

theorem constant_atZero (cube : At base 0) : constant (atZero cube) = cube :=
  FamilyMap.equal_of_value_eq fun _point => congrArg cube.value.apply (Prod.ext rfl (zero_unique _ _))

section One

abbrev Line (base : Map source.base target.base) := RelativeMapHomotopy (source.over.thenMap base) target.over

private def coordinate (d : Nat) : (representable 1).At (d + 1) := Quot.mk _ (fun _ => .literal 0 true)

def atOne (cube : At base 1) : Line base where
  line {d} point := cube.value.apply (source.family.family.total.restrict point CubeSub.weaken, coordinate d)
  lineAt point := (cube.over _).trans (((source.over.thenMap base).natural point CubeSub.weaken).symm)
  natural point sub := (cube.value.natural _ sub.lift).trans
    (congrArg cube.value.apply (Prod.ext (restrict_weaken_lift source.family.family.total point sub) rfl))

private theorem close_time {d : Nat} (side : Bool) (point : (representable 0).At d) :
    (cubeMap (CubeSub.close side : CubeSub 1 0)).apply point = RelativeMapHomotopy.endPosition side := by
  induction point using Quot.ind with
  | mk raw =>
    apply congrArg (Quot.mk _)
    funext name
    have only : name = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ name.isLt))
    subst name
    cases side <;> rfl

def asRelative (map : UniverseField.MapOver source target base) :
    FamilyMap (source.over.thenMap base) target.over (Map.identityMap target.base) :=
  ⟨map.value, map.over⟩

theorem atOne_end (cube : At base 1) (side : Bool) :
    (atOne cube).atEnd side = asRelative (atZero (restrict cube (CubeSub.close side : CubeSub 1 0))) := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  have named : (representable 1).restrict (coordinate degree) (CubeSub.close side) = RelativeMapHomotopy.endPosition side := by
    apply congrArg (Quot.mk _)
    funext name
    have only : name = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ name.isLt))
    subst name
    cases side <;> rfl
  exact (cube.value.natural (source.family.family.total.restrict point CubeSub.weaken, coordinate degree) (CubeSub.close side)).trans
    (congrArg cube.value.apply (Prod.ext (restrict_weaken_close source.family.family.total point side)
      (named.trans (close_time side ((SignatureInferredResultRealization.pointParameter _).apply point)).symm)))

private def includeTime (line : Line base) : Map (Parameters source.family.family.total 1)
    (RelativeMapHomotopy.parameterPresheaf (source.over.thenMap base) target.over) where
  apply point := ⟨point.1, (line.atEnd false).value.apply point.1, ((line.atEnd false).over point.1).symm, point.2⟩
  natural point sub := RelativeMapHomotopy.Parameters.eq_fields rfl ((line.atEnd false).value.natural point.1 sub) rfl

def ofLine (line : Line base) : At base 1 where
  value := (includeTime line).thenMap line.atTime
  over point := (line.atTime_parameter ((includeTime line).apply point)).trans ((line.atEnd false).over point.1)

private theorem line_ext {first next : Line base} (same : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem atOne_ofLine (line : Line base) : atOne (ofLine line) = line := by
  apply line_ext
  funext d point
  change target.family.family.total.restrict
    (line.line (source.family.family.total.restrict point CubeSub.weaken)) (substituteNewest (.literal 0 true)) = _
  rw [← line.natural, target.family.family.total.compose, substituteNewest_lift_weaken, target.family.family.total.identity]

theorem ofLine_atOne (cube : At base 1) : ofLine (atOne cube) = cube := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨point, time⟩
  induction time using Quot.ind with
  | mk time =>
    change target.family.family.total.restrict (cube.value.apply (source.family.family.total.restrict point CubeSub.weaken, coordinate d))
      (substituteNewest (time 0)) = _
    refine (cube.value.natural _ _).trans (congrArg cube.value.apply (Prod.ext ?_ ?_))
    · change source.family.family.total.restrict (source.family.family.total.restrict point CubeSub.weaken)
        (substituteNewest (time 0)) = point
      rw [source.family.family.total.compose]
      exact source.family.family.total.identity point
    · apply congrArg (Quot.mk _)
      funext name
      have only : name = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ name.isLt))
      subst name
      rfl

end One

section Composition

variable {last : UniverseField.{u}} {after : Map target.base last.base} {rank : Nat}

/-- Compose parameterized fibre maps at the same actual time cube. -/
def thenMap (first : At base rank) (next : At after rank) : At (base.thenMap after) rank where
  value := {
    apply point := next.value.apply (first.value.apply point, point.2)
    natural point sub := (next.value.natural (first.value.apply point, point.2) sub).trans
      (congrArg next.value.apply (Prod.ext (first.value.natural point sub) rfl)) }
  over point := (next.over (first.value.apply point, point.2)).trans (congrArg after.apply (first.over point))

theorem thenMap_restrict {e : Nat} (first : At base rank) (next : At after rank) (sub : CubeSub rank e) :
    restrict (thenMap first next) sub = thenMap (restrict first sub) (restrict next sub) := rfl

theorem thenMap_constant (first : UniverseField.MapOver source target base) (next : UniverseField.MapOver target last after) :
    thenMap (constant (rank := rank) first) (constant next) = constant (first.thenFamily next) := rfl

theorem thenMap_atZero (first : At base 0) (next : At after 0) :
    atZero (thenMap first next) = (atZero first).thenFamily (atZero next) := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact congrArg next.value.apply (Prod.ext rfl (zero_unique _ _))

end Composition

section Pullback

variable {X : Context.{u}} (parameters : Map X target.base) (arguments : Map source.base X)
  {rank : Nat} (cube : At (source := source) (target := target) (arguments.thenMap parameters) rank)

def factor : At (source := source) (target := target.pull parameters) arguments rank :=
  UniverseField.factorFamily parameters arguments cube

theorem factor_projection : thenMap (factor parameters arguments cube) (constant (target.projection parameters)) = cube :=
  UniverseField.factorFamily_projection parameters arguments cube

theorem factor_unique (other : At (source := source) (target := target.pull parameters) arguments rank)
    (projects : thenMap other (constant (target.projection parameters)) = cube) :
    other = factor parameters arguments cube :=
  UniverseField.factorFamily_unique parameters arguments cube other projects

theorem factor_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (factor parameters arguments cube) sub = factor parameters arguments (restrict cube sub) := by
  apply factor_unique
  exact ((thenMap_restrict (factor parameters arguments cube) (constant (target.projection parameters)) sub).symm).trans
    (congrArg (fun value => restrict value sub) (factor_projection parameters arguments cube))

end Pullback

/-- Keep one distinguished coordinate for the relative homotopy. Reindexing any other
    dimension lifts the substitution through that coordinate. -/
def paths (base : Map source.base target.base) : Presheaf.{u+1} where
  At d := At base (d+1)
  restrict value sub := restrict value sub.lift
  identity := by
    intro d value
    change restrict value (CubeSub.identity : CubeSub d d).lift = value
    rw [cube_lift_identity, restrict_id]
  compose := by
    intro d e f value first next
    change restrict (restrict value first.lift) next.lift = restrict value (first.thenDo next).lift
    rw [restrict_compose, CubeSub.lift_compose]
  congruent := by
    intro d e value one two same
    exact restrict_congruent value same.lift

def endMap (base : Map source.base target.base) (side : Bool) : Map (paths base) (maps base) where
  apply value := restrict value (CubeSub.close side)
  natural value sub :=
    (restrict_compose value (CubeSub.close side) sub).trans
      ((congrArg (restrict value) (CubeSub.lift_close sub side).symm).trans
        (restrict_compose value sub.lift (CubeSub.close side)).symm)

end NatCubical.Glue.Sections.SignatureAlgebraMapCubes
