import CubicalSignatureAlgebraMapCubes

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SignatureNativeAlgebraMaps (IdentityField UniverseField)
open SignatureAlgebraMapCubes (At Line asRelative constant constant_restrict atZero atZero_constant constant_atZero
  atOne atOne_end atOne_ofLine ofLine ofLine_atOne endMap thenMap thenMap_atZero thenMap_restrict)

universe u

variable {source target : IdentityField.{u}} (base : Map source.base target.base)

set_option hygiene false in
local notation "Cross" => At (source := source.endpoint false) (target := target.endpoint true) base

/-- In every dimension, an algebra comparison of code identities has arbitrary endpoint
    family maps and a whole relative cube joining the two composites with transport. -/
structure Square (rank : Nat) where
  lower : At (source := source.endpoint false) (target := target.endpoint false) base rank
  upper : At (source := source.endpoint true) (target := target.endpoint true) base rank
  path : (Cross) (rank+1)
  atFalse : SignatureAlgebraMapCubes.restrict path (CubeSub.close false) =
    thenMap lower (constant target.transport.forward)
  atTrue : SignatureAlgebraMapCubes.restrict path (CubeSub.close true) =
    thenMap (constant source.transport.forward) upper

variable {base}

theorem Square.ext {rank : Nat} {one two : Square base rank}
    (low : one.lower = two.lower) (high : one.upper = two.upper) (whole : one.path = two.path) : one = two := by
  cases one
  cases two
  cases low
  cases high
  cases whole
  rfl

def restrict {rank degree : Nat} (cube : Square base rank) (sub : CubeSub rank degree) : Square base degree where
  lower := SignatureAlgebraMapCubes.restrict cube.lower sub
  upper := SignatureAlgebraMapCubes.restrict cube.upper sub
  path := SignatureAlgebraMapCubes.restrict cube.path sub.lift
  atFalse := by
    have sides : SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube.path sub.lift) (CubeSub.close false) =
        SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube.path (CubeSub.close false)) sub :=
      ((endMap (source := source.endpoint false) (target := target.endpoint true) base false).natural cube.path sub).symm
    rw [sides, cube.atFalse]
    exact thenMap_restrict cube.lower (constant target.transport.forward) sub
  atTrue := by
    have sides : SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube.path sub.lift) (CubeSub.close true) =
        SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube.path (CubeSub.close true)) sub :=
      ((endMap (source := source.endpoint false) (target := target.endpoint true) base true).natural cube.path sub).symm
    rw [sides, cube.atTrue]
    exact thenMap_restrict (constant source.transport.forward) cube.upper sub

/-- The comparison objects form a cubical presheaf. Substitution keeps the distinguished
    coherence coordinate, both signed maps, and every intermediate cube. -/
def squares (base : Map source.base target.base) : Presheaf.{u+1} where
  At := Square base
  restrict := restrict
  identity := by
    intro rank cube
    refine Square.ext (SignatureAlgebraMapCubes.restrict_id cube.lower) (SignatureAlgebraMapCubes.restrict_id cube.upper) ?_
    change SignatureAlgebraMapCubes.restrict cube.path (CubeSub.identity : CubeSub rank rank).lift = cube.path
    rw [cube_lift_identity, SignatureAlgebraMapCubes.restrict_id]
  compose := by
    intro d e f cube one two
    refine Square.ext (SignatureAlgebraMapCubes.restrict_compose cube.lower one two) (SignatureAlgebraMapCubes.restrict_compose cube.upper one two) ?_
    change SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube.path one.lift) two.lift =
      SignatureAlgebraMapCubes.restrict cube.path (one.thenDo two).lift
    rw [SignatureAlgebraMapCubes.restrict_compose, CubeSub.lift_compose]
  congruent := by
    intro d e cube one two same
    exact Square.ext (SignatureAlgebraMapCubes.restrict_congruent cube.lower same)
      (SignatureAlgebraMapCubes.restrict_congruent cube.upper same) (SignatureAlgebraMapCubes.restrict_congruent cube.path same.lift)

/-- A strict square supplies a constant coherence cube in every rank. -/
def constantSquare {rank : Nat} (square : IdentityField.Square source target base) : Square base rank where
  lower := constant square.lower
  upper := constant square.upper
  path := constant (square.lower.thenFamily target.transport.forward)
  atFalse := rfl
  atTrue := by
    apply FamilyMap.equal_of_value_eq
    intro _ point
    exact congrArg (fun map => map.apply point.1) square.commutes

structure HomotopySquare (source target : IdentityField.{u}) (base : Map source.base target.base) where
  lower : UniverseField.MapOver (source.endpoint false) (target.endpoint false) base
  upper : UniverseField.MapOver (source.endpoint true) (target.endpoint true) base
  line : Line (source := source.endpoint false) (target := target.endpoint true) base
  atFalse : line.atEnd false = asRelative (lower.thenFamily target.transport.forward)
  atTrue : line.atEnd true = asRelative (source.transport.forward.thenFamily upper)

def readZero (cube : Square base 0) : HomotopySquare source target base where
  lower := atZero cube.lower
  upper := atZero cube.upper
  line := atOne cube.path
  atFalse := by
    rw [atOne_end, cube.atFalse]
    exact congrArg asRelative ((thenMap_atZero cube.lower (constant target.transport.forward)).trans
      (congrArg (fun next => (atZero cube.lower).thenFamily next) (atZero_constant target.transport.forward)))
  atTrue := by
    rw [atOne_end, cube.atTrue]
    exact congrArg asRelative ((thenMap_atZero (constant source.transport.forward) cube.upper).trans
      (congrArg (fun first => first.thenFamily (atZero cube.upper)) (atZero_constant source.transport.forward)))

private theorem relative_injective {a b : UniverseField.MapOver (source.endpoint false) (target.endpoint true) base}
    (same : asRelative a = asRelative b) : a = b :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.value.apply point) same

def nameZero (square : HomotopySquare source target base) : Square base 0 where
  lower := constant square.lower
  upper := constant square.upper
  path := ofLine square.line
  atFalse := by
    have named := (atOne_end (ofLine square.line) false).symm.trans
      ((congrArg (fun line => line.atEnd false) (atOne_ofLine square.line)).trans square.atFalse)
    have agrees := relative_injective named
    calc
      _ = constant (atZero (SignatureAlgebraMapCubes.restrict (ofLine square.line) (CubeSub.close false))) :=
        (constant_atZero _).symm
      _ = _ := congrArg (constant (rank := 0)) agrees
  atTrue := by
    have named := (atOne_end (ofLine square.line) true).symm.trans
      ((congrArg (fun line => line.atEnd true) (atOne_ofLine square.line)).trans square.atTrue)
    have agrees := relative_injective named
    calc
      _ = constant (atZero (SignatureAlgebraMapCubes.restrict (ofLine square.line) (CubeSub.close true))) :=
        (constant_atZero _).symm
      _ = _ := congrArg (constant (rank := 0)) agrees

theorem name_read (cube : Square base 0) : nameZero (readZero cube) = cube :=
  Square.ext (constant_atZero cube.lower) (constant_atZero cube.upper) (ofLine_atOne cube.path)

private theorem HomotopySquare.ext {a b : HomotopySquare source target base}
    (low : a.lower = b.lower) (high : a.upper = b.upper) (line : a.line = b.line) : a = b := by
  cases a
  cases b
  cases low
  cases high
  cases line
  rfl

theorem read_name (square : HomotopySquare source target base) : readZero (nameZero square) = square :=
  HomotopySquare.ext (atZero_constant square.lower) (atZero_constant square.upper) (atOne_ofLine square.line)

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
