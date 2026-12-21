import CubicalSignatureDecodedFieldCubes

namespace NatCubical.Glue.Sections.SignatureDecodedFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsDecodedFields (Decoded Field FibreLine)
open SignatureAlgebraMapCubes (constant thenMap)

universe u

section Composition

variable {A B C X Y Z : Context.{u}} {first : Term A russellUniverse.{u}} {middle : Term B russellUniverse.{u}}
  {last : Term C russellUniverse.{u}}
  {sourceParameter : Map X A} {middleParameter : Map Y B} {targetParameter : Map Z C}
  {oldBase : Map A B} {nextBase : Map B C} {oldChange : Map X Y} {nextChange : Map Y Z} {rank : Nat}
  {before : FieldMap (first := first) (next := middle) oldBase rank}
  {after : FieldMap (first := middle) (next := last) nextBase rank}

/-- Apply the later decoded cube to exactly the middle point named
by the earlier one, with the original exterior coordinate. -/
theorem PointPreserves.thenMap
    {source : Field first sourceParameter} {selected : Field middle middleParameter} {target : Field last targetParameter}
    (one : PointPreserves before oldChange source selected)
    (two : PointPreserves after nextChange selected target) :
    PointPreserves (thenMap before after) (oldChange.thenMap nextChange) source target := by
  intro d point
  exact (congrArg (fun member => after.value.apply (member, point.2)) (one point)).trans
    (two (oldChange.apply point.1, point.2))

/-- The complete line uses the same exterior cube in both factors.
Only that cube is weakened to make room for the path coordinate. -/
theorem LinePreserves.thenMap
    {source : FibreLine first sourceParameter} {selected : FibreLine middle middleParameter}
    {target : FibreLine last targetParameter}
    (one : LinePreserves before oldChange source selected)
    (two : LinePreserves after nextChange selected target) :
    LinePreserves (thenMap before after) (oldChange.thenMap nextChange) source target := by
  intro d point
  exact (congrArg (fun line => after.value.apply (line, (representable rank).restrict point.2 CubeSub.weaken))
    (one point)).trans (two (oldChange.apply point.1, point.2))

end Composition

section Identities

variable {A X : Context.{u}} {code : Term A russellUniverse.{u}} {parameter : Map X A} {rank : Nat}

def identityCube (code : Term A russellUniverse.{u}) (rank : Nat) :
    FieldMap (first := code) (next := code) (Map.identityMap A) rank :=
  constant (source := ⟨A, code.name⟩) (target := ⟨A, code.name⟩)
    (FamilyMap.identityFamily (Decoded code).projection)

theorem pointPreserves_id (source : Field code parameter) :
    PointPreserves (identityCube code rank) (Map.identityMap X) source source :=
  fun _ => rfl

theorem linePreserves_id (source : FibreLine code parameter) :
    LinePreserves (identityCube code rank) (Map.identityMap X) source source :=
  fun _ => rfl

end Identities

end NatCubical.Glue.Sections.SignatureDecodedFieldCubes
