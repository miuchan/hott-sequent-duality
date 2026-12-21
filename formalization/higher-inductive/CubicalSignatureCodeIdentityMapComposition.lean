import CubicalSignatureCodeIdentityMapCubes
import CubicalSignatureParameterizedMapLines

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SignatureNativeAlgebraMaps (IdentityField UniverseField)
open SignatureAlgebraMapCubes (At constant thenMap thenMap_restrict restrict_compose restrict_id
  concatenate concatenate_left concatenate_right concatenate_restrict concatenate_congr)

universe u

variable {source middle target : IdentityField.{u}} {base : Map source.base middle.base}
  {nextBase : Map middle.base target.base} {rank : Nat}

private theorem weaken_end {A B : UniverseField.{u}} {move : Map A.base B.base}
    (cube : At (source := A) (target := B) move rank) (side : Bool) :
    SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube (CubeSub.weaken : CubeSub rank (rank+1)))
      (CubeSub.close side) = cube :=
  (restrict_compose cube CubeSub.weaken (CubeSub.close side)).trans (restrict_id cube)

def firstPath (first : Square base rank) (next : Square nextBase rank) :
    At (source := source.endpoint false) (target := target.endpoint true) (base.thenMap nextBase) (rank+1) :=
  thenMap (SignatureAlgebraMapCubes.restrict first.lower (CubeSub.weaken : CubeSub rank (rank+1))) next.path

def nextPath (first : Square base rank) (next : Square nextBase rank) :
    At (source := source.endpoint false) (target := target.endpoint true) (base.thenMap nextBase) (rank+1) :=
  thenMap first.path (SignatureAlgebraMapCubes.restrict next.upper (CubeSub.weaken : CubeSub rank (rank+1)))

theorem firstPath_end (first : Square base rank) (next : Square nextBase rank) (side : Bool) :
    SignatureAlgebraMapCubes.restrict (firstPath first next) (CubeSub.close side : CubeSub (rank+1) rank) =
      thenMap first.lower (SignatureAlgebraMapCubes.restrict next.path (CubeSub.close side)) :=
  (thenMap_restrict _ _ (CubeSub.close side)).trans
    (congrArg (fun lower => thenMap lower (SignatureAlgebraMapCubes.restrict next.path (CubeSub.close side)))
      (weaken_end first.lower side))

theorem nextPath_end (first : Square base rank) (next : Square nextBase rank) (side : Bool) :
    SignatureAlgebraMapCubes.restrict (nextPath first next) (CubeSub.close side : CubeSub (rank+1) rank) =
      thenMap (SignatureAlgebraMapCubes.restrict first.path (CubeSub.close side)) next.upper :=
  (thenMap_restrict _ _ (CubeSub.close side)).trans
    (congrArg (thenMap (SignatureAlgebraMapCubes.restrict first.path (CubeSub.close side))) (weaken_end next.upper side))

theorem pathsJoin (first : Square base rank) (next : Square nextBase rank) :
    SignatureAlgebraMapCubes.restrict (firstPath first next) (CubeSub.close true : CubeSub (rank+1) rank) =
      SignatureAlgebraMapCubes.restrict (nextPath first next) (CubeSub.close false) :=
  (firstPath_end first next true).trans ((congrArg (thenMap first.lower) next.atTrue).trans
    ((congrArg (fun firstEnd => thenMap firstEnd next.upper) first.atFalse).symm.trans
      (nextPath_end first next false).symm))

/-- Whisker the two relative coherences and join them at their common map by the target's
    chosen Kan filler. All exterior variables are retained throughout. -/
def compose (first : Square base rank) (next : Square nextBase rank) : Square (base.thenMap nextBase) rank where
  lower := thenMap first.lower next.lower
  upper := thenMap first.upper next.upper
  path := concatenate (firstPath first next) (nextPath first next) (pathsJoin first next)
  atFalse := (concatenate_left _ _ _).trans ((firstPath_end first next false).trans
    (congrArg (thenMap first.lower) next.atFalse))
  atTrue := (concatenate_right _ _ _).trans ((nextPath_end first next true).trans
    (congrArg (fun firstEnd => thenMap firstEnd next.upper) first.atTrue))

private theorem weaken_restrict {A B : UniverseField.{u}} {move : Map A.base B.base} {degree : Nat}
    (cube : At (source := A) (target := B) move rank) (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube CubeSub.weaken) sub.lift =
      SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict cube sub) CubeSub.weaken :=
  (restrict_compose cube CubeSub.weaken sub.lift).trans
    ((congrArg (SignatureAlgebraMapCubes.restrict cube) (weaken_lift sub)).trans
      (restrict_compose cube sub CubeSub.weaken).symm)

theorem firstPath_restrict {degree : Nat} (first : Square base rank) (next : Square nextBase rank)
    (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (firstPath first next) sub.lift = firstPath (restrict first sub) (restrict next sub) :=
  (thenMap_restrict _ _ sub.lift).trans
    (congrArg (fun cube => thenMap cube (SignatureAlgebraMapCubes.restrict next.path sub.lift))
      (weaken_restrict first.lower sub))

theorem nextPath_restrict {degree : Nat} (first : Square base rank) (next : Square nextBase rank)
    (sub : CubeSub rank degree) :
    SignatureAlgebraMapCubes.restrict (nextPath first next) sub.lift = nextPath (restrict first sub) (restrict next sub) :=
  (thenMap_restrict _ _ sub.lift).trans
    (congrArg (thenMap (SignatureAlgebraMapCubes.restrict first.path sub.lift))
      (weaken_restrict next.upper sub))

theorem compose_restrict {degree : Nat} (first : Square base rank) (next : Square nextBase rank)
    (sub : CubeSub rank degree) :
    restrict (compose first next) sub = compose (restrict first sub) (restrict next sub) := by
  refine Square.ext (thenMap_restrict first.lower next.lower sub) (thenMap_restrict first.upper next.upper sub) ?_
  have left := firstPath_restrict first next sub
  have right := nextPath_restrict first next sub
  have join : SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict (firstPath first next) sub.lift)
        (CubeSub.close true : CubeSub (degree+1) degree) =
      SignatureAlgebraMapCubes.restrict (SignatureAlgebraMapCubes.restrict (nextPath first next) sub.lift)
        (CubeSub.close false) :=
    (congrArg (fun cube => SignatureAlgebraMapCubes.restrict cube (CubeSub.close true)) left).trans
      ((pathsJoin (restrict first sub) (restrict next sub)).trans
        (congrArg (fun cube => SignatureAlgebraMapCubes.restrict cube (CubeSub.close false)) right).symm)
  exact (concatenate_restrict (firstPath first next) (nextPath first next) (pathsJoin first next) sub join).trans
    (concatenate_congr left right join (pathsJoin (restrict first sub) (restrict next sub)))

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
