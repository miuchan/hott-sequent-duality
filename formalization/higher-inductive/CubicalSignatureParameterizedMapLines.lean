import CubicalSignatureAlgebraMapCubes
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureAlgebraMapCubes

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeAlgebraMaps (UniverseField)

universe u

variable {source target : UniverseField.{u}} {base : Map source.base target.base} {rank : Nat}

abbrev ParamLine (base : Map source.base target.base) (rank : Nat) :=
  RelativeMapHomotopy ((forget source.family.family.total rank).thenMap (source.over.thenMap base)) target.over

def asParamRelative (cube : At base rank) :
    FamilyMap ((forget source.family.family.total rank).thenMap (source.over.thenMap base)) target.over
      (Map.identityMap target.base) := ⟨cube.value, cube.over⟩

private theorem asParamRelative_injective {one two : At (source := source) (target := target) base rank}
    (same : asParamRelative one = asParamRelative two) : one = two :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.value.apply point) same

/-- The newest coordinate of a map cube gives a relative homotopy. Every older coordinate
    remains a parameter of the actual source presheaf. -/
def readLine (cube : At base (rank+1)) : ParamLine base rank where
  line point := cube.value.apply (source.family.family.total.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2)
  lineAt point := (cube.over _).trans (((source.over.thenMap base).natural point.1 CubeSub.weaken).symm)
  natural point sub := (cube.value.natural _ sub.lift).trans
    (congrArg cube.value.apply (Prod.ext (restrict_weaken_lift source.family.family.total point.1 sub)
      (NamedLine.liftName_restrict point.2 sub)))

theorem readLine_end (cube : At base (rank+1)) (side : Bool) :
    (readLine cube).atEnd side = asParamRelative (restrict cube (CubeSub.close side : CubeSub (rank+1) rank)) := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact (cube.value.natural (source.family.family.total.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2)
    (CubeSub.close side)).trans (congrArg cube.value.apply (Prod.ext
      (restrict_weaken_close source.family.family.total point.1 side) (NamedLine.liftName_endpoint point.2 side)))

private def previous {d : Nat} (sub : CubeSub (rank+1) d) : CubeSub rank d := fun index => sub index.succ

private def cubeName {n d : Nat} (sub : CubeSub n d) : (representable n).At d := Quot.mk _ sub

private theorem rebuild {d : Nat} (sub : CubeSub (rank+1) d) :
    (previous sub).lift.thenDo (substituteNewest (sub 0)) = sub := by
  funext index
  refine Fin.cases rfl (fun name => ?_) index
  change ((sub name.succ).subst CubeSub.weaken).subst (substituteNewest (sub 0)) = sub name.succ
  rw [BoundSides.Dimension.subst_compose]
  exact (sub name.succ).subst_identity

private def nameAt (line : ParamLine (source := source) (target := target) base rank) {d : Nat}
    (point : source.family.family.total.At d) (cell : (representable (rank+1)).At d) : target.family.family.total.At d :=
  Quot.lift (fun sub : CubeSub (rank+1) d => target.family.family.total.restrict
    (line.line (point, Quot.mk _ (previous sub))) (substituteNewest (sub 0)))
    (fun first next agrees => by
      have tail : Quot.mk CubeEquivalent (previous first) = Quot.mk CubeEquivalent (previous next) :=
        Quot.sound (fun index valuation => agrees index.succ valuation)
      exact (target.family.family.total.congruent _ (substituteNewest_equiv (agrees 0))).trans
        (congrArg (fun p => target.family.family.total.restrict (line.line (point, p)) (substituteNewest (next 0))) tail))
    cell

/-- Recover the full cube by evaluating its relative line at the newest coordinate,
    with the older coordinates still varying freely. -/
def nameLine (line : ParamLine (source := source) (target := target) base rank) : At base (rank+1) where
  value := {
    apply point := nameAt line point.1 point.2
    natural := by
      rintro d e ⟨point, ⟨cell⟩⟩ sub
      let named : (Parameters source.family.family.total rank).At d := (point, cubeName (previous cell))
      change target.family.family.total.restrict
        (target.family.family.total.restrict (line.line named)
          (substituteNewest (cell 0))) sub =
        target.family.family.total.restrict
          (line.line ((Parameters source.family.family.total rank).restrict named sub))
          (substituteNewest ((cell 0).subst sub))
      rw [target.family.family.total.compose, substituteNewest_restrict, ← target.family.family.total.compose, line.natural] }
  over := by
    rintro d ⟨point, ⟨cell⟩⟩
    let named : (Parameters source.family.family.total rank).At d := (point, cubeName (previous cell))
    change target.over.apply (target.family.family.total.restrict
      (line.line named) (substituteNewest (cell 0))) = base.apply (source.over.apply point)
    rw [← target.over.natural, line.lineAt, target.base.compose]
    exact target.base.identity _

theorem name_readLine (cube : At base (rank+1)) : nameLine (readLine cube) = cube := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨point, ⟨cell⟩⟩
  refine (cube.value.natural _ _).trans (congrArg cube.value.apply (Prod.ext ?_ ?_))
  · exact (source.family.family.total.compose point CubeSub.weaken (substituteNewest (cell 0))).trans
      (source.family.family.total.identity point)
  · exact congrArg (Quot.mk _) (rebuild cell)

theorem paramLine_ext {one two : ParamLine (source := source) (target := target) base rank}
    (same : @one.line = @two.line) : one = two := by
  cases one
  cases two
  cases same
  rfl

theorem read_nameLine (line : ParamLine (source := source) (target := target) base rank) : readLine (nameLine line) = line := by
  apply paramLine_ext
  funext d point
  obtain ⟨member, ⟨cell⟩⟩ := point
  let named : (Parameters source.family.family.total rank).At d := (member, cubeName cell)
  change target.family.family.total.restrict
    (line.line ((Parameters source.family.family.total rank).restrict named CubeSub.weaken))
    (substituteNewest (.literal 0 true)) = line.line named
  rw [← line.natural, target.family.family.total.compose, substituteNewest_lift_weaken, target.family.family.total.identity]

theorem nameLine_end (line : ParamLine (source := source) (target := target) base rank) (side : Bool)
    (endCube : At base rank) (ends : line.atEnd side = asParamRelative endCube) :
    restrict (nameLine line) (CubeSub.close side : CubeSub (rank+1) rank) = endCube :=
  asParamRelative_injective ((readLine_end (nameLine line) side).symm.trans
    ((congrArg (fun line => line.atEnd side) (read_nameLine line)).trans ends))

/-- Compose two compatible map paths with the actual chosen Kan operation in the target. -/
def concatenate (first next : At (source := source) (target := target) base (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false)) :
    At base (rank+1) :=
  nameLine (RelativeMapHomotopy.concatenate target.family.kan (readLine first) (readLine next)
    ((readLine_end first true).trans ((congrArg asParamRelative joins).trans (readLine_end next false).symm)))

theorem concatenate_left (first next : At (source := source) (target := target) base (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false)) :
    restrict (concatenate first next joins) (CubeSub.close false : CubeSub (rank+1) rank) = restrict first (CubeSub.close false) :=
  nameLine_end _ false _ ((RelativeMapHomotopy.concatenate_left _ _ _ _).trans (readLine_end first false))

theorem concatenate_right (first next : At (source := source) (target := target) base (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false)) :
    restrict (concatenate first next joins) (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close true) :=
  nameLine_end _ true _ ((RelativeMapHomotopy.concatenate_right _ _ _ _).trans (readLine_end next true))

theorem readLine_restrict {degree : Nat} (cube : At (source := source) (target := target) base (rank+1))
    (sub : CubeSub rank degree) :
    readLine (restrict cube sub.lift) = (readLine cube).precompose (time source.family.family.total sub) := by
  apply paramLine_ext
  funext d point
  have parameterChange : (cubeMap sub.lift).apply (NamedLine.liftName point.2) =
      NamedLine.liftName ((cubeMap sub).apply point.2) := by
    induction point.2 using Quot.ind with
    | mk parameter => exact congrArg (Quot.mk _) (CubeSub.lift_compose sub parameter)
  exact congrArg cube.value.apply (Prod.ext rfl parameterChange)

private theorem concatenate_lines_congr {a a' b b' : ParamLine (source := source) (target := target) base rank}
    (first : a = a') (next : b = b') (joins : a.atEnd true = b.atEnd false) (joins' : a'.atEnd true = b'.atEnd false) :
    RelativeMapHomotopy.concatenate target.family.kan a b joins =
      RelativeMapHomotopy.concatenate target.family.kan a' b' joins' := by
  cases first
  cases next
  rfl

theorem concatenate_restrict {degree : Nat}
    (first next : At (source := source) (target := target) base (rank+1))
    (joins : restrict first (CubeSub.close true : CubeSub (rank+1) rank) = restrict next (CubeSub.close false))
    (sub : CubeSub rank degree)
    (after : restrict (restrict first sub.lift) (CubeSub.close true : CubeSub (degree+1) degree) =
      restrict (restrict next sub.lift) (CubeSub.close false)) :
    restrict (concatenate first next joins) sub.lift = concatenate (restrict first sub.lift) (restrict next sub.lift) after := by
  have equality := (readLine_restrict (concatenate first next joins) sub)
  have cancelLeft := read_nameLine (RelativeMapHomotopy.concatenate target.family.kan (readLine first) (readLine next)
    ((readLine_end first true).trans ((congrArg asParamRelative joins).trans (readLine_end next false).symm)))
  have cancelRight := read_nameLine (RelativeMapHomotopy.concatenate target.family.kan (readLine (restrict first sub.lift))
    (readLine (restrict next sub.lift))
    ((readLine_end (restrict first sub.lift) true).trans
      ((congrArg asParamRelative after).trans (readLine_end (restrict next sub.lift) false).symm)))
  refine (name_readLine _).symm.trans (congrArg nameLine ?_) |>.trans (name_readLine _)
  refine equality.trans ((congrArg (fun line => line.precompose (time source.family.family.total sub)) cancelLeft).trans ?_)
  refine (RelativeMapHomotopy.concatenate_precompose _ _ _ _ _).trans ?_
  exact (concatenate_lines_congr (readLine_restrict first sub).symm
    (readLine_restrict next sub).symm _ _).trans cancelRight.symm

theorem concatenate_congr {a a' b b' : At (source := source) (target := target) base (rank+1)}
    (first : a = a') (next : b = b')
    (join : restrict a (CubeSub.close true : CubeSub (rank+1) rank) = restrict b (CubeSub.close false))
    (join' : restrict a' (CubeSub.close true : CubeSub (rank+1) rank) = restrict b' (CubeSub.close false)) :
    concatenate a b join = concatenate a' b' join' := by
  cases first
  cases next
  rfl

end NatCubical.Glue.Sections.SignatureAlgebraMapCubes
