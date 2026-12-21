import CubicalSignatureNativePrefixCodeLineSignedTables

namespace NatCubical.Glue.Sections.SignatureNativeSignedTableFaces

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixCodeLineSignedTables
  (table name name_base atEndIso atEndIso_over atEndIso_backward_reads oppositeEndSingleton)
open RelativeMapHomotopy (endPosition)

universe u
noncomputable section

variable {A : Context.{u}} (side : Bool) (E : Fibrant.{u+1,u} A)

abbrev signedName : FamilyMap E.family.projection (table A side E).projection (endpointMap A side) :=
  ⟨name A side E, name_base A side E⟩

private abbrev liftEnd := (table A side E).reindexLift (endpointMap A side)
private abbrev readEnd := (table A side E).reindexFamilyMap (endpointMap A side)

private theorem named_via_chart {d : Nat} (x : E.family.total.At d) :
    (signedName side E).value.apply x =
      (readEnd side E).value.apply ((atEndIso A side E).backward.apply x) :=
  (atEndIso_backward_reads A side E x).symm

/-- Naming a value in its own signed table is Cartesian along the
    literal signed insertion, independently of any ambient Kan
    structure on the table. -/
def signedNameLift : (signedName side E).Lift where
  lift base point over := (atEndIso A side E).forward.apply ((liftEnd side E).lift base point over)
  lift_parameter base point over :=
    (atEndIso_over A side E _).trans ((liftEnd side E).lift_parameter base point over)
  lift_value base point over :=
    (named_via_chart side E _).trans ((congrArg (readEnd side E).value.apply
      ((atEndIso A side E).backward_forward ((liftEnd side E).lift base point over))).trans
        ((liftEnd side E).lift_value base point over))
  ext {d} {a b} same read := by
    apply (fun h => ((atEndIso A side E).forward_backward a).symm.trans
      ((congrArg (atEndIso A side E).forward.apply h).trans ((atEndIso A side E).forward_backward b)))
    apply (liftEnd side E).ext
    · have base (x : E.family.total.At d) : ((atEndIso A side E).backward.apply x).1 = x.1 :=
        (atEndIso_over A side E _).symm.trans (congrArg Sigma.fst ((atEndIso A side E).forward_backward x))
      exact (base a).trans (same.trans (base b).symm)
    · exact (named_via_chart side E a).symm.trans (read.trans (named_via_chart side E b))

private abbrev otherChart := (table A side E).reindexFamilyMap (endpointMap A (!side))
private abbrev otherLift := (table A side E).reindexLift (endpointMap A (!side))

/-- The other face has exactly the unique empty table. -/
def emptyAtOther : Map A (table A side E).total :=
  (oppositeEndSingleton A side E).sectionMap.thenMap (otherChart side E).value

theorem emptyAtOther_base {d : Nat} (p : A.At d) :
    ((emptyAtOther side E).apply p).1 = (endpointMap A (!side)).apply p :=
  ((otherChart side E).over _).trans (congrArg (endpointMap A (!side)).apply
    ((oppositeEndSingleton A side E).chosen p).property)

/-- On the opposite sign all actual table entries are determined by
    their base, in every degree. -/
theorem readOther {d : Nat} (p : A.At d) (point : (table A side E).total.At d)
    (same : point.1 = (endpointMap A (!side)).apply p) :
    point = (emptyAtOther side E).apply p := by
  let row := (otherLift side E).lift p point same
  have own : row = (oppositeEndSingleton A side E).sectionMap.apply p :=
    (oppositeEndSingleton A side E).thin p ((otherLift side E).lift_parameter p point same)
      ((oppositeEndSingleton A side E).chosen p).property
  exact ((otherLift side E).lift_value p point same).symm.trans (congrArg (otherChart side E).value.apply own)

end
end NatCubical.Glue.Sections.SignatureNativeSignedTableFaces
