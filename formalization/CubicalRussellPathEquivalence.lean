import CubicalNaturalLineEquivalence
import CubicalRussellEquivPath

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub)

universe u

/-- Interpret every generalized exterior cube as the whole line that
    retains the newly bound interval variable. -/
def representableTypeLine (d : Nat) : NaturalTypeLine (representable d) (representable (d+1)) where
  line parameter := Quot.lift (fun sub => Quot.mk _ sub.lift)
    (fun _ _ same => Quot.sound same.lift) parameter
  natural parameter further := by
    induction parameter using Quot.ind with
    | mk sub => exact congrArg (Quot.mk _) (CubeSub.lift_compose sub further)

theorem representableTypeLine_end (d : Nat) (side : Bool) :
    (representableTypeLine d).endMap side = cubeMap (CubeSub.close side) := by
  apply Map.equal_of_apply_eq
  intro e parameter
  induction parameter using Quot.ind with
  | mk sub => exact congrArg (Quot.mk _) (CubeSub.lift_close sub side)

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

theorem codePath_end (side : Bool) :
    russellUniverse.restrict path.value (CubeSub.close side) = if side then B else A :=
  (path.endpoint side).trans ((if side then B else A).classify_generic)

theorem typeLine_end (side : Bool) :
    (representableTypeLine d).endType path.value side = if side then B else A :=
  (congrArg path.value.reindex (representableTypeLine_end d side)).trans (codePath_end A B path side)

/-- Every actual code path induces forward transport and uniform
    extension of all its actual relative homotopy fibres. -/
def pathToEquivalence : RelativeEquivalence A B :=
  (representableTypeLine d).equivalenceAt path.value (typeLine_end A B path false) (typeLine_end A B path true)

def codePathInclude (side : Bool) :
    FamilyMap (if side then B else A).family.projection path.value.family.projection
      ((representableTypeLine d).endMap side) :=
  (representableTypeLine d).includeEndpoint path.value side (typeLine_end A B path side)

theorem pathToEquivalence_transport {e : Nat} (member : A.family.total.At e) :
    (codePathInclude A B path true).value.apply ((pathToEquivalence A B path).forward.value.apply member) =
    path.value.kan.lineForward ((representableTypeLine d).line member.1)
      ((codePathInclude A B path false).value.apply member) ((codePathInclude A B path false).over member) :=
  (representableTypeLine d).equivalenceAt_transport path.value
    (typeLine_end A B path false) (typeLine_end A B path true) member

end NatCubical.Glue.Sections.Russell
