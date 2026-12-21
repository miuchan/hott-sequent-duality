import SyntacticCwFHoTTEndpointFrames
import SyntacticCwFHoTTPathSourceDisplay

namespace SyntacticCwF.HoTTComprehension.PathJointDisplay

open RawBinders (Expr)
open PathSourceDisplay (Presentation identityDisplay)

variable {X : TelescopeContext} (P Q : ContextPath contexts X)
  (f : Hom P.total Q.total)
  (source : thenDo f Q.source = P.source) (target : thenDo f Q.target = P.target)
  (A : TypeAt X)

private def namedLift {Y Z : TelescopeContext} (move : Hom Y Z) (B : TypeAt Z) (C : TypeAt Y)
    (compares : pullType B move = C) : Hom (extend C) (extend B) :=
  compares ▸ comprehension.lift B move

private theorem namedLift_project {Y Z : TelescopeContext} (move : Hom Y Z) (B : TypeAt Z) (C : TypeAt Y)
    (compares : pullType B move = C) :
    thenDo (namedLift move B C compares) (project B) = thenDo (project C) move := by
  cases compares
  exact comprehension.lift_project B move

private theorem writtenValue {Y : TelescopeContext} {B C : TypeAt Y} (equal : B = C)
    {a : TermAt B} {b : TermAt C} (same : HEq a b) : a.val = b.val := by
  cases equal
  exact congrArg Subtype.val (eq_of_heq same)

private theorem namedLift_last {Y Z : TelescopeContext} (move : Hom Y Z) (B : TypeAt Z) (C : TypeAt Y)
    (compares : pullType B move = C) :
    (namedLift move B C compares).val 0 = .var 0 := by
  cases compares
  let u := identity (extend (pullType B move))
  have values := comprehension.lift_member B move u
  have types :
      pullType B (thenDo (thenDo u (comprehension.lift B move)) (project B)) =
        pullType (pullType B move) (thenDo u (project (pullType B move))) :=
    (congrArg (pullType B) ((contexts.assoc _ _ _).trans
      ((congrArg (thenDo u) (comprehension.lift_project B move)).trans (contexts.assoc _ _ _).symm))).trans
        (pullType_comp B move (thenDo u (project (pullType B move)))).symm
  have reads := writtenValue types values
  have unit : thenDo u (comprehension.lift B move) = comprehension.lift B move := contexts.id_then _
  change (thenDo u (comprehension.lift B move)).val 0 = _ at reads
  rw [unit] at reads
  exact reads

private def displayNamedLift {Y Z : TelescopeContext} {move : Hom Y Z} (B : TypeAt Z) (C : TypeAt Y)
    (compares : pullType B move = C) (displayed : Presentation move) :
    Presentation (namedLift move B C compares) := by
  cases compares
  exact displayed.pullAcrossExtension B

include source in
private theorem leftType :
    pullType (PathExtension.LeftDomain Q A) f = PathExtension.LeftDomain P A :=
  (pullType_comp A Q.source f).trans (congrArg (pullType A) source)

def leftFrame : Hom (extend (PathExtension.LeftDomain P A)) (extend (PathExtension.LeftDomain Q A)) :=
  namedLift f (PathExtension.LeftDomain Q A) (PathExtension.LeftDomain P A) (leftType P Q f source A)

include target in
private theorem rightType :
    pullType (PathExtension.RightDomain Q A) (leftFrame P Q f source A) = PathExtension.RightDomain P A := by
  let pre := project (PathExtension.LeftDomain P A)
  have mapRead := namedLift_project f (PathExtension.LeftDomain Q A) (PathExtension.LeftDomain P A)
    (leftType P Q f source A)
  exact (pullType_comp (pullType A Q.target) (project (PathExtension.LeftDomain Q A))
    (leftFrame P Q f source A)).trans
      ((congrArg (pullType (pullType A Q.target)) mapRead).trans
        ((pullType_comp (pullType A Q.target) f pre).symm.trans
          (congrArg (fun B => pullType B pre)
            ((pullType_comp A Q.target f).trans (congrArg (pullType A) target)))))

/-- Both endpoint member variables lift the old map by its actual
    successive dependent display pullbacks. -/
def frame : Hom (PathExtension.BeforeProof P A) (PathExtension.BeforeProof Q A) :=
  namedLift (leftFrame P Q f source A) (PathExtension.RightDomain Q A) (PathExtension.RightDomain P A)
    (rightType P Q f source target A)

theorem frame_prefix :
    thenDo (frame P Q f source target A) (PathExtension.oldPath Q A) =
      thenDo (PathExtension.oldPath P A) f :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun arrow => thenDo arrow (project (PathExtension.LeftDomain Q A)))
      (namedLift_project (leftFrame P Q f source A) _ _ (rightType P Q f source target A))).trans
      ((contexts.assoc _ _ _).trans
        ((congrArg (thenDo (project (PathExtension.RightDomain P A)))
          (namedLift_project f _ _ (leftType P Q f source A))).trans (contexts.assoc _ _ _).symm)))

theorem frame_left :
    thenDo (frame P Q f source target A) (PathExtension.leftRead Q A) = PathExtension.leftRead P A := by
  let before := frame P Q f source target A
  have bases : thenDo before (PathExtension.leftBase Q A) = PathExtension.leftBase P A :=
    (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun arrow => thenDo arrow Q.source) (frame_prefix P Q f source target A)).trans
        ((contexts.assoc _ _ _).trans (congrArg (thenDo (PathExtension.oldPath P A)) source)))
  have memberRead :
      (PathExtension.lowerMember Q A).val.substitute before.val = (PathExtension.lowerMember P A).val := by
    change (thenDo (namedLift (leftFrame P Q f source A) _ _ (rightType P Q f source target A))
      (project (PathExtension.RightDomain Q A))).val 0 = _
    rw [namedLift_project (leftFrame P Q f source A) _ _ (rightType P Q f source target A)]
    change ((leftFrame P Q f source A).val 0).substitute (project (PathExtension.RightDomain P A)).val = _
    have reads : (leftFrame P Q f source A).val 0 = .var 0 :=
      namedLift_last f _ _ (leftType P Q f source A)
    rw [reads]
    rfl
  apply Subtype.ext
  funext name
  exact Fin.cases memberRead (fun older => congrArg (fun arrow => arrow.val older) bases) name

theorem frame_right :
    thenDo (frame P Q f source target A) (PathExtension.rightRead Q A) = PathExtension.rightRead P A := by
  let before := frame P Q f source target A
  have bases : thenDo before (PathExtension.rightBase Q A) = PathExtension.rightBase P A :=
    (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun arrow => thenDo arrow Q.target) (frame_prefix P Q f source target A)).trans
        ((contexts.assoc _ _ _).trans (congrArg (thenDo (PathExtension.oldPath P A)) target)))
  have memberRead :
      (PathExtension.upperMember Q A).val.substitute before.val = (PathExtension.upperMember P A).val := by
    change before.val 0 = .var 0
    exact namedLift_last _ _ _ (rightType P Q f source target A)
  apply Subtype.ext
  funext name
  exact Fin.cases memberRead (fun older => congrArg (fun arrow => arrow.val older) bases) name

def frameDisplay (earlier : Presentation f) : Presentation (frame P Q f source target A) :=
  displayNamedLift _ _ (rightType P Q f source target A)
    (displayNamedLift _ _ (leftType P Q f source A) earlier)

section Telescope

open EndpointFrames (interleaved endContext extendEndpoints ext)

variable {base : TelescopeContext} (tower : Telescope comprehension base X)

abbrev oldPath := (telescopeInduction base tower).path
abbrev endpointPair := interleaved base tower
abbrev endpointFrame := endContext (endpointPair tower)

def readsBoth : Hom (oldPath tower).total (endpointFrame tower).total :=
  (endpointPair tower).lift (oldPath tower).source (oldPath tower).target (telescopeInduction_over base tower)

theorem readsBoth_left : thenDo (readsBoth tower) (endpointFrame tower).source = (oldPath tower).source :=
  (endpointPair tower).lift_left _ _ _

theorem readsBoth_right : thenDo (readsBoth tower) (endpointFrame tower).target = (oldPath tower).target :=
  (endpointPair tower).lift_right _ _ _

private theorem successor (A : TypeAt X) :
    readsBoth (.snoc tower A) =
      thenDo (project (PathExtension.proofType (oldPath tower) A
        (PathExtension.transportFromElimination (oldPath tower) A (telescopeInduction base tower).eliminate)))
        (frame (oldPath tower) (endpointFrame tower) (readsBoth tower) (readsBoth_left tower) (readsBoth_right tower) A) := by
  let previous := oldPath tower
  let destination := endpointFrame tower
  let move := frame previous destination (readsBoth tower) (readsBoth_left tower) (readsBoth_right tower) A
  let T := PathExtension.proofType previous A
    (PathExtension.transportFromElimination previous A (telescopeInduction base tower).eliminate)
  apply EndpointFrames.ext (endpointPair tower) A
  · exact (readsBoth_left (.snoc tower A)).trans
      ((contexts.assoc (project T) move (EndpointFrames.left (endpointPair tower) A)).trans
        (congrArg (thenDo (project T))
          (frame_left previous destination (readsBoth tower) (readsBoth_left tower) (readsBoth_right tower) A))).symm
  · exact (readsBoth_right (.snoc tower A)).trans
      ((contexts.assoc (project T) move (EndpointFrames.right (endpointPair tower) A)).trans
        (congrArg (thenDo (project T))
          (frame_right previous destination (readsBoth tower) (readsBoth_left tower) (readsBoth_right tower) A))).symm

/-- The joint endpoint map of the recursively constructed written
    contextual path is a finite display up to a strict comparison.
    The chosen joint endpoint context has actual interleaved variables. -/
def jointDisplay (base : TelescopeContext) :
    ∀ {X : TelescopeContext} (tower : Telescope comprehension base X), Presentation (readsBoth tower)
  | _, .empty => identityDisplay base
  | _, .snoc prior A =>
    let previous := oldPath prior
    let destination := endpointFrame prior
    let T := PathExtension.proofType previous A
      (PathExtension.transportFromElimination previous A (telescopeInduction base prior).eliminate)
    (successor prior A).symm ▸
      (frameDisplay previous destination (readsBoth prior) (readsBoth_left prior) (readsBoth_right prior) A
        (jointDisplay base prior)).add T

end Telescope
end SyntacticCwF.HoTTComprehension.PathJointDisplay
