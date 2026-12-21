import SyntacticCwFHoTTTelescopeEndpoints

namespace SyntacticCwF.HoTTComprehension.EndpointFrames

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open HoTTJudgments (HasTerm)
open RawBinders (Expr)

variable {X base Z : TelescopeContext} {projection : Hom X base}
  (old : Pullback (D := contexts) projection projection) (A : TypeAt X)

/-- The endpoint pair can be regarded as a path context for the
    two-member frame, whose construction only uses its endpoints. -/
def endContext : ContextPath contexts X where
  total := old.apex
  source := old.left
  target := old.right
  refl := old.lift (identity X) (identity X) rfl
  refl_source := old.lift_left _ _ _
  refl_target := old.lift_right _ _ _

abbrev Frame := PathExtension.BeforeProof (endContext old) A

def left : Hom (Frame old A) (extend A) := PathExtension.leftRead (endContext old) A
def right : Hom (Frame old A) (extend A) := PathExtension.rightRead (endContext old) A
def prefixMap : Hom (Frame old A) old.apex := PathExtension.oldPath (endContext old) A

theorem left_base :
    thenDo (left old A) (project A) = thenDo (prefixMap old A) old.left := rfl

theorem right_base :
    thenDo (right old A) (project A) = thenDo (prefixMap old A) old.right := rfl

private theorem square :
    thenDo (left old A) (thenDo (project A) projection) =
      thenDo (right old A) (thenDo (project A) projection) := by
  calc
    _ = thenDo (thenDo (left old A) (project A)) projection := (contexts.assoc _ _ _).symm
    _ = thenDo (thenDo (prefixMap old A) old.left) projection :=
      congrArg (fun f => thenDo f projection) (left_base old A)
    _ = thenDo (prefixMap old A) (thenDo old.left projection) := contexts.assoc _ _ _
    _ = thenDo (prefixMap old A) (thenDo old.right projection) :=
      congrArg (thenDo (prefixMap old A)) old.square
    _ = thenDo (thenDo (prefixMap old A) old.right) projection := (contexts.assoc _ _ _).symm
    _ = thenDo (thenDo (right old A) (project A)) projection :=
      congrArg (fun f => thenDo f projection) (right_base old A).symm
    _ = _ := contexts.assoc _ _ _

private theorem pullback_ext {Q : TelescopeContext} {first next : Hom Q old.apex}
    (atFirst : thenDo first old.left = thenDo next old.left)
    (atNext : thenDo first old.right = thenDo next old.right) :
    first = next := by
  let l := thenDo next old.left
  let r := thenDo next old.right
  have sides : thenDo l projection = thenDo r projection :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo next) old.square).trans (contexts.assoc _ _ _).symm)
  exact (old.unique l r sides first atFirst atNext).trans (old.unique l r sides next rfl rfl).symm

/-- The typed projections of the two-member frame jointly detect
    its original prefix and both newly bound variables. -/
theorem ext {Q : TelescopeContext} {first next : Hom Q (Frame old A)}
    (atFirst : thenDo first (left old A) = thenDo next (left old A))
    (atNext : thenDo first (right old A) = thenDo next (right old A)) :
    first = next := by
  have baseRead (f : Hom Q (Frame old A)) (r : Hom (Frame old A) (extend A)) (p : Hom old.apex X)
      (square : thenDo r (project A) = thenDo (prefixMap old A) p) :
      thenDo (thenDo f r) (project A) = thenDo (thenDo f (prefixMap old A)) p :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo f) square).trans (contexts.assoc _ _ _).symm)
  have prior : thenDo first (prefixMap old A) = thenDo next (prefixMap old A) := pullback_ext old
    ((baseRead first _ _ (left_base old A)).symm.trans
      ((congrArg (fun f => thenDo f (project A)) atFirst).trans (baseRead next _ _ (left_base old A))))
    ((baseRead first _ _ (right_base old A)).symm.trans
      ((congrArg (fun f => thenDo f (project A)) atNext).trans (baseRead next _ _ (right_base old A))))
  apply Subtype.ext
  funext address
  refine Fin.cases ?_ ?_ address
  · exact congrArg (fun arrow : Hom Q (extend A) => arrow.val 0) atNext
  · intro earlier
    refine Fin.cases ?_ ?_ earlier
    · exact congrArg (fun arrow : Hom Q (extend A) => arrow.val 0) atFirst
    · intro oldest
      exact congrArg (fun arrow : Hom Q old.apex => arrow.val oldest) prior

section Name

variable (first next : Hom Z (extend A))
  (agrees : thenDo first (thenDo (project A) projection) = thenDo next (thenDo (project A) projection))

include agrees in
private theorem oldAgreement : thenDo (thenDo first (project A)) projection = thenDo (thenDo next (project A)) projection :=
  (contexts.assoc _ _ _).trans (agrees.trans (contexts.assoc _ _ _).symm)

private def namedPrefix : Hom Z old.apex :=
  old.lift (thenDo first (project A)) (thenDo next (project A)) (oldAgreement A first next agrees)

private theorem prefix_left : thenDo (namedPrefix old A first next agrees) old.left = thenDo first (project A) :=
  old.lift_left _ _ _

private theorem prefix_right : thenDo (namedPrefix old A first next agrees) old.right = thenDo next (project A) :=
  old.lift_right _ _ _

private def namedFirst : Hom Z (extend (PathExtension.LeftDomain (endContext old) A)) := by
  let oldCoordinates := namedPrefix old A first next agrees
  let value := member A first
  have typeRead : pullType (PathExtension.LeftDomain (endContext old) A) oldCoordinates =
      pullType A (thenDo first (project A)) :=
    (pullType_comp A old.left oldCoordinates).trans (congrArg (pullType A) (prefix_left old A first next agrees))
  exact pair (PathExtension.LeftDomain (endContext old) A) oldCoordinates
    ⟨value.val, (congrArg Subtype.val typeRead).symm ▸ value.property⟩

/-- Name the original two endpoint substitutions by their complete
    common prefix, followed by their actual two final members. -/
def name : Hom Z (Frame old A) := by
  let left := namedFirst old A first next agrees
  let B := PathExtension.RightDomain (endContext old) A
  let earlier := project (PathExtension.LeftDomain (endContext old) A)
  let value := member A next
  have typeRead : pullType B left = pullType A (thenDo next (project A)) :=
    (pullType_comp (pullType A old.right) earlier left).trans
      ((congrArg (pullType (pullType A old.right)) (pair_project (PathExtension.LeftDomain (endContext old) A) _ _)).trans
        ((pullType_comp A old.right (namedPrefix old A first next agrees)).trans
          (congrArg (pullType A) (prefix_right old A first next agrees))))
  exact pair B left ⟨value.val, (congrArg Subtype.val typeRead).symm ▸ value.property⟩

theorem name_prefix : thenDo (name old A first next agrees) (prefixMap old A) = namedPrefix old A first next agrees :=
  (contexts.assoc _ _ _).symm.trans
    ((congrArg (fun f => thenDo f (project (PathExtension.LeftDomain (endContext old) A))) (pair_project _ _ _)).trans
      (pair_project _ _ _))

theorem name_left : thenDo (name old A first next agrees) (left old A) = first := by
  have bases :
      thenDo (name old A first next agrees) (thenDo (prefixMap old A) old.left) = thenDo first (project A) :=
    (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun f => thenDo f old.left) (name_prefix old A first next agrees)).trans (prefix_left old A first next agrees))
  apply Subtype.ext
  funext address
  exact Fin.cases rfl (fun older => congrArg (fun f => f.val older) bases) address

theorem name_right : thenDo (name old A first next agrees) (right old A) = next := by
  have bases :
      thenDo (name old A first next agrees) (thenDo (prefixMap old A) old.right) = thenDo next (project A) :=
    (contexts.assoc _ _ _).symm.trans
      ((congrArg (fun f => thenDo f old.right) (name_prefix old A first next agrees)).trans (prefix_right old A first next agrees))
  apply Subtype.ext
  funext address
  exact Fin.cases rfl (fun older => congrArg (fun f => f.val older) bases) address

end Name

/-- The original dependent family on both endpoint sides produces the
    actual endpoint pullback over the same base, with the two members
    in the prefix before any new identity declaration. -/
def extendEndpoints : Pullback (D := contexts) (thenDo (project A) projection) (thenDo (project A) projection) where
  apex := Frame old A
  left := left old A
  right := right old A
  square := square old A
  lift := name old A
  lift_left := name_left old A
  lift_right := name_right old A
  unique first next agrees _found atFirst atNext :=
    ext old A (atFirst.trans (name_left old A first next agrees).symm)
      (atNext.trans (name_right old A first next agrees).symm)

variable (base : TelescopeContext)

def interleaved : ∀ {X : TelescopeContext} (tower : Telescope comprehension base X),
    Pullback (D := contexts) tower.projection tower.projection
  | _, .empty => TelescopeEndpoints.ordered (.empty : Telescope comprehension base base)
  | _, .snoc older last => extendEndpoints (interleaved older) last

end SyntacticCwF.HoTTComprehension.EndpointFrames
