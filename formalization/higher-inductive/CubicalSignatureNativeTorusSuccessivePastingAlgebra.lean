import CubicalSignatureNativeTorusSquareMotion
import CubicalSignatureNativeTorusDeclaredRelationCoherence

namespace NatCubical.Glue.Sections.SignatureNativeTorusSuccessivePastingAlgebra

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCells.BasedSquare (Motion postcompose postcompose_reverse)
open SignatureNativeTorusDeclaredRelationCoherence (paste)

universe u

variable {E A : Context.{u}} {over : Map E A}
  {F B : Context.{u}} {target : Map F B} {base : Map A B} {d : Nat}
  {parameter : A.At d} {point : E.At d} {a₀ a₁ c₀ c₁ : E.At (d+1)} {b₀ b₁ : F.At (d+1)}
  (maps : FamilyMap over target base) (sourceKan : Kan Cofibrations.original over) (targetKan : Kan Cofibrations.original target)
  (first : BasedSquare over parameter point a₀ c₀) (whole : BasedSquare over parameter point a₀ a₁)
  (last : BasedSquare over parameter point a₁ c₁)
  (nextFirst : BasedSquare target (base.apply parameter) (maps.value.apply point) (maps.value.apply c₀) b₀)
  (nextLast : BasedSquare target (base.apply parameter) (maps.value.apply point) (maps.value.apply c₁) b₁)

/-- Apply the chosen pasting operation twice, transporting the whole
    intermediate square through the second family map. -/
abbrev successive := paste targetKan nextFirst (postcompose maps (paste sourceKan first whole last)) nextLast

private abbrev left := postcompose maps first
private abbrev middle := postcompose maps whole
private abbrev right := postcompose maps last

private abbrev separateFirst := paste targetKan nextFirst
  ((left maps first).reverse.thenDo targetKan (postcompose maps (whole.thenDo sourceKan last))) nextLast

private abbrev separateBoth := paste targetKan nextFirst
  ((left maps first).reverse.thenDo targetKan ((middle maps whole).thenDo targetKan (right maps last))) nextLast

private abbrev regroupFirst := nextFirst.reverse.thenDo targetKan
  ((left maps first).reverse.thenDo targetKan (((middle maps whole).thenDo targetKan (right maps last)).thenDo targetKan nextLast))

private abbrev regroupLast := nextFirst.reverse.thenDo targetKan
  ((left maps first).reverse.thenDo targetKan ((middle maps whole).thenDo targetKan ((right maps last).thenDo targetKan nextLast)))

private abbrev regroupBoth := (nextFirst.reverse.thenDo targetKan (left maps first).reverse).thenDo targetKan
  ((middle maps whole).thenDo targetKan ((right maps last).thenDo targetKan nextLast))

/-- Paste a single transported source square with the two successive
    endpoint comparisons, with their order fixed by the declared relation. -/
abbrev grouped := paste targetKan ((left maps first).thenDo targetKan nextFirst) (middle maps whole)
  ((right maps last).thenDo targetKan nextLast)

def distributeFirst : Motion (successive maps sourceKan targetKan first whole last nextFirst nextLast)
    (separateFirst maps sourceKan targetKan first whole last nextFirst nextLast) :=
  let motion := (Motion.postcomposePaste sourceKan maps targetKan first.reverse (whole.thenDo sourceKan last)).symm
  let reversed := congrArg (fun named => named.thenDo targetKan (postcompose maps (whole.thenDo sourceKan last)))
    (postcompose_reverse maps first)
  (Motion.constant nextFirst.reverse).thenDo targetKan
    ((motion.relabel rfl reversed).thenDo targetKan (Motion.constant nextLast))

def distributeLast : Motion (separateFirst maps sourceKan targetKan first whole last nextFirst nextLast)
    (separateBoth maps targetKan first whole last nextFirst nextLast) :=
  let motion := (Motion.postcomposePaste sourceKan maps targetKan whole last).symm
  let inside := (Motion.constant (left maps first).reverse).thenDo targetKan motion
  (Motion.constant nextFirst.reverse).thenDo targetKan (inside.thenDo targetKan (Motion.constant nextLast))

variable (pointAt : over.apply point = parameter)

include pointAt in
private theorem targetPointAt : target.apply (maps.value.apply point) = base.apply parameter :=
  (maps.over point).trans (congrArg base.apply pointAt)

def associateFirst : Motion (separateBoth maps targetKan first whole last nextFirst nextLast)
    (regroupFirst maps targetKan first whole last nextFirst nextLast) :=
  let motion := Motion.associate targetKan (targetPointAt maps pointAt) (left maps first).reverse
    ((middle maps whole).thenDo targetKan (right maps last)) nextLast
  (Motion.constant nextFirst.reverse).thenDo targetKan motion.symm

def associateLast : Motion (regroupFirst maps targetKan first whole last nextFirst nextLast)
    (regroupLast maps targetKan first whole last nextFirst nextLast) :=
  let motion := (Motion.associate targetKan (targetPointAt maps pointAt) (middle maps whole) (right maps last) nextLast).symm
  (Motion.constant nextFirst.reverse).thenDo targetKan ((Motion.constant (left maps first).reverse).thenDo targetKan motion)

def associateBoth : Motion (regroupLast maps targetKan first whole last nextFirst nextLast)
    (regroupBoth maps targetKan first whole last nextFirst nextLast) :=
  Motion.associate targetKan (targetPointAt maps pointAt) nextFirst.reverse (left maps first).reverse
    ((middle maps whole).thenDo targetKan ((right maps last).thenDo targetKan nextLast))

def reverseFirst : Motion (regroupBoth maps targetKan first whole last nextFirst nextLast)
    (grouped maps targetKan first whole last nextFirst nextLast) :=
  (Motion.reversePaste targetKan (targetPointAt maps pointAt) (left maps first) nextFirst).thenDo targetKan
    (Motion.constant ((middle maps whole).thenDo targetKan ((right maps last).thenDo targetKan nextLast)))

section Substitution

variable {e : Nat} (sub : CubeSub d e) {newBase : A.At e} {newPoint : E.At e}
  {a₀' a₁' c₀' c₁' : E.At (e+1)} {b₀' b₁' : F.At (e+1)}
  (first' : BasedSquare over newBase newPoint a₀' c₀') (whole' : BasedSquare over newBase newPoint a₀' a₁')
  (last' : BasedSquare over newBase newPoint a₁' c₁')
  (nextFirst' : BasedSquare target (base.apply newBase) (maps.value.apply newPoint) (maps.value.apply c₀') b₀')
  (nextLast' : BasedSquare target (base.apply newBase) (maps.value.apply newPoint) (maps.value.apply c₁') b₁')
  (baseEq : A.restrict parameter sub = newBase) (pointEq : E.restrict point sub = newPoint)
  (firstEq : E.restrict first.value sub.lift.lift = first'.value)
  (wholeEq : E.restrict whole.value sub.lift.lift = whole'.value)
  (lastEq : E.restrict last.value sub.lift.lift = last'.value)
  (nextFirstEq : F.restrict nextFirst.value sub.lift.lift = nextFirst'.value)
  (nextLastEq : F.restrict nextLast.value sub.lift.lift = nextLast'.value)

include baseEq in
private theorem targetBaseEq : B.restrict (base.apply parameter) sub = base.apply newBase :=
  (base.natural parameter sub).trans (congrArg base.apply baseEq)

include pointEq in
private theorem targetPointEq : F.restrict (maps.value.apply point) sub = maps.value.apply newPoint :=
  (maps.value.natural point sub).trans (congrArg maps.value.apply pointEq)

include baseEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem distributeFirst_natural :
    F.restrict (distributeFirst maps sourceKan targetKan first whole last nextFirst nextLast).cube.value sub.lift.lift.lift =
      (distributeFirst maps sourceKan targetKan first' whole' last' nextFirst' nextLast').cube.value := by
  unfold distributeFirst
  refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
  · exact Motion.constant_natural sub _ _ (Motion.reverse_value_natural sub nextFirst nextFirst' nextFirstEq)
  · refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
    · exact Motion.symm_natural _ sub _
        (Motion.postcomposePaste_natural sourceKan sub maps targetKan first.reverse (whole.thenDo sourceKan last)
          first'.reverse (whole'.thenDo sourceKan last') baseEq (Motion.reverse_value_natural sub first first' firstEq)
          (Motion.thenDo_pull_base sourceKan sub baseEq whole last whole' last' wholeEq lastEq))
    · exact Motion.constant_natural sub _ _ nextLastEq

include baseEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem distributeLast_natural :
    F.restrict (distributeLast maps sourceKan targetKan first whole last nextFirst nextLast).cube.value sub.lift.lift.lift =
      (distributeLast maps sourceKan targetKan first' whole' last' nextFirst' nextLast').cube.value := by
  unfold distributeLast
  refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
  · exact Motion.constant_natural sub _ _ (Motion.reverse_value_natural sub nextFirst nextFirst' nextFirstEq)
  · refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
    · refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
      · exact Motion.constant_natural sub _ _
          (Motion.reverse_value_natural sub _ _ (Motion.postcompose_value_natural sub maps first first' firstEq))
      · exact Motion.symm_natural _ sub _ (Motion.postcomposePaste_natural sourceKan sub maps targetKan
          whole last whole' last' baseEq wholeEq lastEq)
    · exact Motion.constant_natural sub _ _ nextLastEq

variable (pointAt' : over.apply newPoint = newBase)

include baseEq pointEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem associateFirst_natural :
    F.restrict (associateFirst maps targetKan first whole last nextFirst nextLast pointAt).cube.value sub.lift.lift.lift =
      (associateFirst maps targetKan first' whole' last' nextFirst' nextLast' pointAt').cube.value := by
  unfold associateFirst
  refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
  · exact Motion.constant_natural sub _ _ (Motion.reverse_value_natural sub nextFirst nextFirst' nextFirstEq)
  · exact Motion.symm_natural _ sub _ (BasedSquare.associator_natural (targetPointAt maps pointAt)
      (left maps first).reverse ((middle maps whole).thenDo targetKan (right maps last)) targetKan nextLast sub
      (targetPointAt maps pointAt') (targetPointEq maps sub pointEq)
      (left maps first').reverse ((middle maps whole').thenDo targetKan (right maps last')) nextLast'
      (Motion.reverse_value_natural sub _ _ (Motion.postcompose_value_natural sub maps first first' firstEq))
      (Motion.thenDo_pull_base targetKan sub (targetBaseEq sub baseEq) _ _ _ _
        (Motion.postcompose_value_natural sub maps whole whole' wholeEq) (Motion.postcompose_value_natural sub maps last last' lastEq))
      nextLastEq)

include baseEq pointEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem associateLast_natural :
    F.restrict (associateLast maps targetKan first whole last nextFirst nextLast pointAt).cube.value sub.lift.lift.lift =
      (associateLast maps targetKan first' whole' last' nextFirst' nextLast' pointAt').cube.value := by
  unfold associateLast
  refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
  · exact Motion.constant_natural sub _ _ (Motion.reverse_value_natural sub nextFirst nextFirst' nextFirstEq)
  · refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
    · exact Motion.constant_natural sub _ _
        (Motion.reverse_value_natural sub _ _ (Motion.postcompose_value_natural sub maps first first' firstEq))
    · exact Motion.symm_natural _ sub _ (BasedSquare.associator_natural (targetPointAt maps pointAt)
        (middle maps whole) (right maps last) targetKan nextLast sub
        (targetPointAt maps pointAt') (targetPointEq maps sub pointEq) (middle maps whole') (right maps last') nextLast'
        (Motion.postcompose_value_natural sub maps whole whole' wholeEq)
        (Motion.postcompose_value_natural sub maps last last' lastEq) nextLastEq)

include baseEq pointEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem associateBoth_natural :
    F.restrict (associateBoth maps targetKan first whole last nextFirst nextLast pointAt).cube.value sub.lift.lift.lift =
      (associateBoth maps targetKan first' whole' last' nextFirst' nextLast' pointAt').cube.value :=
  BasedSquare.associator_natural (targetPointAt maps pointAt) nextFirst.reverse (left maps first).reverse targetKan
    ((middle maps whole).thenDo targetKan ((right maps last).thenDo targetKan nextLast)) sub
    (targetPointAt maps pointAt') (targetPointEq maps sub pointEq) nextFirst'.reverse (left maps first').reverse
    ((middle maps whole').thenDo targetKan ((right maps last').thenDo targetKan nextLast'))
    (Motion.reverse_value_natural sub nextFirst nextFirst' nextFirstEq)
    (Motion.reverse_value_natural sub _ _ (Motion.postcompose_value_natural sub maps first first' firstEq))
    (Motion.thenDo_pull_base targetKan sub (targetBaseEq sub baseEq) _ _ _ _
      (Motion.postcompose_value_natural sub maps whole whole' wholeEq)
      (Motion.thenDo_pull_base targetKan sub (targetBaseEq sub baseEq) _ _ _ _
        (Motion.postcompose_value_natural sub maps last last' lastEq) nextLastEq))

include baseEq pointEq firstEq wholeEq lastEq nextFirstEq nextLastEq in
theorem reverseFirst_natural :
    F.restrict (reverseFirst maps targetKan first whole last nextFirst nextLast pointAt).cube.value sub.lift.lift.lift =
      (reverseFirst maps targetKan first' whole' last' nextFirst' nextLast' pointAt').cube.value := by
  unfold reverseFirst
  refine Motion.thenDo_natural _ targetKan sub (targetBaseEq sub baseEq) _ _ _ ?_ ?_
  · exact BasedSquare.reversal_natural (targetPointAt maps pointAt) (left maps first) nextFirst targetKan sub
      (targetPointAt maps pointAt') (targetPointEq maps sub pointEq) (left maps first') nextFirst'
      (Motion.postcompose_value_natural sub maps first first' firstEq) nextFirstEq
  · exact Motion.constant_natural sub _ _ (Motion.thenDo_pull_base targetKan sub (targetBaseEq sub baseEq) _ _ _ _
      (Motion.postcompose_value_natural sub maps whole whole' wholeEq)
      (Motion.thenDo_pull_base targetKan sub (targetBaseEq sub baseEq) _ _ _ _
        (Motion.postcompose_value_natural sub maps last last' lastEq) nextLastEq))

end Substitution
end NatCubical.Glue.Sections.SignatureNativeTorusSuccessivePastingAlgebra
