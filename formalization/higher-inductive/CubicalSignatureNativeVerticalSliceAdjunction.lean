import CubicalSignatureNativeVerticalAttachmentBaseChange
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativeVerticalSliceAdjunction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativePrefixProductBinderSections (curryMap curry_beta)
open DependentProduct (displayed evaluate evaluate_at evaluate_natural evaluate_eq Section)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A)

abbrev push (Y : Object N) : Object A :=
  ⟨(displayed base Y.project).total, (displayed base Y.project).projection⟩

private def swap (X : Object A) : Map (base.pullback X.project) (pull base X).total where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

/-- The dependent product evaluates at the actual new-base parameter. -/
def counit (Y : Object N) : Move (pull base (push base Y)) Y where
  val := ⟨fun point => evaluate point.val.2 point.val.1 point.property.symm,
    fun point sub => evaluate_natural point.val.2 point.val.1 point.property.symm sub _⟩
  property := Map.equal_of_apply_eq fun point => evaluate_at point.val.2 point.val.1 point.property.symm

def uncurry {X : Object A} {Y : Object N} (f : Move X (push base Y)) : Move (pull base X) Y :=
  (pullMove base f).thenDo (counit base Y)

def curry {X : Object A} {Y : Object N} (f : Move (pull base X) Y) : Move X (push base Y) :=
  ⟨curryMap base Y.project X.project ((swap base X).thenMap f.val)
    (congrArg (swap base X).thenMap f.property), rfl⟩

theorem uncurry_pre {X Z : Object A} {Y : Object N} (g : Move X Z) (f : Move Z (push base Y)) :
    uncurry base (g.thenDo f) = (pullMove base g).thenDo (uncurry base f) := rfl

@[simp] theorem uncurry_curry {X : Object A} {Y : Object N} (f : Move (pull base X) Y) :
    uncurry base (curry base f) = f := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have fits : (pull base X).project.thenMap base = (X.project.pullbackForget base).thenMap X.project :=
    Map.equal_of_apply_eq fun probe => probe.property.symm
  exact curry_beta base Y.project X.project ((swap base X).thenMap f.val)
    (congrArg (swap base X).thenMap f.property) (X.project.pullbackForget base) (pull base X).project fits point

@[simp] theorem curry_uncurry {X : Object A} {Y : Object N} (f : Move X (push base Y)) :
    curry base (uncurry base f) = f := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  have over : X.project.apply point = (f.val.apply point).1 :=
    (congrArg (fun map => map.apply point) f.property).symm
  apply Sigma.ext over
  apply Section.dependent_ext over
  intro e sub argument atFirst atNext
  have paired : base.apply argument = (f.val.apply (X.total.restrict point sub)).1 :=
    (atFirst.trans (X.project.natural point sub)).trans
      (congrArg (fun map => map.apply (X.total.restrict point sub)) f.property).symm
  change evaluate (f.val.apply (X.total.restrict point sub)) argument paired = (f.val.apply point).2.apply sub argument atNext
  have restricted :=
    evaluate_eq (f.val.natural point sub).symm rfl paired
      (atNext : base.apply argument = ((push base Y).total.restrict (f.val.apply point) sub).1)
  refine restricted.trans ?_
  have identity : CubeEquivalent (sub.thenDo CubeSub.identity) sub := by
    rw [cube_right_identity]
    exact fun _ _ => rfl
  exact (f.val.apply point).2.congruent identity argument _ atNext

theorem uncurry_injective {X : Object A} {Y : Object N} : Function.Injective (@uncurry A N base X Y) := by
  intro f g same
  exact (curry_uncurry base f).symm.trans ((congrArg (curry base) same).trans (curry_uncurry base g))

end
end NatCubical.Glue.Sections.SignatureNativeVerticalSliceAdjunction
