import CubicalGuardedReadback
import CubicalPresheafPiKan
import CubicalPresheafSigmaBaseChange
import CubicalDisplayedGlue
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.GuardedReadback

open BoundSides (CubeSub)
open DependentProduct (displayed evaluate evaluate_natural evaluate_eq)

universe u v w x y

section Products

variable {context : Presheaf.{w}} {domain : Presheaf.{u}} {codomain : Presheaf.{v}}
  {a : Map domain context} {b : Map codomain domain}
  {shell : Presheaf.{x}} {afterShell : Presheaf.{y}} {parameter : context.At d}

private theorem typedArgument (function : Neutral shell (displayed a b).projection parameter)
    (argument : domain.At d) (named : a.apply argument = parameter)
    (sub : CubeSub d e) (active : function.guard.extent.holds sub) :
    a.apply (domain.restrict argument sub) = (function.onGuard.value sub active).1 :=
  (a.natural argument sub).symm.trans
    ((congrArg (fun p => context.restrict p sub) named).trans (function.onGuard.atParameter sub active).symm)

/-- Appending a dependent application evaluates the actual restricted
argument wherever the function's computation has become available. -/
def applyFunction (function : Neutral shell (displayed a b).projection parameter)
    (argument : domain.At d) (named : a.apply argument = parameter) (spine : afterShell.At d) :
    Neutral afterShell b argument where
  spine := spine
  guard := function.guard
  onGuard :=
    { value := fun sub active => evaluate (function.onGuard.value sub active) (domain.restrict argument sub)
        (typedArgument function argument named sub active)
      atParameter := fun sub active => DependentProduct.evaluate_at (function.onGuard.value sub active) _
        (typedArgument function argument named sub active)
      natural := fun sub next active after => by
        let current := function.onGuard.value sub active
        let arg := domain.restrict argument sub
        have fit := typedArgument function argument named sub active
        have restrictedFit : a.apply (domain.restrict arg next) =
            ((displayed a b).total.restrict current next).1 :=
          (a.natural arg next).symm.trans (congrArg (fun parameter => context.restrict parameter next) fit)
        exact (evaluate_natural current arg fit next restrictedFit).trans
          (evaluate_eq (function.onGuard.natural sub next active after) (domain.compose argument sub next)
            restrictedFit (typedArgument function argument named (sub.thenDo next) after))
      congruent := fun {e} {sub next} same active after =>
        evaluate_eq (function.onGuard.congruent same active after) (domain.congruent argument same)
          (typedArgument function argument named sub active) (typedArgument function argument named next after) }

theorem applyFunction_read (function : Neutral shell (displayed a b).projection parameter)
    (argument : domain.At d) (named : a.apply argument = parameter) (spine : afterShell.At d)
    (sub : CubeSub d e) (active : function.guard.extent.holds sub) :
    (applyFunction function argument named spine).read sub =
      .inr (evaluate (function.onGuard.value sub active) (domain.restrict argument sub)
        (typedArgument function argument named sub active)) :=
  (applyFunction function argument named spine).read_active sub active

end Products

section SumsAndGlue

variable {shell : Presheaf.{x}} {afterShell : Presheaf.{y}} {context : Presheaf.{0}} {parameter : context.At d}

def sumFirst (first : Fibrant.{0,u} context) (second : Fibrant.{u,v} first.family.total)
    (pair : Neutral shell (first.sigma second).family.projection parameter) (frame : Map shell afterShell) :
    Neutral afterShell first.family.projection parameter :=
  pair.map frame ((first.family.sigmaNested second.family).thenFamily
    (DependentSum.projectsFirst first.family.projection second.family.projection))

/-- The second result retains its actual first index in the total
dependent family, at each newly active cube. -/
def sumSecond (first : Fibrant.{0,u} context) (second : Fibrant.{u,v} first.family.total)
    (pair : Neutral shell (first.sigma second).family.projection parameter) (frame : Map shell afterShell) :
    Neutral afterShell (second.family.projection.thenMap first.family.projection) parameter :=
  pair.map frame (first.family.sigmaNested second.family)

def unglue (input : DisplayedGlueInput.{u} context)
    (value : Neutral shell input.normalizedGlueFamily.projection parameter) (frame : Map shell afterShell) :
    Neutral afterShell input.base.family.projection parameter :=
  value.map (change := Map.identityMap context) frame ⟨input.normalizedGlueEncode.thenMap input.glueData.unglue, fun member =>
    (input.normalizedGlueEncode.apply member).2.base_at⟩

end SumsAndGlue

section Naturals

open PresheafNat

variable {motive : Fibrant.{0,u} naturals} {shell : Presheaf.{x}} {afterShell : Presheaf.{y}}
  {parameter : terminal.At d}

/-- Keep a dormant Nat elimination frame. Once the numeral is exposed,
evaluate in the dependent motive at precisely that numeral. -/
def eliminateNat (methods : Methods motive) (value : Neutral shell projection parameter) (frame : Map shell afterShell) :
    Neutral afterShell (motive.family.projection.thenMap projection) parameter :=
  value.map (change := Map.identityMap terminal) frame ⟨methods.section, fun _ => rfl⟩

theorem eliminateNat_active (methods : Methods motive) (value : Neutral shell projection parameter)
    (frame : Map shell afterShell) (sub : CubeSub d e) (active : value.guard.extent.holds sub) :
    (eliminateNat methods value frame).read sub =
      .inr ⟨value.onGuard.value sub active, methods.eliminate e (value.onGuard.value sub active)⟩ :=
  (eliminateNat methods value frame).read_active sub active

end Naturals
end NatCubical.Glue.Sections.GuardedReadback
