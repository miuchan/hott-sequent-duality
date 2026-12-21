import CubicalSignatureBasedSourceReindex
import CubicalSignatureComputedBasedRows

namespace NatCubical.Glue.Sections.SignatureComputedSourceReindex

open BasedIdentity (PointedMap)
open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureBasedJReplay (KernelResult)
open SignatureBasedSourceReindex (values universeRead kernel_expression_along beta_value_along)
open SignatureComputedBasedRows (elimination computation)
open BoundSides (CubeSub)

universe m u

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Binder Γ} {second : Binder Δ}
  (base : PointedMap second.pointed first.pointed change)
  (old : MotiveJudgement first) (next : MotiveJudgement second)
  (codes : base.basedMap.thenMap old.code = next.code)
  (methods : next.method.thenMap (universeRead next.code) =
    (change.thenMap old.method).thenMap (universeRead old.code))
  {carrier : Presheaf.{m}} (prior : Map old.family.family.total carrier)

private theorem project_realized {A B : Context.{u}} (change : Map B A) (family : Fibrant.{u+1,u} A)
    {moved : Fibrant.{u+1,u} B} (same : family.reindex change = moved) (read : Map family.family.total carrier) :
    cast (congrArg (fun view : Fibrant.{u+1,u} B => Map view.family.total carrier) same)
        ((family.family.reindexFamilyMap change).value.thenMap read) =
      (family.family.realizedMap change (congrArg Fibrant.family same)).value.thenMap read := by
  cases same
  rfl

/-- The projection transported by the catalogue is the same decoded
projection used by the actual kernel motive map. -/
theorem interpretation_square :
    cast (congrArg (fun view : Fibrant.{u+1,u} second.scope => Map view.family.total carrier)
        ((Russell.decodeFibrant_reindex old.code base.basedMap).trans (congrArg Russell.decodeFibrant codes)))
      ((old.family.family.reindexFamilyMap base.basedMap).value.thenMap prior) =
      (values base old next codes).value.thenMap prior :=
  project_realized base.basedMap old.family
    ((Russell.decodeFibrant_reindex old.code base.basedMap).trans (congrArg Russell.decodeFibrant codes)) prior

variable (shifted : Map next.family.family.total carrier)
  (compares : shifted = (values base old next codes).value.thenMap prior)

include methods compares in
/-- The projected cube supplied to the generated row of a J computation
agrees with the old cube at the image of the new parameter. -/
theorem elimination_along (oldKernel : KernelResult old) (nextKernel : KernelResult next)
    (arguments : nextKernel.arguments.identity.thenMap base.basedMap =
      change.thenMap oldKernel.arguments.identity) {degree : Nat} (parameter : Δ.At degree) :
    elimination next shifted nextKernel.arguments nextKernel.expression parameter =
      elimination old prior oldKernel.arguments oldKernel.expression (change.apply parameter) := by
  subst shifted
  have moved := kernel_expression_along base old next codes methods oldKernel nextKernel arguments
  exact congrArg (fun read => prior.apply (read.apply parameter)) moved

include methods compares in
/-- The emitted beta value compares before free completion as a whole
cube in the named result sort. The same holds for every restriction. -/
theorem computation_along (oldBody : Expr old.code) (oldMethod : Expr old.method)
    (nextBody : Expr next.code) (nextMethod : Expr next.method)
    {degree : Nat} (parameter : Δ.At degree) :
    computation next shifted (.computation next nextBody nextMethod) parameter =
      computation old prior (.computation old oldBody oldMethod) (change.apply parameter) := by
  subst shifted
  exact congrArg prior.apply (beta_value_along base codes methods oldBody oldMethod nextBody nextMethod parameter)

include methods compares in
theorem computation_restrict_along (oldBody : Expr old.code) (oldMethod : Expr old.method)
    (nextBody : Expr next.code) (nextMethod : Expr next.method)
    {degree target : Nat} (parameter : Δ.At degree) (substitution : CubeSub (degree + 1) target) :
    carrier.restrict (computation next shifted (.computation next nextBody nextMethod) parameter) substitution =
      carrier.restrict (computation old prior (.computation old oldBody oldMethod) (change.apply parameter)) substitution :=
  congrArg (fun cube => carrier.restrict cube substitution)
    (computation_along base old next codes methods prior shifted compares oldBody oldMethod nextBody nextMethod parameter)

end NatCubical.Glue.Sections.SignatureComputedSourceReindex
