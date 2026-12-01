import CubicalPresheafPiKan
import CubicalPresheafLineContractionMap
import CubicalLiftedBoxes
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.DependentProduct

open BoundSides (CubeSub)

universe u v w x y z

variable {context : Presheaf.{u}} {domain : Presheaf.{v}} {codomain : Presheaf.{w}}
  {localContext : Presheaf.{x}} {localDomain : Presheaf.{y}} {localCodomain : Presheaf.{z}}
  {a : Map domain context} {b : Map codomain domain}
  {a' : Map localDomain localContext} {b' : Map localCodomain localDomain}
  {change : Map localContext context}

variable (domainMap : FamilyMap a' a change) (codomainMap : FamilyMap b' b domainMap.value)
  (domainLift : domainMap.Lift)

private def liftArgument (parameter : localContext.At d) (sub : CubeSub d e) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) sub) : localDomain.At e :=
  domainLift.lift (localContext.restrict parameter sub) arg (named.trans (change.natural parameter sub))

private theorem liftArgument_parameter (parameter : localContext.At d) (sub : CubeSub d e) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) sub) :
    a'.apply (liftArgument domainMap domainLift parameter sub arg named) = localContext.restrict parameter sub :=
  domainLift.lift_parameter _ arg _

private theorem liftArgument_value (parameter : localContext.At d) (sub : CubeSub d e) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) sub) :
    domainMap.value.apply (liftArgument domainMap domainLift parameter sub arg named) = arg :=
  domainLift.lift_value _ arg _

private theorem liftArgument_restrict (parameter : localContext.At d) (sub : CubeSub d e) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) sub) (next : CubeSub e f)
    (namedNext : a.apply (domain.restrict arg next) = context.restrict (change.apply parameter) (sub.thenDo next)) :
    localDomain.restrict (liftArgument domainMap domainLift parameter sub arg named) next =
      liftArgument domainMap domainLift parameter (sub.thenDo next) (domain.restrict arg next) namedNext := by
  apply domainLift.ext
  · exact (a'.natural _ next).symm.trans
      ((congrArg (fun x => localContext.restrict x next) (liftArgument_parameter domainMap domainLift parameter sub arg named)).trans
        ((localContext.compose parameter sub next).trans
          (liftArgument_parameter domainMap domainLift parameter (sub.thenDo next) _ namedNext).symm))
  · exact (domainMap.value.natural _ next).symm.trans
      ((congrArg (fun value => domain.restrict value next) (liftArgument_value domainMap domainLift parameter sub arg named)).trans
        (liftArgument_value domainMap domainLift parameter (sub.thenDo next) _ namedNext).symm)

private theorem liftArgument_congruent (parameter : localContext.At d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) (arg : domain.At e)
    (named : a.apply arg = context.restrict (change.apply parameter) first)
    (namedNext : a.apply arg = context.restrict (change.apply parameter) next) :
    liftArgument domainMap domainLift parameter first arg named =
      liftArgument domainMap domainLift parameter next arg namedNext := by
  apply domainLift.ext
  · exact (liftArgument_parameter domainMap domainLift parameter first arg named).trans
      ((localContext.congruent parameter same).trans (liftArgument_parameter domainMap domainLift parameter next arg namedNext).symm)
  · exact (liftArgument_value domainMap domainLift parameter first arg named).trans
      (liftArgument_value domainMap domainLift parameter next arg namedNext).symm

def mappedSection {parameter : localContext.At d} (function : Section a' b' parameter) :
    Section a b (change.apply parameter) where
  apply sub arg named :=
    codomainMap.value.apply (function.apply sub (liftArgument domainMap domainLift parameter sub arg named)
      (liftArgument_parameter domainMap domainLift parameter sub arg named))
  atArgument sub arg named := by
    let lifted := liftArgument domainMap domainLift parameter sub arg named
    let value := function.apply sub lifted (liftArgument_parameter domainMap domainLift parameter sub arg named)
    exact (codomainMap.over value).trans
      ((congrArg domainMap.value.apply (function.atArgument sub lifted _)).trans
        (liftArgument_value domainMap domainLift parameter sub arg named))
  natural sub arg named next namedNext := by
    let lifted := liftArgument domainMap domainLift parameter sub arg named
    let beginAt := liftArgument_parameter domainMap domainLift parameter sub arg named
    have afterAt : a'.apply (localDomain.restrict lifted next) = localContext.restrict parameter (sub.thenDo next) :=
      (a'.natural lifted next).symm.trans
        ((congrArg (fun value => localContext.restrict value next) beginAt).trans (localContext.compose parameter sub next))
    exact (codomainMap.value.natural (function.apply sub lifted beginAt) next).trans
      (congrArg codomainMap.value.apply ((function.natural sub lifted beginAt next afterAt).trans
        (function.apply_arg_eq (sub.thenDo next)
          (liftArgument_restrict domainMap domainLift parameter sub arg named next namedNext) afterAt _)))
  congruent {e} {sub next} same arg named namedNext := by
    let first := liftArgument domainMap domainLift parameter sub arg named
    have adapted : a'.apply first = localContext.restrict parameter next :=
      (liftArgument_parameter domainMap domainLift parameter sub arg named).trans (localContext.congruent parameter same)
    exact congrArg codomainMap.value.apply
      ((function.congruent same first _ adapted).trans
        (function.apply_arg_eq next (liftArgument_congruent domainMap domainLift parameter same arg named namedNext)
          adapted _))

theorem mappedSection_apply {parameter : localContext.At d} (function : Section a' b' parameter)
    (sub : CubeSub d e) (arg : localDomain.At e)
    (named : a'.apply arg = localContext.restrict parameter sub)
    (oldNamed : a.apply (domainMap.value.apply arg) = context.restrict (change.apply parameter) sub) :
    (mappedSection domainMap codomainMap domainLift function).apply sub (domainMap.value.apply arg) oldNamed =
      codomainMap.value.apply (function.apply sub arg named) := by
  apply congrArg codomainMap.value.apply
  apply function.apply_arg_eq sub
  apply domainLift.ext
  · exact (liftArgument_parameter domainMap domainLift parameter sub _ oldNamed).trans named.symm
  · exact liftArgument_value domainMap domainLift parameter sub _ oldNamed

private theorem mappedSection_restrict {parameter : localContext.At d} (function : Section a' b' parameter)
    (sub : CubeSub d e) :
    HEq ((mappedSection domainMap codomainMap domainLift function).restrict sub)
      (mappedSection domainMap codomainMap domainLift (function.restrict sub)) := by
  apply Section.dependent_ext (change.natural parameter sub)
  intro f next arg before after
  have valueEq : liftArgument domainMap domainLift parameter (sub.thenDo next) arg
      (before.trans (context.compose (change.apply parameter) sub next)) =
      liftArgument domainMap domainLift (localContext.restrict parameter sub) next arg after := by
    apply domainLift.ext
    · exact (liftArgument_parameter domainMap domainLift parameter (sub.thenDo next) _ _).trans
        ((localContext.compose parameter sub next).symm.trans
          (liftArgument_parameter domainMap domainLift (localContext.restrict parameter sub) next _ after).symm)
    · exact (liftArgument_value domainMap domainLift parameter (sub.thenDo next) _ _).trans
        (liftArgument_value domainMap domainLift (localContext.restrict parameter sub) next _ after).symm
  apply congrArg codomainMap.value.apply
  exact function.apply_arg_eq (sub.thenDo next) valueEq _ _

def productMap :
    FamilyMap (displayed a' b').projection (displayed a b).projection change where
  value :=
    { apply := fun value => ⟨change.apply value.1, mappedSection domainMap codomainMap domainLift value.2⟩
      natural value sub := Sigma.ext (change.natural value.1 sub)
        (mappedSection_restrict domainMap codomainMap domainLift value.2 sub) }
  over _ := rfl

theorem productMap_evaluate (function : (displayed a' b').total.At d) (arg : localDomain.At d)
    (named : a'.apply arg = function.1)
    (oldNamed : a.apply (domainMap.value.apply arg) = ((productMap domainMap codomainMap domainLift).value.apply function).1) :
    codomainMap.value.apply (evaluate function arg named) =
      evaluate ((productMap domainMap codomainMap domainLift).value.apply function) (domainMap.value.apply arg) oldNamed :=
  (mappedSection_apply domainMap codomainMap domainLift function.2 CubeSub.identity arg
    (named.trans (localContext.identity function.1).symm)
    (oldNamed.trans (context.identity (change.apply function.1)).symm)).symm

variable (codomainLift : codomainMap.Lift)

private theorem oldArgumentAt {parameter : localContext.At d} (sub : CubeSub d e) (arg : localDomain.At e)
    (named : a'.apply arg = localContext.restrict parameter sub) :
    a.apply (domainMap.value.apply arg) = context.restrict (change.apply parameter) sub :=
  (domainMap.over arg).trans ((congrArg change.apply named).trans (change.natural parameter sub).symm)

private def liftedValue {parameter : localContext.At d} (function : Section a b (change.apply parameter))
    (sub : CubeSub d e) (arg : localDomain.At e) (named : a'.apply arg = localContext.restrict parameter sub) :
    localCodomain.At e :=
  codomainLift.lift arg (function.apply sub (domainMap.value.apply arg) (oldArgumentAt domainMap sub arg named))
    (function.atArgument sub (domainMap.value.apply arg) (oldArgumentAt domainMap sub arg named))

private theorem liftedValue_parameter {parameter : localContext.At d} (function : Section a b (change.apply parameter))
    (sub : CubeSub d e) (arg : localDomain.At e) (named : a'.apply arg = localContext.restrict parameter sub) :
    b'.apply (liftedValue domainMap codomainMap codomainLift function sub arg named) = arg :=
  codomainLift.lift_parameter _ _ _

private theorem liftedValue_value {parameter : localContext.At d} (function : Section a b (change.apply parameter))
    (sub : CubeSub d e) (arg : localDomain.At e) (named : a'.apply arg = localContext.restrict parameter sub) :
    codomainMap.value.apply (liftedValue domainMap codomainMap codomainLift function sub arg named) =
      function.apply sub (domainMap.value.apply arg) (oldArgumentAt domainMap sub arg named) :=
  codomainLift.lift_value _ _ _

def liftedSection {parameter : localContext.At d} (function : Section a b (change.apply parameter)) :
    Section a' b' parameter where
  apply sub arg named := liftedValue domainMap codomainMap codomainLift function sub arg named
  atArgument sub arg named := liftedValue_parameter domainMap codomainMap codomainLift function sub arg named
  natural sub arg named next after := by
    let value := liftedValue domainMap codomainMap codomainLift function sub arg named
    let nextArg := localDomain.restrict arg next
    let targetArg := domainMap.value.apply arg
    have argsAgree := (domainMap.value.natural arg next)
    have liftedAt : a.apply (domain.restrict targetArg next) = context.restrict (change.apply parameter) (sub.thenDo next) :=
      (congrArg a.apply argsAgree).trans (oldArgumentAt domainMap (sub.thenDo next) nextArg after)
    apply codomainLift.ext
    · exact (b'.natural value next).symm.trans
        ((congrArg (fun x => localDomain.restrict x next)
          (liftedValue_parameter domainMap codomainMap codomainLift function sub arg named)).trans
          (liftedValue_parameter domainMap codomainMap codomainLift function (sub.thenDo next) nextArg after).symm)
    · exact (codomainMap.value.natural value next).symm.trans
        ((congrArg (fun x => codomain.restrict x next)
          (liftedValue_value domainMap codomainMap codomainLift function sub arg named)).trans
          ((function.natural sub targetArg (oldArgumentAt domainMap sub arg named) next liftedAt).trans
            ((function.apply_arg_eq (sub.thenDo next) argsAgree liftedAt _).trans
              (liftedValue_value domainMap codomainMap codomainLift function (sub.thenDo next) nextArg after).symm)))
  congruent {e} {sub next} same arg named after := by
    apply codomainLift.ext
    · exact (liftedValue_parameter domainMap codomainMap codomainLift function sub arg named).trans
        (liftedValue_parameter domainMap codomainMap codomainLift function next arg after).symm
    · exact (liftedValue_value domainMap codomainMap codomainLift function sub arg named).trans
        ((function.congruent same (domainMap.value.apply arg) _ _).trans
          (liftedValue_value domainMap codomainMap codomainLift function next arg after).symm)

theorem mapped_lifted {parameter : localContext.At d} (function : Section a b (change.apply parameter)) :
    mappedSection domainMap codomainMap domainLift (liftedSection domainMap codomainMap codomainLift function) = function := by
  apply Section.ext
  intro e sub arg named
  let lifted := liftArgument domainMap domainLift parameter sub arg named
  let atLifted := liftArgument_parameter domainMap domainLift parameter sub arg named
  exact (liftedValue_value domainMap codomainMap codomainLift function sub lifted atLifted).trans
    (function.apply_arg_eq sub (liftArgument_value domainMap domainLift parameter sub arg named) _ named)

/-- The dependent product comparison is itself an actual Cartesian family map. -/
def productLift : (productMap domainMap codomainMap domainLift).Lift where
  lift parameter value named := ⟨parameter, liftedSection domainMap codomainMap codomainLift (named ▸ value.2)⟩
  lift_parameter _ _ _ := rfl
  lift_value parameter value named := by
    rcases value with ⟨point, function⟩
    change point = change.apply parameter at named
    subst point
    exact Sigma.ext rfl (heq_of_eq (mapped_lifted domainMap codomainMap domainLift codomainLift function))
  ext := by
    intro d first next base values
    obtain ⟨parameter, left⟩ := first
    obtain ⟨other, right⟩ := next
    change parameter = other at base
    subst other
    change Section a' b' parameter at left right
    have sameFunction : mappedSection domainMap codomainMap domainLift left =
        mappedSection domainMap codomainMap domainLift right := by
      change (⟨change.apply parameter, mappedSection domainMap codomainMap domainLift left⟩ :
        Sigma (fun q : context.At d => Section a b q)) =
          ⟨change.apply parameter, mappedSection domainMap codomainMap domainLift right⟩ at values
      rw [Sigma.mk.injEq] at values
      exact eq_of_heq values.2
    have equal : left = right := by
      apply Section.ext
      intro e sub arg named
      apply codomainLift.ext
      · exact (left.atArgument sub arg named).trans (right.atArgument sub arg named).symm
      · let oldAt := oldArgumentAt domainMap sub arg named
        have observed := congrArg (fun f : Section a b (change.apply parameter) =>
          f.apply sub (domainMap.value.apply arg) oldAt) sameFunction
        exact (mappedSection_apply domainMap codomainMap domainLift left sub arg named oldAt).symm.trans
          (observed.trans (mappedSection_apply domainMap codomainMap domainLift right sub arg named oldAt))
    exact congrArg (fun f : Section a' b' parameter => (⟨parameter, f⟩ : (displayed a' b').total.At d)) equal

section KanOperations

private theorem evaluated_line_name (box : ProductBox a' b' d) (line : localDomain.At (d+1))
    (named : a'.apply line = box.parameter) :
    a.apply (domainMap.value.apply line) = ((productMap domainMap codomainMap domainLift).mapBox box).parameter :=
  (domainMap.over line).trans (congrArg change.apply named)

theorem evaluateBox_map (box : ProductBox a' b' d) (line : localDomain.At (d+1))
    (named : a'.apply line = box.parameter) :
    codomainMap.mapBox (evaluateBox box line named) =
      evaluateBox ((productMap domainMap codomainMap domainLift).mapBox box) (domainMap.value.apply line)
        (evaluated_line_name domainMap codomainMap domainLift box line named) := by
  apply Box.ext_components
    (left := codomainMap.mapBox (evaluateBox box line named))
    (right := evaluateBox ((productMap domainMap codomainMap domainLift).mapBox box) (domainMap.value.apply line)
      (evaluated_line_name domainMap codomainMap domainLift box line named))
  · exact rfl
  · exact rfl
  · have start : a'.apply (localDomain.restrict line (CubeSub.close false)) = box.cap.1 :=
      (a'.natural line (CubeSub.close false)).symm.trans
        ((congrArg (fun p => localContext.restrict p (CubeSub.close false)) named).trans box.capAt.symm)
    have mappedStart : a.apply (domainMap.value.apply (localDomain.restrict line (CubeSub.close false))) =
        ((productMap domainMap codomainMap domainLift).value.apply box.cap).1 :=
      (domainMap.over _).trans (congrArg change.apply start)
    have argsAgree := (domainMap.value.natural line (CubeSub.close false)).symm
    exact (productMap_evaluate domainMap codomainMap domainLift box.cap _ start mappedStart).trans
      (evaluate_eq rfl argsAgree mappedStart ((congrArg a.apply argsAgree).symm.trans mappedStart))
  · intro e sub active after
    have onSide : a'.apply (localDomain.restrict line sub.lift) = (box.side.value sub active).1 :=
      (a'.natural line sub.lift).symm.trans
        ((congrArg (fun p => localContext.restrict p sub.lift) named).trans (box.sideAt sub active).symm)
    have mappedSide : a.apply (domainMap.value.apply (localDomain.restrict line sub.lift)) =
        ((productMap domainMap codomainMap domainLift).value.apply (box.side.value sub active)).1 :=
      (domainMap.over _).trans (congrArg change.apply onSide)
    have argsAgree := (domainMap.value.natural line sub.lift).symm
    exact (productMap_evaluate domainMap codomainMap domainLift (box.side.value sub active) _ onSide mappedSide).trans
      (evaluate_eq rfl argsAgree mappedSide ((congrArg a.apply argsAgree).symm.trans mappedSide))

variable {domainKan : Kan Cofibrations.original a} {domainKan' : Kan Cofibrations.original a'}
  {codomainKan : Kan Cofibrations.original b} {codomainKan' : Kan Cofibrations.original b'}

theorem codomainBox_map (domainPreserves : domainMap.Preserves domainKan' domainKan)
    (box : ProductBox a' b' d) (arg : localDomain.At d) (named : a'.apply arg = box.upper) :
    codomainMap.mapBox (codomainBox domainKan' box arg named) =
      codomainBox domainKan ((productMap domainMap codomainMap domainLift).mapBox box) (domainMap.value.apply arg)
        (domainMap.endpointAt named) := by
  let lifted := argumentLine domainKan' box arg named
  have atLine := domainKan'.lineBackwardFill_at box.parameter arg named
  have moves := FamilyMap.Preserves.lineBackwardFill domainMap domainPreserves box.parameter arg named
  apply (evaluateBox_map domainMap codomainMap domainLift box lifted atLine).trans
  unfold codomainBox
  have exactLine : domainMap.value.apply lifted =
      argumentLine domainKan ((productMap domainMap codomainMap domainLift).mapBox box)
        (domainMap.value.apply arg) (domainMap.endpointAt named) := moves
  exact evaluateBox_eq _ exactLine _ _

private theorem pointwise_congr {box next : ProductBox a b d} (same : box = next)
    (allowed : Cofibrations.original.allows box.extent) (after : Cofibrations.original.allows next.extent)
    {first last : domain.At d} (args : first = last)
    (atFirst : a.apply first = box.upper) (atLast : a.apply last = next.upper) :
    pointwise domainKan codomainKan box allowed first atFirst =
      pointwise domainKan codomainKan next after last atLast := by
  subst next
  subst last
  rfl

theorem pointwise_map (domainPreserves : domainMap.Preserves domainKan' domainKan)
    (codomainPreserves : codomainMap.Preserves codomainKan' codomainKan) (box : ProductBox a' b' d)
    (allowed : Cofibrations.original.allows box.extent) (argument : localDomain.At d) (named : a'.apply argument = box.upper) :
    codomainMap.value.apply (pointwise domainKan' codomainKan' box allowed argument named) =
      pointwise domainKan codomainKan ((productMap domainMap codomainMap domainLift).mapBox box) allowed
        (domainMap.value.apply argument) (domainMap.endpointAt named) :=
  (codomainPreserves (codomainBox domainKan' box argument named) allowed).trans
    (codomainKan.compose_equal (codomainBox_map domainMap codomainMap domainLift domainPreserves box argument named)
      allowed allowed)

theorem productMap_preserves (domainPreserves : domainMap.Preserves domainKan' domainKan)
    (codomainPreserves : codomainMap.Preserves codomainKan' codomainKan) :
    (productMap domainMap codomainMap domainLift).Preserves (kan domainKan' codomainKan') (kan domainKan codomainKan) := by
  intro d box allowed
  let map := productMap domainMap codomainMap domainLift
  have base := map.mapBox_upper box
  apply Sigma.ext base
  apply Section.dependent_ext base
  intro e sub arg fromOld atMapped
  let actual := liftArgument domainMap domainLift box.upper sub arg fromOld
  have atActual : a'.apply actual = (box.pull sub).upper :=
    (liftArgument_parameter domainMap domainLift box.upper sub arg fromOld).trans (Box.end_restrict box.parameter sub true)
  have actualsMap := liftArgument_value domainMap domainLift box.upper sub arg fromOld
  have observed := pointwise_map domainMap codomainMap domainLift domainPreserves codomainPreserves
    (box.pull sub) (Cofibrations.original.pull allowed sub) actual atActual
  apply observed.trans
  exact pointwise_congr (map.mapBox_pull box sub).symm
    (Cofibrations.original.pull allowed sub) (Cofibrations.original.pull allowed sub)
    actualsMap (domainMap.endpointAt atActual) _

theorem product_liftKan (domainPreserves : domainMap.Preserves domainKan' domainKan)
    (codomainPreserves : codomainMap.Preserves codomainKan' codomainKan) :
    kan domainKan' codomainKan' =
      (productLift domainMap codomainMap domainLift codomainLift).liftKan (kan domainKan codomainKan) :=
  (productLift domainMap codomainMap domainLift codomainLift).liftKan_unique _ _
    (productMap_preserves domainMap codomainMap domainLift domainPreserves codomainPreserves)

end KanOperations

end NatCubical.Glue.Sections.DependentProduct

namespace NatCubical.Glue.Sections.Fibrant

universe u v w z

variable {context : Presheaf.{w}} (domain : Fibrant.{w,u} context)
  (codomain : Fibrant.{max w u,v} domain.family.total)

def pi : Fibrant.{w,max w u v} context where
  family := DependentProduct.displayed domain.family.projection codomain.family.projection
  kan := DependentProduct.kan domain.kan codomain.kan

variable {new : Presheaf.{z}} (change : Map new context)

def reindexedPiMap :
    FamilyMap ((domain.reindex change).pi
      (codomain.reindex (domain.family.reindexFamilyMap change).value)).family.projection
      (domain.pi codomain).family.projection change :=
  DependentProduct.productMap (domain.family.reindexFamilyMap change)
    (codomain.family.reindexFamilyMap (domain.family.reindexFamilyMap change).value)
    (domain.family.reindexLift change)

def reindexedPiLift : (domain.reindexedPiMap codomain change).Lift :=
  DependentProduct.productLift (domain.family.reindexFamilyMap change)
    (codomain.family.reindexFamilyMap (domain.family.reindexFamilyMap change).value)
    (domain.family.reindexLift change) (codomain.family.reindexLift (domain.family.reindexFamilyMap change).value)

theorem reindexedPi_preserves :
    (domain.reindexedPiMap codomain change).Preserves ((domain.reindex change).pi
      (codomain.reindex (domain.family.reindexFamilyMap change).value)).kan (domain.pi codomain).kan :=
  DependentProduct.productMap_preserves (domain.family.reindexFamilyMap change)
    (codomain.family.reindexFamilyMap (domain.family.reindexFamilyMap change).value)
    (domain.family.reindexLift change) (domain.reindex_preserves change)
    (codomain.reindex_preserves (domain.family.reindexFamilyMap change).value)

/-- Forming the dependent product after both pullbacks gives a canonical
isomorphism to the pulled-back product, preserving the chosen Kan operations. -/
def pi_reindexIso :
    FibrantIso ((domain.reindex change).pi (codomain.reindex (domain.family.reindexFamilyMap change).value))
      ((domain.pi codomain).reindex change) :=
  reindexIso (domain.reindexedPiMap codomain change) (domain.reindexedPiLift codomain change)
    (domain.reindexedPi_preserves codomain change)

end NatCubical.Glue.Sections.Fibrant
