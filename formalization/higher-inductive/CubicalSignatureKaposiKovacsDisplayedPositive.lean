import CubicalSignatureKaposiKovacsDisplayedTelescope
import CubicalSignatureLargeApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over weakenTerm)
open BoundSides (CubeSub)

universe u

variable {Γ Δ : Context.{u}}

private def pull {old next : Context.{u}} (change : Map next old) : Formed old → Formed next
  | .small family => .small (family.reindex change)
  | .large family => .large (family.reindex change)

private def carried {old next : Context.{u}} (change : Map next old) : (family : Formed old) →
    Map (pull change family).total family.total
  | .small family => (family.family.reindexFamilyMap change).value
  | .large family => (family.family.reindexFamilyMap change).value

private theorem carried_over {old next : Context.{u}} (change : Map next old) (family : Formed old) :
    (carried change family).thenMap family.projection = (pull change family).projection.thenMap change := by
  cases family <;> rfl

/-- The display of a result can depend on the original argument, its
    witness, and the actual underlying function value at that argument. -/
structure PositiveData {Γ : Context.{u}} (domain : Fibrant.{u+1,u} Γ) (codomain : Formed domain.family.total) where
  argument : Formed domain.family.total
  result : Formed (codomain.projection.pullback argument.projection)

namespace PositiveData

variable {domain : Fibrant.{u+1,u} Γ} {codomain : Formed domain.family.total}
  (data : PositiveData domain codomain) (function : Term Δ (Formed.product domain codomain).total)

/-- The argument of the underlying function is formed first. Its
    witness is a separate displayed coordinate over that argument. -/
noncomputable abbrev parameter := function.name.thenMap (Formed.product domain codomain).projection
noncomputable abbrev ordinary := domain.reindex (parameter function)
noncomputable abbrev ordinaryValue := (domain.family.reindexFamilyMap (parameter function)).value

noncomputable def shownArgument : Formed (ordinary function).family.total :=
  pull (ordinaryValue function) data.argument

noncomputable def shownValue : Map (data.shownArgument function).total data.argument.total :=
  carried (ordinaryValue function) data.argument

noncomputable def underlyingApplication : Term (ordinary function).family.total codomain.total :=
  SignatureLargeApplication.apply ((ordinary function).family.projection.thenMap (parameter function)) codomain
    (weakenTerm (ordinary function).family.projection function) (fun _ => rfl)
    (Term.named (ordinaryValue function)) (fun _ => rfl)

theorem underlyingApplication_at : (underlyingApplication function).name.thenMap codomain.projection = ordinaryValue function :=
  Map.equal_of_apply_eq (SignatureLargeApplication.apply_at _ codomain _ (fun _ => rfl) _ (fun _ => rfl))

/-- Pair the given witness of the argument with the computed *ordinary*
    result. The dependency follows from the actual application. -/
noncomputable def pairedResult :
    Map (data.shownArgument function).total (codomain.projection.pullback data.argument.projection) := by
  let left := data.shownValue function
  let right := (data.shownArgument function).projection.thenMap (underlyingApplication function).name
  have aligned : right.thenMap codomain.projection = left.thenMap data.argument.projection :=
    (congrArg ((data.shownArgument function).projection.thenMap) (underlyingApplication_at function)).trans
      (carried_over (ordinaryValue function) data.argument).symm
  exact ⟨fun point => ⟨(left.apply point, right.apply point), congrArg (fun name => name.apply point) aligned⟩,
    fun point sub => Subtype.ext (Prod.ext (left.natural point sub) (right.natural point sub))⟩

noncomputable def shownResult : Formed (data.shownArgument function).total :=
  pull (data.pairedResult function) data.result

/-- The chosen Kan rule for a dependent product applies to all four
    choices of small and large displayed domain and codomain. -/
private def pi {base : Context.{u}} (argument : Formed base) (result : Formed argument.total) : Fibrant.{u+1,u+1} base := by
  cases argument with
  | small A => cases result with
    | small B => exact A.pi B
    | large B => exact A.pi B
  | large A => cases result with
    | small B => exact A.pi B
    | large B => exact A.pi B

noncomputable def inner : Fibrant.{u+1,u+1} (ordinary function).family.total :=
  pi (data.shownArgument function) (data.shownResult function)

/-- Displayed rule (3). For each ordinary argument, the inner dependent
    product takes a witness of that particular argument. -/
noncomputable def displayed : Fibrant.{u+1,u+1} Δ := (ordinary function).pi (data.inner function)

end PositiveData

section Evaluation

variable {X A B E : Context.{u}} {input : Map A X} {output : Map B A}

private def evaluate (function : Map E (DependentProduct.displayed input output).total) (argument : Map E A)
    (agrees : argument.thenMap input = function.thenMap (DependentProduct.displayed input output).projection) : Map E B where
  apply point := DependentProduct.evaluate (function.apply point) (argument.apply point)
    (congrArg (fun name => name.apply point) agrees)
  natural point sub := by
    have current := congrArg (fun name => name.apply point) agrees
    have earlier := (input.natural (argument.apply point) sub).symm.trans
      (congrArg (fun value => X.restrict value sub) current)
    exact (DependentProduct.evaluate_natural (function.apply point) (argument.apply point) current sub earlier).trans
      (DependentProduct.evaluate_eq (function.natural point sub) (argument.natural point sub) earlier _)

private theorem evaluate_at (function : Map E (DependentProduct.displayed input output).total) (argument : Map E A)
    (agrees : argument.thenMap input = function.thenMap (DependentProduct.displayed input output).projection) :
    (evaluate function argument agrees).thenMap output = argument :=
  Map.equal_of_apply_eq (fun point => DependentProduct.evaluate_at (function.apply point) (argument.apply point)
    (congrArg (fun name => name.apply point) agrees))

end Evaluation

namespace PositiveData

variable {domain : Fibrant.{u+1,u} Γ} {codomain : Formed domain.family.total}
  (data : PositiveData domain codomain) (function : Term Δ (Formed.product domain codomain).total)

private def applyPi {X E : Context.{u}} {input : Formed X} {output : Formed input.total}
    (function : Map E (pi input output).family.total) (argument : Map E input.total)
    (agrees : argument.thenMap input.projection = function.thenMap (pi input output).family.projection) : Map E output.total := by
  cases input <;> cases output <;> exact evaluate function argument agrees

private theorem applyPi_at {X E : Context.{u}} {input : Formed X} {output : Formed input.total}
    (function : Map E (pi input output).family.total) (argument : Map E input.total)
    (agrees : argument.thenMap input.projection = function.thenMap (pi input output).family.projection) :
    (applyPi function argument agrees).thenMap output.projection = argument := by
  cases input <;> cases output <;> exact evaluate_at function argument agrees

private theorem applyPi_substitute {X E E' : Context.{u}} {input : Formed X} {output : Formed input.total}
    (function : Map E (pi input output).family.total) (argument : Map E input.total)
    (agrees : argument.thenMap input.projection = function.thenMap (pi input output).family.projection) (change : Map E' E)
    (current : (change.thenMap argument).thenMap input.projection =
      (change.thenMap function).thenMap (pi input output).family.projection) :
    applyPi (change.thenMap function) (change.thenMap argument) current = change.thenMap (applyPi function argument agrees) := by
  cases input <;> cases output <;> rfl

/-- The two supplied sections occur at distinct types. The second
    section must lie over the first one before dependent application. -/
structure Arguments {E : Context.{u}} (base : Map E Δ) where
  ordinary : Map E (ordinary function).family.total
  parameter : ordinary.thenMap (PositiveData.ordinary function).family.projection = base
  witness : Map E (data.shownArgument function).total
  witnessOf : witness.thenMap (data.shownArgument function).projection = ordinary

structure FunctionWitness {E : Context.{u}} (base : Map E Δ) where
  name : Map E (data.displayed function).family.total
  parameter : name.thenMap (data.displayed function).family.projection = base

variable {E : Context.{u}} {base : Map E Δ}
  (fn : data.FunctionWitness function base) (args : data.Arguments function base)

private noncomputable def outerApplication : Map E (data.inner function).family.total :=
  evaluate fn.name args.ordinary (args.parameter.trans fn.parameter.symm)

private theorem outerApplication_at :
    (outerApplication data function fn args).thenMap (data.inner function).family.projection = args.ordinary :=
  evaluate_at _ _ _

/-- The section rule applies the displayed function first to the actual
    underlying argument and then to that argument's supplied section. -/
noncomputable def apply : Map E (data.shownResult function).total :=
  applyPi (outerApplication data function fn args) args.witness
    (args.witnessOf.trans (outerApplication_at data function fn args).symm)

theorem apply_at : (data.apply function fn args).thenMap (data.shownResult function).projection = args.witness :=
  applyPi_at _ _ _

noncomputable def originalResult : Map (data.shownResult function).total codomain.total :=
  (carried (data.pairedResult function) data.result).thenMap
    (data.result.projection.thenMap (codomain.projection.pullbackForget data.argument.projection))

/-- The output witness lies over the ordinary function applied to the
    ordinary argument. The witness cannot change the underlying result. -/
theorem apply_original : (data.apply function fn args).thenMap (data.originalResult function) =
    args.ordinary.thenMap (underlyingApplication function).name := by
  have reads : data.originalResult function =
      (data.shownResult function).projection.thenMap
        ((data.shownArgument function).projection.thenMap (underlyingApplication function).name) :=
    congrArg (fun value => value.thenMap (codomain.projection.pullbackForget data.argument.projection))
      (carried_over (data.pairedResult function) data.result)
  rw [reads]
  exact (congrArg (fun name => name.thenMap ((data.shownArgument function).projection.thenMap
      (underlyingApplication function).name)) (data.apply_at function fn args)).trans
    (congrArg (fun name => name.thenMap (underlyingApplication function).name) args.witnessOf)

namespace Arguments

noncomputable def substitute {E' : Context.{u}} (change : Map E' E) : data.Arguments function (change.thenMap base) :=
  ⟨change.thenMap args.ordinary, congrArg change.thenMap args.parameter,
    change.thenMap args.witness, congrArg change.thenMap args.witnessOf⟩

/-- Restrict the supplied domain section along the chosen ordinary
    argument. The lifted argument is its value, not another choice. -/
noncomputable def fromSection (named : Map E (PositiveData.ordinary function).family.total)
    (atBase : named.thenMap (PositiveData.ordinary function).family.projection = base)
    (sectionMap : Map (PositiveData.ordinary function).family.total (data.shownArgument function).total)
    (atOrdinary : sectionMap.thenMap (data.shownArgument function).projection = Map.identityMap _) :
    data.Arguments function base :=
  ⟨named, atBase, named.thenMap sectionMap, congrArg named.thenMap atOrdinary⟩

end Arguments

namespace FunctionWitness

noncomputable def substitute {E' : Context.{u}} (change : Map E' E) : data.FunctionWitness function (change.thenMap base) :=
  ⟨change.thenMap fn.name, congrArg change.thenMap fn.parameter⟩

end FunctionWitness

theorem apply_substitute {E' : Context.{u}} (change : Map E' E) :
    data.apply function (fn.substitute data function change) (args.substitute data function change) =
      change.thenMap (data.apply function fn args) := by
  let first := outerApplication data function fn args
  let aligned := args.witnessOf.trans (outerApplication_at data function fn args).symm
  exact applyPi_substitute first args.witness aligned change (congrArg change.thenMap aligned)

private def abstractPi {X : Context.{u}} {input : Formed X} {output : Formed input.total}
    (body : Map input.total output.total) (over : body.thenMap output.projection = Map.identityMap _) :
    Map X (pi input output).family.total := by
  cases input <;> cases output <;> exact DependentProduct.abstract body (fun point => congrArg (fun name => name.apply point) over)

private theorem abstractPi_at {X : Context.{u}} {input : Formed X} {output : Formed input.total}
    (body : Map input.total output.total) (over : body.thenMap output.projection = Map.identityMap _) :
    (abstractPi body over).thenMap (pi input output).family.projection = Map.identityMap X := by
  cases input <;> cases output <;> rfl

private theorem applyPi_abstract {X E : Context.{u}} {input : Formed X} {output : Formed input.total}
    (body : Map input.total output.total) (over : body.thenMap output.projection = Map.identityMap _)
    (base : Map E X) (argument : Map E input.total)
    (agree : argument.thenMap input.projection = (base.thenMap (abstractPi body over)).thenMap (pi input output).family.projection) :
    applyPi (base.thenMap (abstractPi body over)) argument agree = argument.thenMap body := by
  cases input <;> cases output <;> rfl

/-- A section of the displayed codomain over every displayed argument
    abstracts into a section of the displayed positive product. -/
noncomputable def abstract (body : Map (data.shownArgument function).total (data.shownResult function).total)
    (over : body.thenMap (data.shownResult function).projection = Map.identityMap _) :
    data.FunctionWitness function base := by
  let inner := abstractPi body over
  let outer := DependentProduct.abstract (a := (ordinary function).family.projection)
    (b := (data.inner function).family.projection) inner
    (fun point => congrArg (fun name => name.apply point) (abstractPi_at body over))
  exact ⟨base.thenMap outer, rfl⟩

theorem abstract_beta (body : Map (data.shownArgument function).total (data.shownResult function).total)
    (over : body.thenMap (data.shownResult function).projection = Map.identityMap _) :
    data.apply function (data.abstract function (base := base) body over) args = args.witness.thenMap body := by
  let first := outerApplication data function (data.abstract function (base := base) body over) args
  have reads : first = args.ordinary.thenMap (abstractPi body over) := rfl
  exact applyPi_abstract body over args.ordinary args.witness
    (by rw [← reads]; exact args.witnessOf.trans (outerApplication_at data function _ args).symm)

end PositiveData

section CurrentPrefix

variable {domain : Fibrant.{u+1,u} Γ} {codomain : Formed domain.family.total}

/-- Displayed rule (3) at a specific displayed prefix. In contrast to
    a predicate already defined on the old argument object, this
    predicate may use every witness in the current parameter context. -/
structure ContextualData (function : Term Δ (Formed.product domain codomain).total) where
  argument : Formed (PositiveData.ordinary function).family.total
  result : Formed (codomain.projection.pullback
    (argument.projection.thenMap (PositiveData.ordinaryValue function)))

namespace ContextualData

variable {function : Term Δ (Formed.product domain codomain).total} (data : ContextualData function)

noncomputable def resultAtArgument :
    Map data.argument.total (codomain.projection.pullback
      (data.argument.projection.thenMap (PositiveData.ordinaryValue function))) := by
  let value := data.argument.projection.thenMap (PositiveData.underlyingApplication function).name
  have determined : value.thenMap codomain.projection =
      data.argument.projection.thenMap (PositiveData.ordinaryValue function) :=
    congrArg data.argument.projection.thenMap (PositiveData.underlyingApplication_at function)
  exact ⟨fun point => ⟨(point, value.apply point), congrArg (fun name => name.apply point) determined⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (value.natural point sub))⟩

noncomputable def evaluated : Formed data.argument.total := pull data.resultAtArgument data.result

noncomputable def inner : Fibrant.{u+1,u+1} (PositiveData.ordinary function).family.total :=
  PositiveData.pi data.argument data.evaluated

noncomputable def displayed : Fibrant.{u+1,u+1} Δ := (PositiveData.ordinary function).pi data.inner

variable {E : Context.{u}} (atPrefix : Map E Δ)

structure FunctionSection where
  name : Map E data.displayed.family.total
  over : name.thenMap data.displayed.family.projection = atPrefix

structure DomainSection where
  ordinary : Map E (PositiveData.ordinary function).family.total
  over : ordinary.thenMap (PositiveData.ordinary function).family.projection = atPrefix
  witness : Map E data.argument.total
  witnessOf : witness.thenMap data.argument.projection = ordinary

variable {atPrefix} (fn : data.FunctionSection atPrefix) (arg : data.DomainSection atPrefix)

private noncomputable def appliedOrdinary : Map E data.inner.family.total :=
  evaluate fn.name arg.ordinary (arg.over.trans fn.over.symm)

private theorem ordinary_exact : (data.appliedOrdinary fn arg).thenMap data.inner.family.projection = arg.ordinary :=
  evaluate_at _ _ _

noncomputable def apply : Map E data.evaluated.total :=
  PositiveData.applyPi (data.appliedOrdinary fn arg) arg.witness (arg.witnessOf.trans (data.ordinary_exact fn arg).symm)

theorem apply_at : (data.apply fn arg).thenMap data.evaluated.projection = arg.witness :=
  PositiveData.applyPi_at _ _ _

noncomputable def ordinaryResult : Map data.evaluated.total codomain.total :=
  (carried data.resultAtArgument data.result).thenMap
    (data.result.projection.thenMap (codomain.projection.pullbackForget
      (data.argument.projection.thenMap (PositiveData.ordinaryValue function))))

theorem application_reads :
    (data.apply fn arg).thenMap data.ordinaryResult = arg.ordinary.thenMap (PositiveData.underlyingApplication function).name := by
  have agrees : data.ordinaryResult = data.evaluated.projection.thenMap
      (data.argument.projection.thenMap (PositiveData.underlyingApplication function).name) :=
    congrArg (fun name => name.thenMap (codomain.projection.pullbackForget
      (data.argument.projection.thenMap (PositiveData.ordinaryValue function))))
      (carried_over data.resultAtArgument data.result)
  rw [agrees]
  exact (congrArg (fun name => name.thenMap (data.argument.projection.thenMap
    (PositiveData.underlyingApplication function).name)) (data.apply_at fn arg)).trans
    (congrArg (fun name => name.thenMap (PositiveData.underlyingApplication function).name) arg.witnessOf)

namespace FunctionSection

noncomputable def substitute {E' : Context.{u}} (change : Map E' E) : data.FunctionSection (change.thenMap atPrefix) :=
  ⟨change.thenMap fn.name, congrArg change.thenMap fn.over⟩

end FunctionSection

namespace DomainSection

noncomputable def substitute {E' : Context.{u}} (change : Map E' E) : data.DomainSection (change.thenMap atPrefix) :=
  ⟨change.thenMap arg.ordinary, congrArg change.thenMap arg.over, change.thenMap arg.witness,
    congrArg change.thenMap arg.witnessOf⟩

noncomputable def fromSection (named : Map E (PositiveData.ordinary function).family.total)
    (over : named.thenMap (PositiveData.ordinary function).family.projection = atPrefix)
    (chosen : Map (PositiveData.ordinary function).family.total data.argument.total)
    (chosenOver : chosen.thenMap data.argument.projection = Map.identityMap _) : data.DomainSection atPrefix :=
  ⟨named, over, named.thenMap chosen, congrArg named.thenMap chosenOver⟩

end DomainSection

theorem apply_substitute {E' : Context.{u}} (change : Map E' E) :
    data.apply (fn.substitute data change) (arg.substitute data change) = change.thenMap (data.apply fn arg) := by
  let first := data.appliedOrdinary fn arg
  let agreement := arg.witnessOf.trans (data.ordinary_exact fn arg).symm
  exact PositiveData.applyPi_substitute first arg.witness agreement change (congrArg change.thenMap agreement)

noncomputable def abstract (body : Map data.argument.total data.evaluated.total)
    (over : body.thenMap data.evaluated.projection = Map.identityMap _) : data.FunctionSection atPrefix := by
  let inner := PositiveData.abstractPi body over
  let name := DependentProduct.abstract (a := (PositiveData.ordinary function).family.projection)
    (b := data.inner.family.projection) inner
    (fun point => congrArg (fun name => name.apply point) (PositiveData.abstractPi_at body over))
  exact ⟨atPrefix.thenMap name, rfl⟩

theorem abstract_beta (body : Map data.argument.total data.evaluated.total)
    (over : body.thenMap data.evaluated.projection = Map.identityMap _) :
    data.apply (data.abstract (atPrefix := atPrefix) body over) arg = arg.witness.thenMap body := by
  let first := data.appliedOrdinary (data.abstract (atPrefix := atPrefix) body over) arg
  have reads : first = arg.ordinary.thenMap (PositiveData.abstractPi body over) := rfl
  exact PositiveData.applyPi_abstract body over arg.ordinary arg.witness
    (by rw [← reads]; exact arg.witnessOf.trans (data.ordinary_exact _ arg).symm)

end ContextualData

end CurrentPrefix

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositive
