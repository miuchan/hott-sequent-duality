import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalSignatureLargeApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsSyntax (Scope ExternalTheory)
open SignatureExternalProducts (Argument Product)

universe u v w

noncomputable section

def liftMap {A B X Y Z : Context.{u}}
    {localProjection : Map A X} {originalProjection : Map B Y} {change : Map X Y}
    {cartesian : FamilyMap localProjection originalProjection change} (lift : cartesian.Lift)
    (parameter : Map Z X) (value : Map Z B)
    (over : ∀ {d} (point : Z.At d), originalProjection.apply (value.apply point) = change.apply (parameter.apply point)) :
    Map Z A where
  apply point := lift.lift (parameter.apply point) (value.apply point) (over point)
  natural point sub := by
    apply lift.ext
    · exact (localProjection.natural _ sub).symm.trans
        ((congrArg (fun x => X.restrict x sub) (lift.lift_parameter _ _ _)).trans
          ((parameter.natural point sub).trans (lift.lift_parameter _ _ _).symm))
    · exact (cartesian.value.natural _ sub).symm.trans
        ((congrArg (fun x => B.restrict x sub) (lift.lift_value _ _ _)).trans
          ((value.natural point sub).trans (lift.lift_value _ _ _).symm))

section ExternalScope

variable (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
  {P Q : Context.{u}} (over : Map P scope.total)

/-- The domain in the existing two-zone source extension. -/
noncomputable abbrev sourceDomain := domain.reindex scope.parameters

/-- The same external domain over the currently displayed prefix. -/
noncomputable abbrev arguments := (sourceDomain scope domain).reindex over

noncomputable abbrev retain := (sourceDomain scope domain).family.reindexFamilyMap over

theorem external_square :
    (scope.underExternal domain).parameters.thenMap domain.family.projection =
      (sourceDomain scope domain).family.projection.thenMap scope.parameters :=
  Map.equal_of_apply_eq fun value => (domain.family.reindexFamilyMap scope.parameters).over value

def sourceArgument (argument : Argument domain) : Argument (sourceDomain scope domain) :=
  ExternalTheory.pullArgument scope.parameters argument

def localArgument (argument : Argument domain) : Argument (arguments scope domain over) :=
  ExternalTheory.pullArgument over (sourceArgument scope domain argument)

theorem local_argument (argument : Argument domain) :
    (localArgument scope domain over argument).term.name.thenMap (retain scope domain over).value =
      over.thenMap (sourceArgument scope domain argument).term.name :=
  ExternalTheory.pulledArgument_over over (sourceArgument scope domain argument)

theorem external_argument (argument : Argument domain) :
    ((localArgument scope domain over argument).term.name.thenMap (retain scope domain over).value).thenMap
      (scope.underExternal domain).parameters = (over.thenMap scope.parameters).thenMap argument.term.name := by
  rw [local_argument]
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun name => name.apply (over.apply point))
    (ExternalTheory.pulledArgument_over scope.parameters argument)

/-- Reindex the actual argument extension along an arbitrary map of
displayed prefixes, keeping the underlying external argument. -/
def changeArguments (change : Map Q P) :
    Map (arguments scope domain (change.thenMap over)).family.total
      (arguments scope domain over).family.total :=
  liftMap ((sourceDomain scope domain).family.reindexLift over)
    ((arguments scope domain (change.thenMap over)).family.projection.thenMap change)
    (retain scope domain (change.thenMap over)).value
    (fun point => (retain scope domain (change.thenMap over)).over point)

theorem change_arguments_source (change : Map Q P) :
    (changeArguments scope domain over change).thenMap (retain scope domain over).value =
      (retain scope domain (change.thenMap over)).value :=
  Map.equal_of_apply_eq fun point =>
    ((sourceDomain scope domain).family.reindexLift over).lift_value (change.apply point.1)
      ((retain scope domain (change.thenMap over)).value.apply point)
      ((retain scope domain (change.thenMap over)).over point)

theorem change_arguments_projection (change : Map Q P) :
    (changeArguments scope domain over change).thenMap (arguments scope domain over).family.projection =
      (arguments scope domain (change.thenMap over)).family.projection.thenMap change :=
  Map.equal_of_apply_eq fun _ => rfl

theorem local_argument_change (change : Map Q P) (argument : Argument domain) :
    (localArgument scope domain (change.thenMap over) argument).term.name.thenMap
      (changeArguments scope domain over change) =
    change.thenMap (localArgument scope domain over argument).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((sourceDomain scope domain).family.reindexLift over).ext
  · exact (congrArg change.apply ((localArgument scope domain (change.thenMap over) argument).over point)).trans
      ((localArgument scope domain over argument).over (change.apply point)).symm
  · have moved := congrArg (fun name => name.apply
        ((localArgument scope domain (change.thenMap over) argument).term.name.apply point))
        (change_arguments_source scope domain over change)
    exact moved.trans ((congrArg (fun name => name.apply point)
      (local_argument scope domain (change.thenMap over) argument)).trans
        (congrArg (fun name => name.apply (change.apply point))
          (local_argument scope domain over argument)).symm)

end ExternalScope

section Evaluation

variable {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base}
  {P Q : Context.{u}} {over : Map P scope.total}

/-- A native application reading over the original external extension. -/
structure Evaluation (over : Map P scope.total) (body : Formed (scope.underExternal domain).total) where
  value : Map (arguments scope domain over).family.total body.total
  atArgument : ∀ {d} (point : (arguments scope domain over).family.total.At d),
    body.projection.apply (value.apply point) = (retain scope domain over).value.apply point

private def evaluateLarge
    {bodySpace : Presheaf.{v}} (bodyProjection : Map bodySpace (scope.underExternal domain).total)
    (function : Map P
      (DependentProduct.displayed (sourceDomain scope domain).family.projection bodyProjection).total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = over.apply point) :
    Map (arguments scope domain over).family.total bodySpace where
  apply point := DependentProduct.evaluate (function.apply point.1) ((retain scope domain over).value.apply point)
    (atPrefix point.1).symm
  natural point sub := by
    have reads := DependentProduct.evaluate_natural (function.apply point.1)
      ((retain scope domain over).value.apply point) (atPrefix point.1).symm sub
      (((sourceDomain scope domain).family.projection.natural _ sub).symm.trans
        (congrArg (fun point => scope.total.restrict point sub) (atPrefix point.1).symm))
    exact reads.trans (DependentProduct.evaluate_eq (function.natural point.1 sub)
      ((retain scope domain over).value.natural point sub) _ _)

def largeEvaluation (body : Formed (scope.underExternal domain).total) :
    (function : Map P (Formed.product (sourceDomain scope domain) body).total) →
    (∀ {d} (point : P.At d),
      (Formed.product (sourceDomain scope domain) body).projection.apply (function.apply point) = over.apply point) →
    Evaluation (domain := domain) over body :=
  match body with
  | .small body =>
    fun function atPrefix => ⟨evaluateLarge body.family.projection function atPrefix,
      fun point => DependentProduct.evaluate_at (function.apply point.1)
        ((retain scope domain over).value.apply point) (atPrefix point.1).symm⟩
  | .large body =>
    fun function atPrefix => ⟨evaluateLarge body.family.projection function atPrefix,
      fun point => DependentProduct.evaluate_at (function.apply point.1)
        ((retain scope domain over).value.apply point) (atPrefix point.1).symm⟩

def smallProduct (code : Term (scope.underExternal domain).total russellUniverse.{u}) :
    Product scope.total :=
  ⟨sourceDomain scope domain, code⟩

/-- The small rule starts with an element of the decoded Russell
product. Its native evaluation is obtained via the actual code
formation's conversion and the small product's encoding map. -/
private def castFamily {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (equal : A = B) :
    Map A.family.total B.family.total := by
  cases equal
  exact Map.identityMap _

private theorem castFamily_at {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (equal : A = B) :
    (castFamily equal).thenMap B.family.projection = A.family.projection := by
  cases equal
  rfl

def smallOrdinary (code : Term (scope.underExternal domain).total russellUniverse.{u}) :
    Map (Russell.decodeFibrant (smallProduct code).form.name).family.total
      ((sourceDomain scope domain).pi (Russell.decodeFibrant code.name)).family.total :=
  (castFamily (smallProduct code).form_decodes).thenMap
    (SmallDisplayedProducts.encodeMap (sourceDomain scope domain).family (Russell.decodeFibrant code.name).family)

theorem smallOrdinary_at (code : Term (scope.underExternal domain).total russellUniverse.{u}) :
    (smallOrdinary code).thenMap ((sourceDomain scope domain).pi (Russell.decodeFibrant code.name)).family.projection =
      (Russell.decodeFibrant (smallProduct code).form.name).family.projection :=
  castFamily_at (smallProduct code).form_decodes

def smallEvaluation (code : Term (scope.underExternal domain).total russellUniverse.{u})
    (function : Map P (Russell.decodeFibrant (smallProduct code).form.name).family.total)
    (atPrefix : ∀ {d} (point : P.At d),
      (Russell.decodeFibrant (smallProduct code).form.name).family.projection.apply (function.apply point) =
        over.apply point) : Evaluation (domain := domain) over (.decoded code) :=
  largeEvaluation (.decoded code) (function.thenMap (smallOrdinary code)) fun point =>
    (congrArg (fun name => name.apply (function.apply point)) (smallOrdinary_at code)).trans (atPrefix point)

namespace Evaluation

variable {body : Formed (scope.underExternal domain).total}
  (evaluation : Evaluation (domain := domain) over body)

/-- The codomain of a displayed body remembers the displayed prefix,
the one external argument, and the value of the underlying function. -/
abbrev BodySite (over : Map P scope.total) (body : Formed (scope.underExternal domain).total) :=
  body.projection.pullback (retain scope domain over).value

def site : Map (arguments scope domain over).family.total (BodySite (domain := domain) over body) :=
  ⟨fun point => ⟨(point, evaluation.value.apply point), evaluation.atArgument point⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (evaluation.value.natural point sub))⟩

def change (map : Map Q P) : Evaluation (domain := domain) (map.thenMap over) body where
  value := (changeArguments scope domain over map).thenMap evaluation.value
  atArgument point := (evaluation.atArgument ((changeArguments scope domain over map).apply point)).trans
    (congrArg (fun name => name.apply point) (change_arguments_source scope domain over map))

def changeSite (map : Map Q P) :
    Map (BodySite (domain := domain) (map.thenMap over) body) (BodySite (domain := domain) over body) :=
  ⟨fun point => ⟨((changeArguments scope domain over map).apply point.val.1, point.val.2),
    point.property.trans (congrArg (fun name => name.apply point.val.1)
      (change_arguments_source scope domain over map)).symm⟩,
    fun point sub => Subtype.ext (Prod.ext ((changeArguments scope domain over map).natural point.val.1 sub) rfl)⟩

theorem site_change (map : Map Q P) :
    (evaluation.change map).site.thenMap (changeSite (body := body) map) =
      (changeArguments scope domain over map).thenMap evaluation.site :=
  Map.equal_of_apply_eq fun _ => Subtype.ext rfl

theorem large_change (map : Map Q P) (body : Formed (scope.underExternal domain).total)
    (function : Map P (Formed.product (sourceDomain scope domain) body).total)
    (atPrefix : ∀ {d} (point : P.At d),
      (Formed.product (sourceDomain scope domain) body).projection.apply (function.apply point) = over.apply point) :
    largeEvaluation (over := map.thenMap over) body (map.thenMap function) (fun point => atPrefix (map.apply point)) =
      (largeEvaluation (over := over) body function atPrefix).change map := by
  have ext {left right : Evaluation (domain := domain) (map.thenMap over) body} (same : left.value = right.value) :
      left = right := by
    cases left
    cases right
    cases same
    rfl
  apply ext
  cases body <;> apply Map.equal_of_apply_eq <;> intro d point
  all_goals
    have moved := congrArg (fun name => name.apply point) (change_arguments_source scope domain over map)
    have projected := congrArg (sourceDomain scope domain).family.projection.apply moved
    exact DependentProduct.evaluate_eq (a := (sourceDomain scope domain).family.projection) rfl moved.symm
      (atPrefix (map.apply point.1)).symm (projected.trans (atPrefix (map.apply point.1)).symm)

theorem small_change (map : Map Q P) (code : Term (scope.underExternal domain).total russellUniverse.{u})
    (function : Map P (Russell.decodeFibrant (smallProduct code).form.name).family.total)
    (atPrefix : ∀ {d} (point : P.At d),
      (Russell.decodeFibrant (smallProduct code).form.name).family.projection.apply (function.apply point) =
        over.apply point) :
    smallEvaluation (over := map.thenMap over) code (map.thenMap function) (fun point => atPrefix (map.apply point)) =
      (smallEvaluation (over := over) code function atPrefix).change map :=
  large_change map (.decoded code) (function.thenMap (smallOrdinary code)) fun point =>
    (congrArg (fun name => name.apply (function.apply point)) (smallOrdinary_at code)).trans (atPrefix point)

variable (predicate : Fibrant.{u+1,v} (BodySite (domain := domain) over body))

abbrev displayedBody := predicate.reindex evaluation.site

/-- Displayed rules (6) and (7). The only additional values in the
product are the witnesses for the result of the function. -/
def displayProduct : Fibrant.{u+1,max (u+1) v} P :=
  (arguments scope domain over).pi (evaluation.displayedBody predicate)

/-- Open the actual displayed function in the extended context and
retain the result in the original displayed codomain. -/
def openDisplay
    (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point) :
    Map (arguments scope domain over).family.total predicate.family.total :=
  (DependentProduct.applyMap function atPrefix).thenMap (predicate.family.reindexFamilyMap evaluation.site).value

theorem open_display_at
    (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point) :
    (evaluation.openDisplay predicate function atPrefix).thenMap predicate.family.projection = evaluation.site :=
  Map.equal_of_apply_eq fun point =>
    congrArg evaluation.site.apply (DependentProduct.applyMap_at function atPrefix point)

def applyAlong (map : Map Q P)
    (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (argument : Argument domain) : Map Q predicate.family.total :=
  (localArgument scope domain (map.thenMap over) argument).term.name.thenMap
    ((changeArguments scope domain over map).thenMap (evaluation.openDisplay predicate function atPrefix))

def apply (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (argument : Argument domain) : Map P predicate.family.total :=
  (localArgument scope domain over argument).term.name.thenMap (evaluation.openDisplay predicate function atPrefix)

theorem apply_at (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point) (argument : Argument domain) :
    (evaluation.apply predicate function atPrefix argument).thenMap predicate.family.projection =
      (localArgument scope domain over argument).term.name.thenMap evaluation.site :=
  congrArg ((localArgument scope domain over argument).term.name.thenMap)
    (evaluation.open_display_at predicate function atPrefix)

theorem apply_change (map : Map Q P) (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point) (argument : Argument domain) :
    evaluation.applyAlong predicate map function atPrefix argument =
      map.thenMap (evaluation.apply predicate function atPrefix argument) :=
  congrArg (fun name => name.thenMap (evaluation.openDisplay predicate function atPrefix))
    (local_argument_change scope domain over map argument)

/-- The canonical Kan-preserving change-of-base comparison for the
displayed rule, with the body over the pulled external extension. -/
def displayReindexIso (map : Map Q P) :
    FibrantIso (((arguments scope domain over).reindex map).pi
      ((evaluation.displayedBody predicate).reindex ((arguments scope domain over).family.reindexFamilyMap map).value))
      ((evaluation.displayProduct predicate).reindex map) :=
  (arguments scope domain over).pi_reindexIso (evaluation.displayedBody predicate) map

/-- Section rule (6). Reindex the checked body coherence along the
native displayed evaluation, then take its dependent product. -/
def sectionProduct (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total) : Fibrant.{u+1,max (u+1) w} P :=
  (arguments scope domain over).pi (coherence.reindex (evaluation.openDisplay predicate function atPrefix))

def openSection (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total)
    (sectionTerm : Map P (evaluation.sectionProduct predicate function atPrefix coherence).family.total)
    (projects : ∀ {d} (point : P.At d), (sectionTerm.apply point).1 = point) :
    Map (arguments scope domain over).family.total coherence.family.total :=
  (DependentProduct.applyMap sectionTerm projects).thenMap
    (coherence.family.reindexFamilyMap (evaluation.openDisplay predicate function atPrefix)).value

theorem open_section_at (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total)
    (sectionTerm : Map P (evaluation.sectionProduct predicate function atPrefix coherence).family.total)
    (projects : ∀ {d} (point : P.At d), (sectionTerm.apply point).1 = point) :
    (evaluation.openSection predicate function atPrefix coherence sectionTerm projects).thenMap
      coherence.family.projection = evaluation.openDisplay predicate function atPrefix :=
  Map.equal_of_apply_eq fun point => congrArg (evaluation.openDisplay predicate function atPrefix).apply
    (DependentProduct.applyMap_at sectionTerm projects point)

def applySection (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total)
    (sectionTerm : Map P (evaluation.sectionProduct predicate function atPrefix coherence).family.total)
    (projects : ∀ {d} (point : P.At d), (sectionTerm.apply point).1 = point)
    (argument : Argument domain) : Map P coherence.family.total :=
  (localArgument scope domain over argument).term.name.thenMap
    (evaluation.openSection predicate function atPrefix coherence sectionTerm projects)

theorem apply_section_at (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total)
    (sectionTerm : Map P (evaluation.sectionProduct predicate function atPrefix coherence).family.total)
    (projects : ∀ {d} (point : P.At d), (sectionTerm.apply point).1 = point) (argument : Argument domain) :
    (evaluation.applySection predicate function atPrefix coherence sectionTerm projects argument).thenMap
      coherence.family.projection = evaluation.apply predicate function atPrefix argument :=
  congrArg ((localArgument scope domain over argument).term.name.thenMap)
    (evaluation.open_section_at predicate function atPrefix coherence sectionTerm projects)

theorem apply_section_change (map : Map Q P) (function : Map P (evaluation.displayProduct predicate).family.total)
    (atPrefix : ∀ {d} (point : P.At d), (function.apply point).1 = point)
    (coherence : Fibrant.{max (u+1) v,w} predicate.family.total)
    (sectionTerm : Map P (evaluation.sectionProduct predicate function atPrefix coherence).family.total)
    (projects : ∀ {d} (point : P.At d), (sectionTerm.apply point).1 = point) (argument : Argument domain) :
    (localArgument scope domain (map.thenMap over) argument).term.name.thenMap
      ((changeArguments scope domain over map).thenMap
        (evaluation.openSection predicate function atPrefix coherence sectionTerm projects)) =
      map.thenMap (evaluation.applySection predicate function atPrefix coherence sectionTerm projects argument) :=
  congrArg (fun name => name.thenMap (evaluation.openSection predicate function atPrefix coherence sectionTerm projects))
    (local_argument_change scope domain over map argument)

end Evaluation
end Evaluation
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal
