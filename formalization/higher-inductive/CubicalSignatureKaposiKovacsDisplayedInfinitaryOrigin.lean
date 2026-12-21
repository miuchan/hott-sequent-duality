import CubicalSignatureKaposiKovacsDisplayedDecodedSpine
import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SmallDisplayedProducts

universe u v w z

section ApplicationBaseChange

variable {context : Presheaf.{w}} {new : Presheaf.{z}} (change : Map new context)
  (domain : Fibrant.{w,u} context) (codomain : Fibrant.{max w u,v} domain.family.total)

private abbrev localDomain := pulledDomain change domain
private abbrev localCodomain := pulledCodomain change domain codomain
private abbrev iso := reindexIso change domain codomain
private abbrev domainMap := domain.family.reindexFamilyMap change
private abbrev codomainMap := codomain.family.reindexFamilyMap (domainMap change domain).value
private abbrev productMap := (fibrant domain codomain).family.reindexFamilyMap change

private def originalProduct {d : Nat} (function : ((fibrant domain codomain).reindex change).family.total.At d) :=
  (encodeMap domain.family codomain.family).apply ((productMap change domain codomain).value.apply function)

private def localProduct {d : Nat} (function : ((fibrant domain codomain).reindex change).family.total.At d) :=
  (encodeMap (localDomain change domain).family (localCodomain change domain codomain).family).apply
    ((iso change domain codomain).backward.value.apply function)

private theorem original_product_exact {d : Nat} (function : ((fibrant domain codomain).reindex change).family.total.At d) :
    (domain.reindexedPiMap codomain change).value.apply (localProduct change domain codomain function) =
      originalProduct change domain codomain function := by
  let pulled := (iso change domain codomain).backward.value.apply function
  let reindexed := reindexedMap change domain codomain
  have source : reindexed.value.apply pulled = (productMap change domain codomain).value.apply function :=
    (Fibrant.reindexIso_forward_project reindexed (reindexedLift change domain codomain)
      (reindexed_preserves change domain codomain) pulled).symm.trans
      (congrArg (productMap change domain codomain).value.apply ((iso change domain codomain).forward_backward function))
  let encoded := (domain.reindexedPiMap codomain change).value.apply (localProduct change domain codomain function)
  exact (encodeMap_decodeMap domain.family codomain.family encoded).symm.trans
    (congrArg (encodeMap domain.family codomain.family).apply source)

/-- Evaluating a reindexed small function after the canonical backwards comparison
    gives the same original value at the actually projected argument. -/
theorem reindexIso_evaluate_backward {d : Nat}
    (function : ((fibrant domain codomain).reindex change).family.total.At d)
    (argument : (localDomain change domain).family.total.At d)
    (localFits : (localDomain change domain).family.projection.apply argument =
      (localProduct change domain codomain function).1)
    (original : domain.family.projection.apply ((domainMap change domain).value.apply argument) =
      (originalProduct change domain codomain function).1) :
    (codomainMap change domain codomain).value.apply
      (DependentProduct.evaluate (localProduct change domain codomain function) argument localFits) =
      DependentProduct.evaluate (originalProduct change domain codomain function) ((domainMap change domain).value.apply argument) original := by
  have exactFunction := original_product_exact change domain codomain function
  have atOriginal := original.trans (congrArg Sigma.fst exactFunction).symm
  have evaluated := DependentProduct.productMap_evaluate (domainMap change domain) (codomainMap change domain codomain)
    (domain.family.reindexLift change) (localProduct change domain codomain function) argument localFits atOriginal
  exact evaluated.trans (DependentProduct.evaluate_eq exactFunction rfl atOriginal original)

end ApplicationBaseChange

end NatCubical.Glue.Sections.SmallDisplayedProducts

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedExternal
  (arguments changeArguments localArgument local_argument_change liftMap retain)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)

universe u

noncomputable section

variable {scope : Scope.{u}} {P Q E : Context.{u}} (over : Map P scope.total)
  (domain : Fibrant.{u+1,u} scope.base) (body : Term (scope.underExternal domain).total russellUniverse.{u})
  (bodyWitness : CodeWitness (bodyCode over domain body))
  (value : ValueOver (.decoded (sourceCode domain body)) over Q)

private abbrev productDomain := Domain.ofValue value (productWitness over domain body bodyWitness)

variable (selected : Map E (productDomain over domain body bodyWitness value).family.total)

private abbrev coordinate := selected.thenMap (productDomain over domain body bodyWitness value).family.projection

private abbrev parameter := (coordinate over domain body bodyWitness value selected).thenMap value.prior

private abbrev ordinary := (coordinate over domain body bodyWitness value selected).thenMap value.value

private theorem ordinary_fits {d : Nat} (point : E.At d) :
    ((Russell.decodeFibrant (sourceCode domain body).name).family.projection).apply
      ((ordinary over domain body bodyWitness value selected).apply point) =
      (over.apply ((parameter over domain body bodyWitness value selected).apply point)) :=
  congrArg (fun map => map.apply ((coordinate over domain body bodyWitness value selected).apply point)) value.agrees

/-- Reopen the original decoded function at the actual displayed field projection and native value. -/
def retainedFunction : Map E (FunctionContext over domain body) :=
  liftMap (SignatureLexical.decodedLift over (sourceCode domain body).name)
    (parameter over domain body bodyWitness value selected)
    (ordinary over domain body bodyWitness value selected)
    (ordinary_fits over domain body bodyWitness value selected)

theorem retainedFunction_parameter :
    (retainedFunction over domain body bodyWitness value selected).thenMap (functionParameter over domain body) =
      parameter over domain body bodyWitness value selected :=
  Map.equal_of_apply_eq fun point =>
    (SignatureLexical.decodedLift over (sourceCode domain body).name).lift_parameter
      ((parameter over domain body bodyWitness value selected).apply point)
      ((ordinary over domain body bodyWitness value selected).apply point)
      (ordinary_fits over domain body bodyWitness value selected point)

theorem retainedFunction_value :
    (retainedFunction over domain body bodyWitness value selected).thenMap
      (SignatureLexical.decodedMap over (sourceCode domain body).name).value =
      ordinary over domain body bodyWitness value selected :=
  Map.equal_of_apply_eq fun point =>
    (SignatureLexical.decodedLift over (sourceCode domain body).name).lift_value
      ((parameter over domain body bodyWitness value selected).apply point)
      ((ordinary over domain body bodyWitness value selected).apply point)
      (ordinary_fits over domain body bodyWitness value selected point)

private theorem apply_congr {X Y : Context.{u}} {code : Map X russellUniverse.{u}} (witness : CodeWitness code)
    {first next : Map Y X} {before after : Map Y Russell.decoded.{u}.total}
    (parameters : first = next) (values : before = after)
    (readsBefore : before.thenMap Russell.decoded.projection = first.thenMap code)
    (readsAfter : after.thenMap Russell.decoded.projection = next.thenMap code) :
    witness.apply first before readsBefore = witness.apply next after readsAfter := by
  cases parameters
  cases values
  rfl

/-- The inherited displayed function has the exact original product code when read at its
    actual coordinate. This compares the old chosen witnesses, without reforming a product. -/
theorem retained_displayed_code :
    (coordinate over domain body bodyWitness value selected).thenMap (productDomain over domain body bodyWitness value).codeAt =
      productPredicateAt over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected) := by
  let committed := productWitness over domain body bodyWitness
  let localDomain := productDomain over domain body bodyWitness value
  let here := coordinate over domain body bodyWitness value selected
  let carried := retainedFunction over domain body bodyWitness value selected
  have ordinaryReads := retainedFunction_value over domain body bodyWitness value selected
  have original := ((congrArg carried.thenMap (realizedMember_universal over (sourceCode domain body).name)).symm.trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (sourceCode domain body).name).value) ordinaryReads)).symm
  exact (committed.apply_substitute here localDomain.parameters localDomain.universal localDomain.universal_over).symm.trans
    (apply_congr committed (retainedFunction_parameter over domain body bodyWitness value selected).symm original _ rfl)

/-- Recover the actual displayed section in the retained compiler's original product expression. -/
def retainedMember :
    MemberAt (productPredicateAt over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected)) :=
  retained_displayed_code over domain body bodyWitness value selected ▸
    SignatureLexical.member (coordinate over domain body bodyWitness value selected)
      (productDomain over domain body bodyWitness value).codeAt selected (fun _ => rfl)

/-- Evaluate the actual retained product at an original external argument. -/
def applyRetained (argument : Argument domain) :
    MemberAt (applicationCode over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected) argument) :=
  apply over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected)
    (retainedMember over domain body bodyWitness value selected) argument

section Application

variable (argument : Argument domain)

private abbrev consumedSite := (retainedFunction over domain body bodyWitness value selected).thenMap
  (applicationBase over domain body argument)

/-- The inherited displayed prefix, supplied with the original external input. -/
def retainedArgument : Map E (arguments scope domain over).family.total :=
  (parameter over domain body bodyWitness value selected).thenMap (localArgument scope domain over argument).term.name

/-- The ordinary body selected by the original product at the actual external input. -/
def retainedOrdinary : Map E (Russell.decodeFibrant body.name).family.total :=
  (consumedSite over domain body bodyWitness value selected argument).thenMap
    ((Russell.decodeFibrant body.name).family.projection.pullbackForget (retain scope domain (sourceParameter over domain body)).value)

private abbrev bodyMember := (retainedOrdinary over domain body bodyWitness value selected argument).thenMap
  (Russell.decoded.reindexFamilyMap body.name).value

private theorem retainedArgument_at :
    (consumedSite over domain body bodyWitness value selected argument).thenMap
      (((Russell.decodeFibrant body.name).family.projection.pullbackProjection (retain scope domain (sourceParameter over domain body)).value).thenMap
        (changeArguments scope domain over (functionParameter over domain body))) =
      retainedArgument over domain body bodyWitness value selected argument := by
  change (retainedFunction over domain body bodyWitness value selected).thenMap
      ((localArgument scope domain (sourceParameter over domain body) argument).term.name.thenMap
        (changeArguments scope domain over (functionParameter over domain body))) = _
  rw [local_argument_change]
  exact congrArg (fun map => map.thenMap (localArgument scope domain over argument).term.name)
    (retainedFunction_parameter over domain body bodyWitness value selected)

private theorem retainedOrdinary_projects :
    (retainedOrdinary over domain body bodyWitness value selected argument).thenMap (Russell.decodeFibrant body.name).family.projection =
      (retainedArgument over domain body bodyWitness value selected argument).thenMap (retain scope domain over).value := by
  have old := congrArg (retainedFunction over domain body bodyWitness value selected).thenMap
    (applied_ordinary_argument over domain body argument)
  have parameterAt := congrArg (fun map => map.thenMap over) (retainedFunction_parameter over domain body bodyWitness value selected)
  have argumentAt := SignatureKaposiKovacsDisplayedExternal.local_argument scope domain over argument
  exact old.trans ((congrArg (fun map => map.thenMap (SignatureKaposiKovacsDisplayedExternal.sourceArgument scope domain argument).term.name) parameterAt).trans
    (congrArg (parameter over domain body bodyWitness value selected).thenMap argumentAt).symm)

/-- The displayed result evaluates the retained body witness at the original ordinary value and actual argument. -/
theorem retained_application_code :
    applicationCode over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected) argument =
      bodyWitness.apply (retainedArgument over domain body bodyWitness value selected argument)
        (bodyMember over domain body bodyWitness value selected argument)
        (congrArg (fun map => map.thenMap body.name) (retainedOrdinary_projects over domain body bodyWitness value selected argument)) := by
  refine (application_code_reads over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected) argument).trans ?_
  exact apply_congr bodyWitness (retainedArgument_at over domain body bodyWitness value selected argument) rfl _ _

end Application

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SignatureExternalProducts

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term SectionAt MemberAt)

universe u v

namespace Product

section Comparison

variable {X Y : Context.{u}} (product : Product X) (change : Map Y X)

private theorem mpr_trans {A B C : Sort v} (first : A = B) (next : B = C) (value : C) :
    first.mpr (next.mpr value) = (first.trans next).mpr value := by
  cases first
  cases next
  rfl

private def castPoint {B : Context.{u}} {first next : Fibrant.{u+1,u} B} (same : first = next)
    {d : Nat} (point : first.family.total.At d) : next.family.total.At d :=
  cast (congrArg (fun family => family.family.total.At d) same) point

private theorem cast_point_comp {B : Context.{u}} {first middle next : Fibrant.{u+1,u} B}
    (one : first = middle) (two : middle = next) {d : Nat} (point : first.family.total.At d) :
    castPoint (one.trans two) point = castPoint two (castPoint one point) := by
  cases one
  cases two
  rfl

private theorem cast_point_injective {B : Context.{u}} {first next : Fibrant.{u+1,u} B} (same : first = next) {d : Nat} :
    Function.Injective (castPoint same (d := d)) := by
  cases same
  exact fun _ _ equal => equal

private abbrev oldSmall := SmallDisplayedProducts.fibrant product.domain product.codomain
private abbrev localSmall := SmallDisplayedProducts.fibrant (SmallDisplayedProducts.pulledDomain change product.domain)
  (SmallDisplayedProducts.pulledCodomain change product.domain product.codomain)

private abbrev localDecodes : Russell.decodeFibrant (product.reindex change).form.name = localSmall product change :=
  (product.reindex change).form_decodes.trans
    (congrArg (SmallDisplayedProducts.fibrant (product.domain.reindex change)) (product.codomain_reindex change))

private abbrev oldDecodes : Russell.decodeFibrant (change.thenMap product.form.name) = (oldSmall product).reindex change :=
  (Russell.decodeFibrant_reindex product.form.name change).symm.trans (congrArg (fun family => family.reindex change) product.form_decodes)

private theorem iso_exact : product.form_reindexIso change =
    ((congrArg (fun family => FibrantIso family (Russell.decodeFibrant (change.thenMap product.form.name)))
      (localDecodes product change)).trans (congrArg (FibrantIso (localSmall product change)) (oldDecodes product change))).mpr
      (SmallDisplayedProducts.reindexIso change product.domain product.codomain) := by
  unfold Product.form_reindexIso
  rw (config := { transparency := .default }) [mpr_trans, mpr_trans, mpr_trans]
  rfl

private theorem iso_cast_backward {B : Context.{u}} {first first' next next' : Fibrant.{u+1,u} B}
    (domain : first = first') (range : next = next') (iso : FibrantIso first' next') {d : Nat} (point : next.family.total.At d) :
    castPoint domain (((congrArg (fun family => FibrantIso family next) domain).trans (congrArg (FibrantIso first') range)).mpr iso
      |>.backward.value.apply point) = iso.backward.value.apply (castPoint range point) := by
  cases domain
  cases range
  rfl

private theorem iso_backward_at {d : Nat} (point : (Russell.decodeFibrant (change.thenMap product.form.name)).family.total.At d) :
    castPoint (localDecodes product change) ((product.form_reindexIso change).backward.value.apply point) =
      (SmallDisplayedProducts.reindexIso change product.domain product.codomain).backward.value.apply
        (castPoint (oldDecodes product change) point) := by
  rw [iso_exact]
  exact iso_cast_backward (localDecodes product change) (oldDecodes product change)
    (SmallDisplayedProducts.reindexIso change product.domain product.codomain) point

private theorem iso_cast_forward {B : Context.{u}} {first first' next next' : Fibrant.{u+1,u} B}
    (domain : first = first') (range : next = next') (iso : FibrantIso first' next') {d : Nat} (point : first.family.total.At d) :
    castPoint range (((congrArg (fun family => FibrantIso family next) domain).trans (congrArg (FibrantIso first') range)).mpr iso
      |>.forward.value.apply point) = iso.forward.value.apply (castPoint domain point) := by
  cases domain
  cases range
  rfl

/-- The chosen small Π comparison transports the actual decoded
function by its strict Russell code equality. -/
theorem form_reindexIso_forward_cast {d : Nat} (point : (Russell.decodeFibrant (product.reindex change).form.name).family.total.At d) :
    (product.form_reindexIso change).forward.value.apply point =
      cast (congrArg (fun code => (Russell.decodeFibrant code).family.total.At d) (product.form_reindex change)) point := by
  have canonical := iso_cast_forward (localDecodes product change) (oldDecodes product change)
    (SmallDisplayedProducts.reindexIso change product.domain product.codomain) point
  rw [← iso_exact product change] at canonical
  have exactForward := StrictSmallProductKan.reindexIso_forward_cast change product.domain product.codomain
    (castPoint (localDecodes product change) point)
  apply cast_point_injective (oldDecodes product change)
  change _ = castPoint (oldDecodes product change) (castPoint (congrArg Russell.decodeFibrant (product.form_reindex change)) point)
  rw [← cast_point_comp]
  exact canonical.trans (exactForward.trans (cast_point_comp (localDecodes product change)
    (StrictSmallProductKan.reindex_fibrant change product.domain product.codomain).symm point).symm)

private theorem section_cast_at {B : Context.{u}} {A C : Fibrant.{u+1,u} B} (same : A = C) (member : SectionAt A)
    {d : Nat} (point : B.At d) : (cast (congrArg SectionAt same) member).term.name.apply point =
      castPoint same (member.term.name.apply point) := by cases same; rfl

private theorem decodedMap_at_reindex {A B : Context.{u}} (map : Map A B) (code : Map B russellUniverse.{u})
    {d : Nat} (point : (Russell.decodeFibrant (map.thenMap code)).family.total.At d) :
    (SignatureLexical.decodedMap map code).value.apply point =
      ((Russell.decodeFibrant code).family.reindexFamilyMap map).value.apply
        (castPoint (Russell.decodeFibrant_reindex code map).symm point) := by
  let F := Russell.decodeFibrant code
  let F' := Russell.decodeFibrant (map.thenMap code)
  have exactAt {R : Fibrant.{u+1,u} A} (same : F.reindex map = R) (member : R.family.total.At d) :
      (F.family.realizedMap map (congrArg Fibrant.family same)).value.apply member =
        (F.family.reindexFamilyMap map).value.apply (castPoint same.symm member) := by
    cases same
    rfl
  exact exactAt (Russell.decodeFibrant_reindex code map) point

private theorem reindex_project_cast {A B : Context.{u}} (map : Map A B) {F G : Fibrant.{u+1,u} B}
    (same : F = G) {d : Nat} (point : (F.reindex map).family.total.At d) :
    (G.family.reindexFamilyMap map).value.apply (castPoint (congrArg (fun F => F.reindex map) same) point) =
      castPoint same ((F.family.reindexFamilyMap map).value.apply point) := by cases same; rfl

private theorem original_argument_function {d : Nat}
    (point : (Russell.decodeFibrant (change.thenMap product.form.name)).family.total.At d) :
    ((oldSmall product).family.reindexFamilyMap change).value.apply (castPoint (oldDecodes product change) point) =
      castPoint product.form_decodes ((SignatureLexical.decodedMap change product.form.name).value.apply point) := by
  rw [cast_point_comp]
  refine (reindex_project_cast change product.form_decodes
    (castPoint (Russell.decodeFibrant_reindex product.form.name change).symm point)).trans ?_
  exact congrArg (castPoint product.form_decodes) (decodedMap_at_reindex change product.form.name point).symm

private theorem cast_projection {B : Context.{u}} {F G : Fibrant.{u+1,u} B} (same : F = G)
    {d : Nat} (point : F.family.total.At d) : (castPoint same point).1 = point.1 := by
  cases same
  rfl

private theorem cast_small_evaluation {B : Context.{u}} (domain : Fibrant.{u+1,u} B)
    {first next : Fibrant.{u+1,u} domain.family.total} (same : first = next) {d : Nat}
    (function : (SmallDisplayedProducts.fibrant domain first).family.total.At d)
    (argument : domain.family.total.At d)
    (fitsFirst : domain.family.projection.apply argument = function.1)
    (fitsNext : domain.family.projection.apply argument =
      (castPoint (congrArg (SmallDisplayedProducts.fibrant domain) same) function).1) :
    castPoint same (DependentProduct.evaluate (SmallDisplayedProducts.encodeMap domain.family first.family |>.apply function)
      argument fitsFirst) =
      DependentProduct.evaluate (SmallDisplayedProducts.encodeMap domain.family next.family |>.apply
        (castPoint (congrArg (SmallDisplayedProducts.fibrant domain) same) function)) argument fitsNext := by
  cases same
  rfl

/-- Encode a decoded member of the original small product as a large dependent function. -/
def encodeNative : Map (Russell.decodeFibrant product.form.name).family.total (product.domain.pi product.codomain).family.total :=
  let convert : Map (Russell.decodeFibrant product.form.name).family.total (oldSmall product).family.total :=
    (congrArg (fun F : Fibrant.{u+1,u} X => Map F.family.total (oldSmall product).family.total) product.form_decodes).mpr
      (Map.identityMap _)
  convert.thenMap (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family)

private theorem encodeNative_at {d : Nat} (point : (Russell.decodeFibrant product.form.name).family.total.At d) :
    (product.encodeNative.apply point) =
      (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family).apply (castPoint product.form_decodes point) := by
  have transport {F G : Fibrant.{u+1,u} X} (same : F = G) (value : F.family.total.At d) :
      ((congrArg (fun F : Fibrant.{u+1,u} X => Map F.family.total G.family.total) same).mpr (Map.identityMap G.family.total)).apply value =
        castPoint same value := by cases same; rfl
  exact congrArg (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family).apply
    (transport product.form_decodes point)

/-- The ordinary Cartesian projection of the argument goes to the domain of the original product. -/
abbrev originalArgument (argument : Argument (product.domain.reindex change)) : Map Y product.domain.family.total :=
  argument.term.name.thenMap (product.domain.family.reindexFamilyMap change).value

abbrev originalFunction (function : MemberAt (change.thenMap product.form.name)) :
    Map Y (product.domain.pi product.codomain).family.total :=
  (function.term.name.thenMap (SignatureLexical.decodedMap change product.form.name).value).thenMap product.encodeNative

/-- The pulled native result can be read at the actual original codomain, including its exact selected value. -/
abbrev originalResult (argument : Argument (product.domain.reindex change))
    (result : MemberAt (argument.term.name.thenMap (product.reindex change).body.name)) : Map Y product.codomain.family.total :=
  (result.term.name.thenMap (SignatureLexical.decodedMap argument.term.name (product.reindex change).body.name).value).thenMap
    (SignatureLexical.decodedMap (product.domain.family.reindexFamilyMap change).value product.body.name).value

/-- The displayed comparison only needs equality of arguments and encoded functions over the native point. -/
theorem originalApplication_fits (function : MemberAt (change.thenMap product.form.name))
    (argument : Argument (product.domain.reindex change)) {d : Nat} (point : Y.At d) :
    product.domain.family.projection.apply ((product.originalArgument change argument).apply point) =
      ((product.originalFunction change function).apply point).1 := by
  let raw := (SignatureLexical.decodedMap change product.form.name).value.apply (function.term.name.apply point)
  have projected := ((product.domain.family.reindexFamilyMap change).over (argument.term.name.apply point)).trans
    (congrArg change.apply (argument.over point))
  have selected := ((SignatureLexical.decodedMap change product.form.name).over (function.term.name.apply point)).trans
    (congrArg change.apply (function.atParameter point))
  have eq := (congrArg Sigma.fst (encodeNative_at product raw)).trans (cast_projection product.form_decodes raw)
  exact projected.trans (selected.symm.trans eq.symm)

/-- Applying the actual reindexed native product projects to its ordinary value at the original argument. -/
theorem applyAlong_projected (function : MemberAt (change.thenMap product.form.name))
    (argument : Argument (product.domain.reindex change)) {d : Nat} (point : Y.At d) :
    (product.originalResult change argument (product.applyAlong change function argument)).apply point =
      DependentProduct.evaluate ((product.originalFunction change function).apply point)
        ((product.originalArgument change argument).apply point) (product.originalApplication_fits change function argument point) := by
  let pulled := product.reindex change
  let iso := product.form_reindexIso change
  let localSelected : MemberAt pulled.form.name :=
    ⟨Term.named (function.term.name.thenMap iso.backward.value), fun entry =>
      (iso.backward.over (function.term.name.apply entry)).trans (function.atParameter entry)⟩
  let localFunction := castPoint pulled.form_decodes (localSelected.term.name.apply point)
  let localArgument := argument.term.name.apply point
  have localFits : pulled.domain.family.projection.apply localArgument = localFunction.1 :=
    (argument.over point).trans ((cast_projection pulled.form_decodes (localSelected.term.name.apply point)).trans
      (localSelected.atParameter point)).symm
  let localValue := DependentProduct.evaluate (SmallDisplayedProducts.encodeMap pulled.domain.family pulled.codomain.family |>.apply localFunction)
    localArgument localFits
  let actualSmall := cast (congrArg SectionAt pulled.form_decodes) localSelected
  have actualPoint : actualSmall.term.name.apply (pulled.domain.family.projection.apply localArgument) = localFunction :=
    (congrArg actualSmall.term.name.apply (argument.over point)).trans (section_cast_at pulled.form_decodes localSelected point)
  have readLocal : (SignatureLexical.decodedMap argument.term.name pulled.body.name).value.apply
        ((product.applyAlong change function argument).term.name.apply point) = localValue := by
    have named := pulled.apply_reads localSelected argument point
    have reduced := congrArg (fun map => map.apply point) (pulled.cut_executes localSelected argument)
    have exactEvaluation := DependentProduct.evaluate_eq
      (congrArg (SmallDisplayedProducts.encodeMap pulled.domain.family pulled.codomain.family).apply actualPoint) rfl
      (actualSmall.atParameter (pulled.domain.family.projection.apply localArgument)).symm localFits
    exact named.trans (reduced.trans exactEvaluation)
  let castFamily := product.codomain_reindex change
  let transported := castPoint (congrArg (SmallDisplayedProducts.fibrant pulled.domain) castFamily) localFunction
  have transportedFits : pulled.domain.family.projection.apply localArgument = transported.1 :=
    localFits.trans (cast_projection (congrArg (SmallDisplayedProducts.fibrant pulled.domain) castFamily) localFunction).symm
  have originalRead := decodedMap_at_reindex (product.domain.family.reindexFamilyMap change).value product.body.name localValue
  have chosenAt : transported = (SmallDisplayedProducts.reindexIso change product.domain product.codomain).backward.value.apply
    (castPoint (oldDecodes product change) (function.term.name.apply point)) := by
    exact (cast_point_comp pulled.form_decodes (congrArg (SmallDisplayedProducts.fibrant pulled.domain) castFamily)
      (localSelected.term.name.apply point)).symm.trans (iso_backward_at product change (function.term.name.apply point))
  have localEval := cast_small_evaluation pulled.domain castFamily localFunction localArgument localFits transportedFits
  let original := (product.originalFunction change function).apply point
  let movedFunction := castPoint (oldDecodes product change) (function.term.name.apply point)
  have originalExact := original_argument_function product change (function.term.name.apply point)
  have originalCmp : (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family).apply
      (((oldSmall product).family.reindexFamilyMap change).value.apply movedFunction) = original :=
    (congrArg (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family).apply originalExact).trans
      (encodeNative_at product ((SignatureLexical.decodedMap change product.form.name).value.apply (function.term.name.apply point))).symm
  have localCmp := congrArg (SmallDisplayedProducts.encodeMap pulled.domain.family
    (product.codomain.reindex (product.domain.family.reindexFamilyMap change).value).family).apply chosenAt
  have evaluatedFit : pulled.domain.family.projection.apply localArgument =
      ((SmallDisplayedProducts.encodeMap pulled.domain.family
        (product.codomain.reindex (product.domain.family.reindexFamilyMap change).value).family).apply transported).1 := transportedFits
  have newFit := evaluatedFit.trans (congrArg Sigma.fst localCmp)
  have oldFit := (product.originalApplication_fits change function argument point).trans (congrArg Sigma.fst originalCmp).symm
  have reduced := SmallDisplayedProducts.reindexIso_evaluate_backward change product.domain product.codomain movedFunction
    localArgument newFit oldFit
  exact (congrArg (SignatureLexical.decodedMap (product.domain.family.reindexFamilyMap change).value product.body.name).value.apply readLocal).trans
    (originalRead.trans ((congrArg (product.codomain.family.reindexFamilyMap (product.domain.family.reindexFamilyMap change).value).value.apply
       (localEval.trans (DependentProduct.evaluate_eq localCmp rfl evaluatedFit newFit))).trans
        (reduced.trans (DependentProduct.evaluate_eq originalCmp rfl oldFit (product.originalApplication_fits change function argument point)))))

end Comparison

end Product
end NatCubical.Glue.Sections.SignatureExternalProducts

namespace NatCubical.Glue.Sections.SignatureExternalProducts.Product

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureSurface (Term)
open SignatureKaposiKovacsDisplayedExternal (smallOrdinary smallProduct)

universe u

/-- The original small-product encoding retains the parameter of the independently read function. -/
theorem encodeNative_projects {X : Context.{u}} (product : Product X) {d : Nat}
    (entry : (Russell.decodeFibrant product.form.name).family.total.At d) :
    (product.encodeNative.apply entry).1 = entry.1 :=
  (congrArg Sigma.fst (encodeNative_at product entry)).trans (cast_projection product.form_decodes entry)

/-- The product reader uses the same encoding of the original native function. -/
theorem encodeNative_smallOrdinary {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base}
    (body : Term (scope.underExternal domain).total russellUniverse.{u}) :
    (smallProduct body).encodeNative = smallOrdinary body := by
  let product := smallProduct (domain := domain) body
  apply Map.equal_of_apply_eq
  intro d point
  have exactCast {B : Context.{u}} {F G : Fibrant.{u+1,u} B} (same : F = G) (value : F.family.total.At d) :
      (show Map F.family.total G.family.total from by cases same; exact Map.identityMap _).apply value = castPoint same value := by
    cases same
    rfl
  exact (encodeNative_at product point).trans
    (congrArg (SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family).apply
      (exactCast product.form_decodes point).symm)

end NatCubical.Glue.Sections.SignatureExternalProducts.Product

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Term)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedExternal
  (arguments localArgument local_argument retain smallOrdinary smallProduct sourceArgument)

universe u

noncomputable section

variable {scope : Scope.{u}} {P Q E : Context.{u}} (over : Map P scope.total)
  (domain : Fibrant.{u+1,u} scope.base) (body : Term (scope.underExternal domain).total russellUniverse.{u})
  (bodyWitness : CodeWitness (bodyCode over domain body))
  (value : ValueOver (.decoded (sourceCode domain body)) over Q)
  (selected : Map E (productDomain over domain body bodyWitness value).family.total)
  (argument : Argument domain)

private abbrev retainedNative := ordinary over domain body bodyWitness value selected
private abbrev retainedPrefix := parameter over domain body bodyWitness value selected

private abbrev originalArgumentMap := ((retainedPrefix over domain body bodyWitness value selected).thenMap over).thenMap
  (sourceArgument scope domain argument).term.name

private theorem retained_evaluation_fits {d : Nat} (point : E.At d) :
    (smallProduct body).domain.family.projection.apply
        ((originalArgumentMap over domain body bodyWitness value selected argument).apply point) =
      ((smallProduct body).encodeNative.apply ((retainedNative over domain body bodyWitness value selected).apply point)).1 :=
  ((sourceArgument scope domain argument).over (over.apply ((retainedPrefix over domain body bodyWitness value selected).apply point))).trans
    ((ordinary_fits over domain body bodyWitness value selected point).symm.trans
      ((smallProduct body).encodeNative_projects ((retainedNative over domain body bodyWitness value selected).apply point)).symm)

/-- Reading a retained small product evaluates the encoded original function at the original external argument. -/
theorem retainedOrdinary_at {d : Nat} (point : E.At d) :
    (retainedOrdinary over domain body bodyWitness value selected argument).apply point =
      DependentProduct.evaluate ((smallProduct body).encodeNative.apply ((retainedNative over domain body bodyWitness value selected).apply point))
        ((originalArgumentMap over domain body bodyWitness value selected argument).apply point)
        (retained_evaluation_fits over domain body bodyWitness value selected argument point) := by
  let carried := retainedFunction over domain body bodyWitness value selected
  let atFunction := carried.apply point
  let actualBase := sourceParameter over domain body
  let localInput := (localArgument scope domain actualBase argument).term.name.apply atFunction
  let localArgument := (retain scope domain actualBase).value.apply localInput
  let rawFn := (SignatureLexical.decodedMap over (sourceCode domain body).name).value.apply atFunction
  let localFunction := (smallOrdinary body).apply rawFn
  have base := congrArg (fun map => over.apply (map.apply point))
    (retainedFunction_parameter over domain body bodyWitness value selected)
  have argumentAt : localArgument = (originalArgumentMap over domain body bodyWitness value selected argument).apply point :=
    (congrArg (fun map => map.apply atFunction) (local_argument scope domain actualBase argument)).trans
      (congrArg (sourceArgument scope domain argument).term.name.apply base)
  have functionAt : localFunction =
      (smallProduct body).encodeNative.apply ((retainedNative over domain body bodyWitness value selected).apply point) :=
    (congrArg (fun map => map.apply rawFn) (Product.encodeNative_smallOrdinary body).symm).trans
      (congrArg (smallProduct body).encodeNative.apply (congrArg (fun map => map.apply point)
        (retainedFunction_value over domain body bodyWitness value selected)))
  have fits : (smallProduct body).domain.family.projection.apply localArgument = localFunction.1 :=
    (congrArg (smallProduct body).domain.family.projection.apply argumentAt).trans
      ((retained_evaluation_fits over domain body bodyWitness value selected argument point).trans (congrArg Sigma.fst functionAt).symm)
  change DependentProduct.evaluate localFunction localArgument fits = _
  exact DependentProduct.evaluate_eq functionAt argumentAt fits
    (retained_evaluation_fits over domain body bodyWitness value selected argument point)

variable {current : Context.{u}} (erase : Map E current) (change : Map current scope.total)
  (nativeFunction : MemberAt (change.thenMap (sourceCode domain body).name))
  (nativeArgument : Argument ((smallProduct body).domain.reindex change))

/-- The retained displayed application and the native fallback use the same old body value, when their
    actual function and argument projections agree at the original scope. -/
theorem retainedOrdinary_matches_applyAlong
    (readsFunction : (retainedFunction over domain body bodyWitness value selected).thenMap
        (SignatureLexical.decodedMap over (sourceCode domain body).name).value =
      (erase.thenMap nativeFunction.term.name).thenMap (SignatureLexical.decodedMap change (sourceCode domain body).name).value)
    (readsArgument : (retainedArgument over domain body bodyWitness value selected argument).thenMap
        (retain scope domain over).value =
      erase.thenMap ((smallProduct body).originalArgument change nativeArgument)) :
    retainedOrdinary over domain body bodyWitness value selected argument =
      erase.thenMap ((smallProduct body).originalResult change nativeArgument
        ((smallProduct body).applyAlong change nativeFunction nativeArgument)) := by
  apply Map.equal_of_apply_eq
  intro d point
  have functions : (retainedNative over domain body bodyWitness value selected).thenMap (smallProduct body).encodeNative =
      erase.thenMap ((smallProduct body).originalFunction change nativeFunction) :=
    congrArg (fun map => map.thenMap (smallProduct body).encodeNative)
      ((retainedFunction_value over domain body bodyWitness value selected).symm.trans readsFunction)
  have arguments : originalArgumentMap over domain body bodyWitness value selected argument =
      erase.thenMap ((smallProduct body).originalArgument change nativeArgument) :=
    (congrArg (retainedPrefix over domain body bodyWitness value selected).thenMap
      (local_argument scope domain over argument).symm).trans readsArgument
  have sameFunction := congrArg (fun map => map.apply point) functions
  have sameArgument := congrArg (fun map => map.apply point) arguments
  exact (retainedOrdinary_at over domain body bodyWitness value selected argument point).trans
    ((DependentProduct.evaluate_eq sameFunction sameArgument
      (retained_evaluation_fits over domain body bodyWitness value selected argument point)
      ((smallProduct body).originalApplication_fits change nativeFunction nativeArgument (erase.apply point))).trans
      ((smallProduct body).applyAlong_projected change nativeFunction nativeArgument (erase.apply point)).symm)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Term)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)

universe u

noncomputable section

variable {scope current : Scope.{u}} {P Q E : Context.{u}} (over : Map P scope.total)
  (domain : Fibrant.{u+1,u} scope.base) (body : Term (scope.underExternal domain).total russellUniverse.{u})
  (bodyWitness : CodeWitness (bodyCode over domain body))
  (value : ValueOver (.decoded (sourceCode domain body)) over Q)
  (selected : Map E (productDomain over domain body bodyWitness value).family.total)
  (argument : Argument domain) (erase : Map E current.total) (change : Map current.total scope.total)
  (nativeFunction : MemberAt (change.thenMap (sourceCode domain body).name))
  (nativeArgument : Argument ((smallProduct body).domain.reindex change))

/-- The result code names the actual cut along the current external argument. -/
def retainedCutCode : Term current.total russellUniverse.{u} :=
  Term.named (nativeArgument.term.name.thenMap ((smallProduct body).reindex change).body.name)

private abbrev retainedCutMember := (smallProduct body).applyAlong change nativeFunction nativeArgument

variable (readsArgument : (retainedArgument over domain body bodyWitness value selected argument).thenMap
      (retain scope domain over).value =
    erase.thenMap ((smallProduct body).originalArgument change nativeArgument))

/-- Keep the original compiler's body predicate and pull it along the exact external input. -/
def retainedCutWitness : CodeWitness (erase.thenMap (retainedCutCode domain body change nativeArgument).name) :=
  let atInput := bodyWitness.reindex (retainedArgument over domain body bodyWitness value selected argument)
  ⟨atInput.context, atInput.code, atInput.predicate,
    atInput.over.trans (congrArg (fun map => map.thenMap body.name) readsArgument)⟩

variable (readsFunction : (retainedFunction over domain body bodyWitness value selected).thenMap
      (SignatureLexical.decodedMap over (sourceCode domain body).name).value =
    (erase.thenMap nativeFunction.term.name).thenMap (SignatureLexical.decodedMap change (sourceCode domain body).name).value)

private abbrev retainedCutDomain := Reading.coreDomain (retainedCutCode domain body change nativeArgument)
  (retainedCutWitness over domain body bodyWitness value selected argument erase change nativeArgument readsArgument)
  (retainedCutMember domain body change nativeFunction nativeArgument)

include readsFunction

/-- The retained body and the actual native result read the same complete decoded cube. -/
theorem retained_native_universal :
    (retainedOrdinary over domain body bodyWitness value selected argument).thenMap (Russell.decoded.reindexFamilyMap body.name).value =
      (retainedCutDomain over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument).universal := by
  let product := smallProduct (domain := domain) body
  let pulled := product.reindex change
  let authored := retainedCutMember domain body change nativeFunction nativeArgument
  let code := retainedCutCode domain body change nativeArgument
  let atArgument := nativeArgument.term.name
  let projection := (product.domain.family.reindexFamilyMap change).value
  let projector := (SignatureLexical.decodedMap atArgument pulled.body.name).value
  calc
    _ = erase.thenMap ((authored.term.name.thenMap projector).thenMap
          ((SignatureLexical.decodedMap projection body.name).value.thenMap (Russell.decoded.reindexFamilyMap body.name).value)) :=
        congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap body.name).value)
          (retainedOrdinary_matches_applyAlong over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument
            readsFunction readsArgument)
    _ = erase.thenMap (authored.term.name.thenMap
          (projector.thenMap (Russell.decoded.reindexFamilyMap pulled.body.name).value)) :=
        congrArg (fun map => erase.thenMap ((authored.term.name.thenMap projector).thenMap map))
          (realizedMember_universal projection body.name)
    _ = erase.thenMap (authored.term.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) :=
        congrArg (fun map => erase.thenMap (authored.term.name.thenMap map))
          (realizedMember_universal atArgument pulled.body.name)
    _ = _ :=
        (congrArg (fun map => erase.thenMap (authored.term.name.thenMap map))
          (realizedMember_universal (Map.identityMap current.total) code.name)).symm

private theorem retained_cut_code :
    applicationCode over domain body bodyWitness (retainedFunction over domain body bodyWitness value selected) argument =
      (retainedCutDomain over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument).codeAt := by
  let native := retainedCutDomain over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument
  let atArgument := retainedArgument over domain body bodyWitness value selected argument
  have fits : native.universal.thenMap Russell.decoded.projection = atArgument.thenMap (bodyCode over domain body) :=
    native.universal_over.trans (congrArg (fun map => map.thenMap body.name) readsArgument).symm
  exact (retained_application_code over domain body bodyWitness value selected argument).trans
    ((apply_congr bodyWitness (first := atArgument) (next := atArgument) rfl
      (retained_native_universal over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument readsFunction)
      _ fits).trans (Map.equal_of_apply_eq fun _ => rfl))

/-- Package actual native fallback elaboration together with the displayed application of the original witness. -/
def applyRetainedAlong {host : Host.{u}} {source : RawTerm}
    (checked : RawTerm.elaborate host current source = some (.core (.member (retainedCutCode domain body change nativeArgument).name
      (retainedCutMember domain body change nativeFunction nativeArgument)))) : Reading host erase source :=
  let native := retainedCutDomain over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument
  let result : MemberAt native.codeAt :=
    retained_cut_code over domain body bodyWitness value selected argument erase change nativeFunction nativeArgument readsArgument readsFunction ▸
      applyRetained over domain body bodyWitness value selected argument
  Reading.ofCoreSection (retainedCutCode domain body change nativeArgument)
    (retainedCutWitness over domain body bodyWitness value selected argument erase change nativeArgument readsArgument)
    (retainedCutMember domain body change nativeFunction nativeArgument) checked result.term.name
    (Map.equal_of_apply_eq result.atParameter)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SignatureExternalProducts.Product

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)

universe u

/-- The canonical current argument projects to the actual original argument. -/
theorem originalArgument_of_pull {X Y : Context.{u}} (product : Product X) (change : Map Y X)
    (argument : Argument product.domain) :
    product.originalArgument change (pullArgument change argument) = change.thenMap argument.term.name :=
  pulledArgument_over change argument

end NatCubical.Glue.Sections.SignatureExternalProducts.Product

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax.ExternalTheory

open SignatureIdentityCompiler (Context)
open SignatureExternalProducts (Argument)

universe u

private theorem cast_argument_at {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (equal : first = next)
    (argument : Argument first) {d : Nat} (point : A.At d) :
    (show Argument next from equal ▸ argument).term.name.apply point =
      cast (congrArg (fun family => family.family.total.At d) equal) (argument.term.name.apply point) := by
  cases equal
  rfl

private theorem project_twice {Z X Y : Context.{u}} (domain : Fibrant.{u+1,u} Z)
    (origin : Map X Z) (change : Map Y X)
    (equal : domain.reindex (change.thenMap origin) = (domain.reindex origin).reindex change)
    {d : Nat} (point : (domain.reindex (change.thenMap origin)).family.total.At d) :
    (domain.family.reindexFamilyMap origin).value.apply
      (((domain.reindex origin).family.reindexFamilyMap change).value.apply
        (cast (congrArg (fun family => family.family.total.At d) equal) point)) =
      (domain.family.reindexFamilyMap (change.thenMap origin)).value.apply point := by
  rfl

/-- Transport the actual external argument across the domain alignment used by the native origin check. -/
theorem pulledArgument_to_origin {Z X Y : Context.{u}} (domain : Fibrant.{u+1,u} Z)
    (origin : Map X Z) (change : Map Y X) (currentParameters : Map Y Z)
    (square : currentParameters = change.thenMap origin)
    (equal : domain.reindex currentParameters = (domain.reindex origin).reindex change)
    (argument : Argument domain) :
    ((show Argument ((domain.reindex origin).reindex change) from equal ▸ pullArgument currentParameters argument).term.name).thenMap
      ((domain.reindex origin).family.reindexFamilyMap change).value =
      change.thenMap (pullArgument origin argument).term.name := by
  subst currentParameters
  apply Map.equal_of_apply_eq
  intro d point
  let direct := pullArgument (change.thenMap origin) argument
  let current : Argument ((domain.reindex origin).reindex change) := equal ▸ direct
  let old := pullArgument origin argument
  let projection := ((domain.reindex origin).family.reindexFamilyMap change).value
  apply (domain.family.reindexLift origin).ext
  · exact (((domain.reindex origin).family.reindexFamilyMap change).over (current.term.name.apply point)).trans
      ((congrArg change.apply (current.over point)).trans (old.over (change.apply point)).symm)
  · exact (congrArg (fun member => (domain.family.reindexFamilyMap origin).value.apply (projection.apply member))
      (cast_argument_at equal direct point)).trans ((project_twice domain origin change equal (direct.term.name.apply point)).trans
      ((congrArg (fun map => map.apply point) (pulledArgument_over (change.thenMap origin) argument)).trans
        (congrArg (fun map => map.apply (change.apply point)) (pulledArgument_over origin argument)).symm))

end NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax.ExternalTheory
