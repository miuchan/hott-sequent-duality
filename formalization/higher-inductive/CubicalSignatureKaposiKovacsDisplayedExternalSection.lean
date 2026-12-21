import CubicalSignatureKaposiKovacsDisplayedExternal
import CubicalSmallDisplayedPaths

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal.Evaluation

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureExternalProducts (Argument)
open SignatureLargeFormations (Formed)

universe u v w

noncomputable section

variable {scope : Scope.{u}} {domain : Fibrant.{u+1,u} scope.base}
  {P : Context.{u}} {over : Map P scope.total}
  {body : Formed (scope.underExternal domain).total}
  (evaluation : Evaluation (domain := domain) over body)
  (predicate : Fibrant.{u+1,u} (BodySite (domain := domain) over body))

/-- In rule (7) the displayed predicate again has small fibres. The
ordinary dependent product supplies composition via its small presentation. -/
def smallDisplay : Fibrant.{u+1,u} P :=
  SmallDisplayedProducts.fibrant (arguments scope domain over) (evaluation.displayedBody predicate)

def smallDisplayCode : Map P russellUniverse.{u} :=
  (evaluation.smallDisplay predicate).classify

theorem small_display_decodes :
    Russell.decodeFibrant (evaluation.smallDisplayCode predicate) = evaluation.smallDisplay predicate :=
  Russell.decodeFibrant_classify _

def encodeDisplay : Map (evaluation.smallDisplay predicate).family.total
    (evaluation.displayProduct predicate).family.total :=
  SmallDisplayedProducts.encodeMap (arguments scope domain over).family (evaluation.displayedBody predicate).family

def smallApplicationBase (argument : Argument domain) : Map P (BodySite (domain := domain) over body) :=
  (localArgument scope domain over argument).term.name.thenMap evaluation.site

/-- The map inducing application on coherence paths. It evaluates the
actual small displayed product element at the unmodified external argument. -/
def smallApplyValue (argument : Argument domain) :
    Map (evaluation.smallDisplay predicate).family.total predicate.family.total := by
  let argumentName := (localArgument scope domain over argument).term.name
  have fits {d : Nat} (point : P.At d) := (localArgument scope domain over argument).over point
  let toBody : Map (evaluation.displayProduct predicate).family.total (evaluation.displayedBody predicate).family.total :=
    ⟨fun function => DependentProduct.evaluate function (argumentName.apply function.1) (fits function.1),
      fun function sub => by
        have atRestricted := ((arguments scope domain over).family.projection.natural
          (argumentName.apply function.1) sub).symm.trans
          (congrArg (fun point => P.restrict point sub) (fits function.1))
        exact (DependentProduct.evaluate_natural function (argumentName.apply function.1)
          (fits function.1) sub atRestricted).trans
          (DependentProduct.evaluate_eq rfl (argumentName.natural function.1 sub) atRestricted (fits _))⟩
  exact (evaluation.encodeDisplay predicate).thenMap
    (toBody.thenMap (predicate.family.reindexFamilyMap evaluation.site).value)

theorem small_apply_value_at (argument : Argument domain) :
    (evaluation.smallApplyValue predicate argument).thenMap predicate.family.projection =
      (evaluation.smallDisplay predicate).family.projection.thenMap (evaluation.smallApplicationBase argument) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg evaluation.site.apply (DependentProduct.evaluate_at (evaluation.encodeDisplay predicate |>.apply point)
      ((localArgument scope domain over argument).term.name.apply point.1) ((localArgument scope domain over argument).over point.1))

/-- A section of the small body, read in the actual external extension,
abstracts to the canonical first endpoint of the small-product section. -/
def abstractSmallSection
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site) :
    Map P (evaluation.smallDisplay predicate).family.total :=
  let readBody := liftMap (predicate.family.reindexLift evaluation.site)
    (Map.identityMap _) (evaluation.site.thenMap selected) (fun point => projects (evaluation.site.apply point))
  SmallDisplayedProducts.abstract (arguments scope domain over).family (evaluation.displayedBody predicate).family
    readBody (fun _ => rfl)

theorem abstract_small_section_at
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site) :
    (evaluation.abstractSmallSection predicate selected projects).thenMap (evaluation.smallDisplay predicate).family.projection
      = Map.identityMap P :=
  Map.equal_of_apply_eq fun _ => rfl

theorem small_apply_abstract
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site)
    (argument : Argument domain) :
    (evaluation.abstractSmallSection predicate selected projects).thenMap (evaluation.smallApplyValue predicate argument) =
      (evaluation.smallApplicationBase argument).thenMap selected := by
  apply Map.equal_of_apply_eq
  intro d parameter
  let readBody := liftMap (predicate.family.reindexLift evaluation.site)
    (Map.identityMap _) (evaluation.site.thenMap selected) (fun point => projects (evaluation.site.apply point))
  let argumentValue := (localArgument scope domain over argument).term.name.apply parameter
  let ordinary := DependentProduct.abstract (a := (arguments scope domain over).family.projection)
    (b := (evaluation.displayedBody predicate).family.projection) readBody (fun _ => rfl)
  let retainBody := (predicate.family.reindexFamilyMap evaluation.site).value
  change retainBody.apply (DependentProduct.evaluate
    ((SmallDisplayedProducts.encodeMap (arguments scope domain over).family (evaluation.displayedBody predicate).family).apply
      ((SmallDisplayedProducts.decodeMap (arguments scope domain over).family (evaluation.displayedBody predicate).family).apply
        (ordinary.apply parameter))) argumentValue ((localArgument scope domain over argument).over parameter)) =
      selected.apply (evaluation.site.apply argumentValue)
  have recovers := SmallDisplayedProducts.encodeMap_decodeMap (arguments scope domain over).family
    (evaluation.displayedBody predicate).family (ordinary.apply parameter)
  have application := DependentProduct.evaluate_eq recovers (rfl : argumentValue = argumentValue)
    ((localArgument scope domain over argument).over parameter) ((localArgument scope domain over argument).over parameter)
  exact (congrArg retainBody.apply application).trans
    ((predicate.family.reindexLift evaluation.site).lift_value argumentValue _ (projects (evaluation.site.apply argumentValue)))

/-- For rule (7), the coherence is a path between the canonical
section abstracted from the body and the selected displayed function. -/
def smallSectionLine
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site)
    (function : Map P (evaluation.smallDisplay predicate).family.total)
    (function_at : ∀ {d} (point : P.At d), (function.apply point).1 = point) :
    PathLine P (evaluation.smallDisplay predicate).family.projection :=
  PathLine.homogeneous
    (fun side => if side then function else evaluation.abstractSmallSection predicate selected projects)
    (by
      intro d side point
      cases side
      · rfl
      · exact function_at point)

def smallSectionFamily
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site)
    (function : Map P (evaluation.smallDisplay predicate).family.total)
    (function_at : ∀ {d} (point : P.At d), (function.apply point).1 = point) :
    Fibrant.{u+1,u} P :=
  SmallDisplayedPaths.fibrant (evaluation.smallDisplay predicate)
    (evaluation.smallSectionLine predicate selected projects function function_at)

variable {T R : Presheaf.{w}}

def applySmallLine (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection) :
    PathLine T predicate.family.projection where
  line point := (evaluation.smallApplicationBase argument).apply (original.line point)
  natural point sub :=
    ((evaluation.smallApplicationBase argument).natural (original.line point) sub.lift).trans
      (congrArg (evaluation.smallApplicationBase argument).apply (original.natural point sub))
  endpoint side := (original.endpoint side).thenMap (evaluation.smallApplyValue predicate argument)
  endpoint_at side point :=
    (congrArg (fun map => map.apply ((original.endpoint side).apply point))
      (evaluation.small_apply_value_at predicate argument)).trans
      ((congrArg (evaluation.smallApplicationBase argument).apply (original.endpoint_at side point)).trans
        ((evaluation.smallApplicationBase argument).natural (original.line point) (CubeSub.close side)).symm)

/-- The section application acts on the complete supplied cube. -/
def applySmallMember (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection)
    {d : Nat} {point : T.At d} (member : original.Member point) :
    (evaluation.applySmallLine predicate argument original).Member point where
  value := (evaluation.smallApplyValue predicate argument).apply member.value
  atLine := (congrArg (fun map => map.apply member.value) (evaluation.small_apply_value_at predicate argument)).trans
    (congrArg (evaluation.smallApplicationBase argument).apply member.atLine)
  endpoint side := ((evaluation.smallApplyValue predicate argument).natural member.value (CubeSub.close side)).trans
    (congrArg (evaluation.smallApplyValue predicate argument).apply (member.endpoint side))

def applySmallProof (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection) :
    Map original.displayed.total (evaluation.applySmallLine predicate argument original).displayed.total where
  apply point := ⟨point.1, evaluation.applySmallMember predicate argument original point.2⟩
  natural point sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    ((evaluation.smallApplyValue predicate argument).natural point.2.value sub.lift))

theorem apply_small_specialization (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection)
    {d : Nat} {point : T.At d} (member : original.Member point) (position : Dimension d) :
    (evaluation.applySmallMember predicate argument original member).evaluate position =
      (evaluation.smallApplyValue predicate argument).apply (member.evaluate position) :=
  (evaluation.smallApplyValue predicate argument).natural member.value (FibreAxes.specialize position)

theorem apply_small_signed_face (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection)
    {d : Nat} {point : T.At d} (member : original.Member point) (side : Bool) :
    predicate.family.total.restrict (evaluation.applySmallMember predicate argument original member).value (CubeSub.close side) =
      (evaluation.smallApplyValue predicate argument).apply ((original.endpoint side).apply point) :=
  (evaluation.applySmallMember predicate argument original member).endpoint side

theorem small_section_axis (argument : Argument domain)
    (endpoints : Bool → Map P (evaluation.smallDisplay predicate).family.total)
    (projects : ∀ {d} (side : Bool) (point : P.At d),
      (evaluation.smallDisplay predicate).family.projection.apply ((endpoints side).apply point) = point)
    {d : Nat} (point : P.At d) :
    (evaluation.applySmallLine predicate argument (PathLine.homogeneous endpoints projects)).line point =
      (BodySite (domain := domain) over body).restrict ((evaluation.smallApplicationBase argument).apply point) CubeSub.weaken :=
  ((evaluation.smallApplicationBase argument).natural point CubeSub.weaken).symm

/-- The checked small section maps to a checked small coherence of the
actual applied body, with the original small cube recovered by encoding. -/
def applySmallSection (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection) :
    Map (SmallDisplayedPaths.fibrant (evaluation.smallDisplay predicate) original).family.total
      (SmallDisplayedPaths.fibrant predicate (evaluation.applySmallLine predicate argument original)).family.total :=
  (SmallDisplayedPaths.encodeMap (evaluation.smallDisplay predicate) original).thenMap
    ((evaluation.applySmallProof predicate argument original).thenMap
      (SmallDisplayedPaths.decodeMap predicate (evaluation.applySmallLine predicate argument original)))

theorem apply_small_section_cube (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection) {d : Nat}
    (point : (SmallDisplayedPaths.fibrant (evaluation.smallDisplay predicate) original).family.total.At d) :
    ((evaluation.applySmallSection predicate argument original).apply point).2.encode.value =
      (evaluation.smallApplyValue predicate argument).apply point.2.encode.value :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode
    (evaluation.applySmallMember predicate argument original point.2.encode))

theorem small_section_first (argument : Argument domain)
    (selected : Map (BodySite (domain := domain) over body) predicate.family.total)
    (projects : ∀ {d} (site : (BodySite (domain := domain) over body).At d),
      predicate.family.projection.apply (selected.apply site) = site)
    (function : Map P (evaluation.smallDisplay predicate).family.total)
    (function_at : ∀ {d} (point : P.At d), (function.apply point).1 = point) :
    (evaluation.applySmallLine predicate argument
      (evaluation.smallSectionLine predicate selected projects function function_at)).endpoint false =
      (evaluation.smallApplicationBase argument).thenMap selected :=
  evaluation.small_apply_abstract predicate selected projects argument

section PathBaseChange

def pullLine {A B : Context.{u}} {projection : Map A B}
    (original : PathLine T projection) (change : Map R T) : PathLine R projection where
  line point := original.line (change.apply point)
  natural point sub := (original.natural (change.apply point) sub).trans (congrArg original.line (change.natural point sub))
  endpoint side := change.thenMap (original.endpoint side)
  endpoint_at side point := original.endpoint_at side (change.apply point)

def pullLineMap {A B : Context.{u}} {projection : Map A B}
    (original : PathLine T projection) (change : Map R T) :
    Map (pullLine original change).displayed.total original.displayed.total where
  apply point := ⟨change.apply point.1, ⟨point.2.value, point.2.atLine, point.2.endpoint⟩⟩
  natural point sub := Sigma.ext (change.natural point.1 sub) (PathLine.Member.heq_value (change.natural point.1 sub) rfl)

theorem apply_small_proof_change (argument : Argument domain)
    (original : PathLine T (evaluation.smallDisplay predicate).family.projection) (change : Map R T) :
    (pullLineMap original change).thenMap (evaluation.applySmallProof predicate argument original) =
      (evaluation.applySmallProof predicate argument (pullLine original change)).thenMap
        (pullLineMap (evaluation.applySmallLine predicate argument original) change) :=
  Map.equal_of_apply_eq fun _ => rfl

end PathBaseChange

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternal.Evaluation
