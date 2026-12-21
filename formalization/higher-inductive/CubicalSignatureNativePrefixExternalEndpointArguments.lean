import CubicalSignatureNativePrefixPiEndpoints
import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureNativePrefixCodeLineEndpointSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalEndpointArguments

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (atModel bind newParameter)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixPiEndpoints (Cartesian)
open SignatureNativePrefixSigmaEndpoints (Over)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedExternal (arguments retain external_square)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}}

/-- The native external argument geometry depends only on the caller
arity and its actual map to the external profile. -/
structure Frame (P : Paths carrier) (scope : Scope.{u}) where
  input : Shape P
  parameter : Morphism input (external P scope.base)

def Frame.ofSite (site : Site P scope) : Frame P scope := ⟨site.input, site.parameter⟩

instance : Coe (Site P scope) (Frame P scope) := ⟨Frame.ofSite⟩

namespace Native

variable (site : Frame P scope) (domain : Fibrant.{u+1,u} scope.base)

def fixed {K : Context.{u}} (family : Fibrant.{u+1,u} K) : Endpoint (external P K) where
  family _ := family
  change _ := FamilyMap.identityFamily family.family.projection
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The lower argument diagram is the specified fixed external display
    evaluated at the actual lexical profile. -/
abbrev lower : Endpoint site.input :=
  SignatureNativePrefixCodeLineEndpointSubstitution.reindex (fixed domain) site.parameter

private abbrev includeAt (X : C.Obj) := (domain.family.reindexFamilyMap (site.parameter.map X)).value
private abbrev liftAt (X : C.Obj) := domain.family.reindexLift (site.parameter.map X)

private theorem lower_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((lower site domain).change f).value.thenMap (includeAt site domain Y) = includeAt site domain X :=
  SignatureNativePrefixCodeLineEndpointSubstitution.change_reads (fixed domain) site.parameter f

section Lower

variable {X Y : C.Obj} (f : C.Hom X Y)

private theorem backwardsFits {d : Nat} {parameter : (site.input.space X).At d}
    (value : ((lower site domain).family Y).family.total.At d)
    (within : ((lower site domain).family Y).family.projection.apply value = (site.input.change f).apply parameter) :
    domain.family.projection.apply ((includeAt site domain Y).apply value) = (site.parameter.map X).apply parameter :=
  (congrArg (site.parameter.map Y).apply within).trans
    (congrArg (fun map => map.apply parameter) (site.parameter.natural f)).symm

/-- The contravariant argument lift keeps the actual external member. -/
def cartesian : ((lower site domain).change f).Lift where
  lift parameter value within :=
    (liftAt site domain X).lift parameter ((includeAt site domain Y).apply value) (backwardsFits site domain f value within)
  lift_parameter _ _ _ := (liftAt site domain X).lift_parameter _ _ _
  lift_value parameter value within := by
    let chosen := (liftAt site domain X).lift parameter ((includeAt site domain Y).apply value)
      (backwardsFits site domain f value within)
    apply (liftAt site domain Y).ext
    · exact (((lower site domain).change f).over chosen).trans
        ((congrArg (site.input.change f).apply ((liftAt site domain X).lift_parameter _ _ _)).trans within.symm)
    · exact (congrArg (fun map => map.apply chosen) (lower_reads site domain f)).trans
        ((liftAt site domain X).lift_value _ _ _)
  ext := by
    intro d first second parameter value
    apply (liftAt site domain X).ext parameter
    exact (congrArg (fun map => map.apply first) (lower_reads site domain f)).symm.trans
      ((congrArg (includeAt site domain Y).apply value).trans
        (congrArg (fun map => map.apply second) (lower_reads site domain f)))

end Lower

def openedFrame : Frame P (scope.underExternal domain) :=
  ⟨bind site.parameter domain, newParameter site.parameter domain⟩

/-- Evaluate the relative argument total in the literal opened arity. -/
abbrev readOpened (X : C.Obj) :
    Map ((lower site domain).family X).family.total ((openedFrame site domain).input.space X) :=
  (atModel site.parameter domain X).backward

theorem readOpened_natural {X Y : C.Obj} (f : C.Hom X Y) :
    (readOpened site domain X).thenMap ((openedFrame site domain).input.change f) =
      ((lower site domain).change f).value.thenMap (readOpened site domain Y) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (((lower site domain).change f).over point).symm
    (congrArg (fun map => map.apply point) (lower_reads site domain f)).symm)

section Upper

variable (body : Endpoint (openedFrame site domain).input)

private abbrev upperFamily (X : C.Obj) := (body.family X).reindex (readOpened site domain X)
private abbrev bodyRead (X : C.Obj) := (body.family X).family.reindexFamilyMap (readOpened site domain X)
private abbrev bodyLift (X : C.Obj) := (body.family X).family.reindexLift (readOpened site domain X)

variable {X Y : C.Obj} (f : C.Hom X Y)

private theorem upperFits {d : Nat} (point : (upperFamily site domain body X).family.total.At d) :
    (body.family Y).family.projection.apply ((body.change f).value.apply ((bodyRead site domain body X).value.apply point)) =
      (readOpened site domain Y).apply (((lower site domain).change f).value.apply point.1) :=
  ((body.change f).over _).trans (congrArg (fun map => map.apply point.1) (readOpened_natural site domain f))

private def upperMove :
    FamilyMap (upperFamily site domain body X).family.projection (upperFamily site domain body Y).family.projection
      ((lower site domain).change f).value :=
  ⟨liftMap (bodyLift site domain body Y)
      ((upperFamily site domain body X).family.projection.thenMap ((lower site domain).change f).value)
      ((bodyRead site domain body X).value.thenMap (body.change f).value) (upperFits site domain body f),
    fun point => (bodyLift site domain body Y).lift_parameter _ _ (upperFits site domain body f point)⟩

private theorem upper_move_reads :
    (upperMove site domain body f).value.thenMap (bodyRead site domain body Y).value =
      (bodyRead site domain body X).value.thenMap (body.change f).value :=
  Map.equal_of_apply_eq fun point => (bodyLift site domain body Y).lift_value _ _ (upperFits site domain body f point)

/-- Transport the real recursive body diagram to the relative external
    argument display before forming a small product. -/
def upper : Over (lower site domain) where
  family := upperFamily site domain body
  change f := upperMove site domain body f
  map_id X := by
    apply Map.equal_of_apply_eq
    intro d point
    apply (bodyLift site domain body X).ext
    · exact ((upperMove site domain body (C.id X)).over point).trans
        (congrArg (fun map => map.apply point.1) ((lower site domain).map_id X))
    · exact (congrArg (fun map => map.apply point) (upper_move_reads site domain body (C.id X))).trans
        (congrArg (fun map => map.apply ((bodyRead site domain body X).value.apply point)) (body.map_id X))
  map_comp {X Y Z} f g := by
    apply Map.equal_of_apply_eq
    intro d point
    let middle := (upperMove site domain body f).value.apply point
    apply (bodyLift site domain body Z).ext
    · exact ((upperMove site domain body (C.thenDo f g)).over point).trans
        ((congrArg (fun map => map.apply point.1) ((lower site domain).map_comp f g)).trans
          ((((upperMove site domain body g).over middle)).trans
            (congrArg ((lower site domain).change g).value.apply ((upperMove site domain body f).over point))).symm)
    · exact (congrArg (fun map => map.apply point) (upper_move_reads site domain body (C.thenDo f g))).trans
        ((congrArg (fun map => map.apply ((bodyRead site domain body X).value.apply point)) (body.map_comp f g)).trans
          (((congrArg (fun map => map.apply middle) (upper_move_reads site domain body g))).trans
            (congrArg (body.change g).value.apply
              (congrArg (fun map => map.apply point) (upper_move_reads site domain body f)))).symm)

theorem upper_reads :
    ((upper site domain body).change f).value.thenMap (bodyRead site domain body Y).value =
      (bodyRead site domain body X).value.thenMap (body.change f).value :=
  upper_move_reads site domain body f

end Upper

end Native

export Native (fixed)

section Lexical

variable (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)

abbrev opened := site.externalBinder domain

abbrev lower := Native.lower (Frame.ofSite site) domain

abbrev cartesian {X Y : C.Obj} (f : C.Hom X Y) := Native.cartesian (Frame.ofSite site) domain f

abbrev readOpened (X : C.Obj) := Native.readOpened (Frame.ofSite site) domain X

abbrev readOpened_natural {X Y : C.Obj} (f : C.Hom X Y) := Native.readOpened_natural (Frame.ofSite site) domain f

abbrev upper (body : Endpoint (opened site domain).input) := Native.upper (Frame.ofSite site) domain body

abbrev upper_reads (body : Endpoint (opened site domain).input) {X Y : C.Obj} (f : C.Hom X Y) :=
  Native.upper_reads (Frame.ofSite site) domain body f

theorem arguments_exact (X : C.Obj) :
    arguments scope domain (site.chart X) = (lower site domain).family X :=
  (domain.reindex_compose scope.parameters (site.chart X)).trans (congrArg domain.reindex (site.over X))

private theorem cast_parameter {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat}
    (point : G.family.total.At d) :
    ((readSame same).apply point).1 = point.1 := by
  cases same
  rfl

private theorem cast_payload {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) {d : Nat}
    (point : G.family.total.At d) :
    HEq ((readSame same).apply point).2 point.2 := by
  cases same
  rfl

/-- The two ways of entering the independently opened native scope give
    exactly the same argument, including the original external slot. -/
theorem lexical_reads (X : C.Obj) :
    (readOpened site domain X).thenMap ((opened site domain).chart X) =
      (readSame (arguments_exact site domain X)).thenMap (retain scope domain (site.chart X)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let earlier := (readSame (arguments_exact site domain X)).apply point
  let lexical := ((opened site domain).chart X).apply ((readOpened site domain X).apply point)
  let expected := (retain scope domain (site.chart X)).value.apply earlier
  apply (domain.family.reindexLift scope.parameters).ext
  · exact (congrArg (fun map => map.apply ((readOpened site domain X).apply point))
      (site.external_chart_old domain X)).trans
      (congrArg (site.chart X).apply (cast_parameter (arguments_exact site domain X) point)).symm
  · have observed : (scope.underExternal domain).parameters.apply lexical =
      (domain.family.reindexFamilyMap (site.parameter.map X)).value.apply point :=
      congrArg (fun map => map.apply ((readOpened site domain X).apply point)) ((opened site domain).over X)
    have matchingBase : scope.parameters.apply ((site.chart X).apply earlier.1) = (site.parameter.map X).apply point.1 :=
      (congrArg (fun map => map.apply earlier.1) (site.over X)).trans
        (congrArg (site.parameter.map X).apply (cast_parameter (arguments_exact site domain X) point))
    have aligned : (scope.underExternal domain).parameters.apply expected = (domain.family.reindexFamilyMap (site.parameter.map X)).value.apply point :=
      Sigma.ext matchingBase (cast_payload (arguments_exact site domain X) point)
    exact observed.trans aligned.symm

section Ambient

variable {X : C.Obj} {T : Context.{u}} (atSite : Map T (site.input.space X))
  {erase : Map T scope.total} (through : atSite.thenMap (site.chart X) = erase)

private abbrev externalValue := (retain scope domain erase).value.thenMap (scope.underExternal domain).parameters

include through in
private theorem externalValue_fits {d : Nat} (point : (arguments scope domain erase).family.total.At d) :
    domain.family.projection.apply ((externalValue (scope := scope) domain (erase := erase)).apply point) =
      (site.parameter.map X).apply (atSite.apply point.1) :=
  (congrArg (fun map => map.apply ((retain scope domain erase).value.apply point)) (external_square scope domain)).trans
    ((congrArg scope.parameters.apply ((retain scope domain erase).over point)).trans
      ((congrArg scope.parameters.apply (congrArg (fun map => map.apply point.1) through).symm).trans
        (congrArg (fun map => map.apply (atSite.apply point.1)) (site.over X))))

/-- The actual external reader's ambient arguments map into the
    interpreted opened arity at the same model and set of probes. -/
def openedChart :
    Map (arguments scope domain erase).family.total ((opened site domain).input.space X) where
  apply point := ⟨(atSite.apply point.1, (externalValue (scope := scope) domain (erase := erase)).apply point),
    externalValue_fits site domain atSite through point⟩
  natural point sub := Subtype.ext (Prod.ext (atSite.natural point.1 sub)
    ((externalValue (scope := scope) domain (erase := erase)).natural point sub))

theorem openedChart_lexical :
    (openedChart site domain atSite through).thenMap ((opened site domain).chart X) = (retain scope domain erase).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let argument := (openedChart site domain atSite through).apply point
  apply (domain.family.reindexLift scope.parameters).ext
  · exact (congrArg (fun map => map.apply argument) (site.external_chart_old domain X)).trans
      ((congrArg (fun map => map.apply point.1) through).trans ((retain scope domain erase).over point).symm)
  · exact congrArg (fun map => map.apply argument) ((opened site domain).over X)

end Ambient
end Lexical
end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalEndpointArguments
