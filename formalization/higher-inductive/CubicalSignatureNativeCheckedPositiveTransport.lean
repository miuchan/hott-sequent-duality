import CubicalSignatureNativeCheckedOpeningCartesian

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPositiveTransport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism projection)
open SignatureNativePrefixIdentityInputs (identityArity parameter read write)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint ends typed)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (RawType)
open SignatureNativePrefixExpressions (totals)
open SignatureNativeCheckedOpeningCartesian (Requirements opening)
open SignatureNativeCheckedOpeningCartesian (Cartesian ofArityLift positiveBinder)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Geometry

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {S E I : Shape P} {X Y : C.Obj} (f : C.Hom X Y)
  (over : Morphism E I) (index : Morphism S I) (endpoint : Bool → Morphism S E)
  (cart : Cartesian f over)
  (indexed : ∀ side, ((endpoint side).map X).thenMap (over.map X) = index.map X)

private abbrev carrierX := E.space X
private abbrev carrierY := E.space Y
private abbrev indexX := I.space X
private abbrev indexY := I.space Y

variable {d : Nat} (site : (S.space X).At d)
  (upper : ((identityArity over index endpoint).space Y).At d)
  (fits : (read over index endpoint upper).parameter = (S.change f).apply site)

private abbrev namedIndex :=
  (indexX (I := I) (X := X)).restrict ((index.map X).apply site) CubeSub.weaken

include fits in
private theorem upper_over :
    (over.map Y).apply (read over index endpoint upper).line = (I.change f).apply (namedIndex index site) :=
  (read over index endpoint upper).projects.trans
    ((congrArg (fun base => (indexY (I := I) (Y := Y)).restrict base CubeSub.weaken)
      ((congrArg (index.map Y).apply fits).trans
        (congrArg (fun map => map.apply site) (index.natural f)).symm)).trans
          ((I.change f).natural ((index.map X).apply site) CubeSub.weaken))

private abbrev request : ((over.map Y).pullback (I.change f)).At (d+1) :=
  ⟨(namedIndex index site, (read over index endpoint upper).line), upper_over f over index endpoint site upper fits⟩

private abbrev whole :=
  cart.unpack.apply (request f over index endpoint site upper fits)

private theorem whole_over :
    (over.map X).apply (whole f over index endpoint cart site upper fits) = namedIndex index site :=
  congrArg (fun map => map.apply (request f over index endpoint site upper fits)) cart.unpack_left

private theorem whole_reads :
    (E.change f).apply (whole f over index endpoint cart site upper fits) = (read over index endpoint upper).line :=
  congrArg (fun map => map.apply (request f over index endpoint site upper fits)) cart.unpack_right

include indexed in
private theorem whole_end (side : Bool) :
    (carrierX (E := E) (X := X)).restrict (whole f over index endpoint cart site upper fits) (CubeSub.close side) =
      ((endpoint side).map X).apply site := by
  apply cart.ext_at
  · exact ((over.map X).natural (whole f over index endpoint cart site upper fits) (CubeSub.close side)).symm.trans
      ((congrArg (fun base => (indexX (I := I) (X := X)).restrict base (CubeSub.close side))
        (whole_over f over index endpoint cart site upper fits)).trans
          ((restrict_weaken_close (indexX (I := I) (X := X)) ((index.map X).apply site) side).trans
            (congrArg (fun map => map.apply site) (indexed side)).symm))
  · exact ((E.change f).natural (whole f over index endpoint cart site upper fits) (CubeSub.close side)).symm.trans
      ((congrArg (fun line => (carrierY (E := E) (Y := Y)).restrict line (CubeSub.close side))
        (whole_reads f over index endpoint cart site upper fits)).trans
          (((read over index endpoint upper).endpoint side).trans
            ((congrArg ((endpoint side).map Y).apply fits).trans
              (congrArg (fun map => map.apply site) ((endpoint side).natural f)).symm)))

/-- The whole identity argument transports uniquely along a Cartesian
    carrier. The lift is taken in degree d+1; its signed values are
    forced by uniqueness in degree d and the actual endpoint readings. -/
def relativeCartesian : Cartesian f (parameter over index endpoint) :=
  ofArityLift f (parameter over index endpoint) {
    lift site upper fits := write over index endpoint
      ⟨site, whole f over index endpoint cart site upper fits,
        whole_end f over index endpoint cart indexed site upper fits,
        whole_over f over index endpoint cart site upper fits⟩
    lift_parameter _ _ _ := rfl
    lift_value site upper fits := Subtype.ext (Prod.ext fits.symm
      (whole_reads f over index endpoint cart site upper fits))
    ext := by
      intro d first next sameIndex sameValue
      apply Subtype.ext
      refine Prod.ext sameIndex ?_
      apply cart.ext_at
      · exact (read over index endpoint first).projects.trans
          ((congrArg (fun value => (I.space X).restrict ((index.map X).apply value) CubeSub.weaken) sameIndex).trans
            (read over index endpoint next).projects.symm)
      · exact congrArg (fun value => value.val.2) sameValue }

end Geometry

section Checked

variable {B : Context.{u}} {P : Prefix B} {X Y : P.models.Obj} (f : P.models.Hom X Y)
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written left right : RawTerm}
  (source : CodeRead host site written) (first : Endpoint source left) (last : Endpoint source right)

/-- The checked native relative positive binder now needs only the same
    carrier Cartesian square as an ordinary positive fibre binder. -/
def relativeBinder (cart : Cartesian f (projection P.paths)) :
    Cartesian f (Positive.prior (.relative source first last)) :=
  relativeCartesian f (projection P.paths) source.index (ends source first last) cart (typed source first last X)

/-- The ordinary positive binder cannot be Cartesian if two distinct
    native arguments in the reached fibre are identified by its actual
    strict model arrow. The witness uses the literal checked input chart. -/
theorem fibre_collision {d : Nat} (probe : (site.input.space X).At d)
    (one next : ((totals P.paths).space X).At d)
    (oneAt : (P.carrier.obj X).projection.value.apply one = (source.index.map X).apply probe)
    (nextAt : (P.carrier.obj X).projection.value.apply next = (source.index.map X).apply probe)
    (same : ((totals P.paths).change f).apply one = ((totals P.paths).change f).apply next)
    (different : one ≠ next) :
    ¬ Nonempty (Cartesian f (Positive.prior (.fibre source))) := by
  rintro ⟨cart⟩
  let first : (site.selectedInput source.index |>.space X).At d := ⟨(probe, one), oneAt⟩
  let last : (site.selectedInput source.index |>.space X).At d := ⟨(probe, next), nextAt⟩
  have merged : ((site.selectedInput source.index).change f).apply first =
      ((site.selectedInput source.index).change f).apply last := Subtype.ext (Prod.ext rfl same)
  exact different (congrArg (fun point => point.val.2) (cart.ext_at (x := first) (y := last) rfl merged))

end Checked

section Opening

variable {B : Context.{u}} {P : Prefix B} {X Y : P.models.Obj} (f : P.models.Hom X Y)
  {host : Host.{u}} (cart : Cartesian f (projection P.paths))

def positive {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    {code : SignatureSurface.Term scope.total russellUniverse.{u}} (chosen : Positive host site written code) :
    Cartesian f chosen.prior := by
  cases chosen with
  | fibre domain => exact positiveBinder f domain cart
  | relative domain lower upper => exact relativeBinder f domain lower upper cart

/-- A single exact native Cartesian carrier square now supplies
    every reached positive test in an arbitrary checked opening. -/
def requirements :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    (steps : Opening host P recipe site last atLast) → Requirements f steps
  | _, _, _, _, _, _, _, _, _, _, .done _ _ => PUnit.unit
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ chosen tail =>
      ⟨SignatureNativeCheckedPositiveTransport.positive f cart chosen, requirements tail⟩
  | _, _, _, _, _, _, _, _, _, _, .external _ _ _ tail => requirements tail

def openingCartesian {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} {site : Site P.paths scope}
    {lastScope : Scope.{u}} {terminal : RawType} {lastForm : TypeForm lastScope.total}
    {last : Recipe host lastScope terminal lastForm} {atLast : Site P.paths lastScope}
    (steps : Opening host P recipe site last atLast) : Cartesian f steps.arityProjection :=
  opening f steps (requirements f cart steps)

end Opening
end
end NatCubical.Glue.Sections.SignatureNativeCheckedPositiveTransport
