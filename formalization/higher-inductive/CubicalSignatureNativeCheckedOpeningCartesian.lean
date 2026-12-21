import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedOpeningCartesian

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixArityLimits (pullback left)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExternalBindings (oldInput externalProjection)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Pullbacks

/-- A displayed Cartesian lift supplies the literal cube-level pullback. -/
def ofLift {E F A D : Context.{u}} {over : Map E A} {target : Map F D} {base : Map A D}
    (arrow : FamilyMap over target base) (chosen : arrow.Lift) :
    TotalPullback base target over arrow.value where
  square := Map.equal_of_apply_eq fun point => (arrow.over point).symm
  unpack := liftMap chosen (target.pullbackProjection base) (target.pullbackForget base) (fun point => point.property)
  unpack_left := Map.equal_of_apply_eq fun point => chosen.lift_parameter point.val.1 point.val.2 point.property
  unpack_right := Map.equal_of_apply_eq fun point => chosen.lift_value point.val.1 point.val.2 point.property
  unpack_pair point := chosen.ext (chosen.lift_parameter _ _ (arrow.over point)) (chosen.lift_value _ _ (arrow.over point))

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y)

/-- The literal comparison for a map of evaluated arities at just this
    reached prefix arrow, including all generalized cube probes. -/
abbrev Cartesian {A D : Shape P} (map : Morphism A D) :=
  TotalPullback (D.change f) (map.map Y) (map.map X) (A.change f)

private def over {A D : Shape P} (map : Morphism A D) :
    FamilyMap (map.map X) (map.map Y) (D.change f) :=
  ⟨A.change f, fun point => (congrArg (fun named => named.apply point) (map.natural f)).symm⟩

def ofArityLift {A D : Shape P} (map : Morphism A D) (chosen : (over f map).Lift) : Cartesian f map :=
  ofLift (over f map) chosen

private def liftOf {A D : Shape P} (map : Morphism A D) (checked : Cartesian f map) : (over f map).Lift where
  lift parameter value fits := checked.unpack.apply ⟨(parameter, value), fits⟩
  lift_parameter parameter value fits := congrArg (fun move => move.apply ⟨(parameter, value), fits⟩) checked.unpack_left
  lift_value parameter value fits := congrArg (fun move => move.apply ⟨(parameter, value), fits⟩) checked.unpack_right
  ext := checked.ext_at

def identity (S : Shape P) : Cartesian f (Morphism.id S) :=
  ofArityLift f (Morphism.id S) {
    lift parameter _ _ := parameter
    lift_parameter _ _ _ := rfl
    lift_value _ _ fits := fits.symm
    ext base _ := base }

section Composition

variable {A R D : Shape P} (inner : Morphism A R) (outer : Morphism R D)
  (earlier : Cartesian f inner) (later : Cartesian f outer)

private def liftedMiddle {d : Nat} (index : (D.space X).At d) (value : (A.space Y).At d)
    (fits : ((inner.thenMap outer).map Y).apply value = (D.change f).apply index) :=
  (liftOf f outer later).lift index ((inner.map Y).apply value) fits

private theorem middle_reads {d : Nat} (index : (D.space X).At d) (value : (A.space Y).At d)
    (fits : ((inner.thenMap outer).map Y).apply value = (D.change f).apply index) :
    (inner.map Y).apply value = (R.change f).apply (liftedMiddle f inner outer later index value fits) :=
  ((liftOf f outer later).lift_value index ((inner.map Y).apply value) fits).symm

/-- Cartesian arity projections compose, preserving the actual middle name. -/
def thenMap : Cartesian f (inner.thenMap outer) :=
  ofArityLift f (inner.thenMap outer) {
    lift index value fits := (liftOf f inner earlier).lift (liftedMiddle f inner outer later index value fits) value
      (middle_reads f inner outer later index value fits)
    lift_parameter index value fits :=
      (congrArg (outer.map X).apply ((liftOf f inner earlier).lift_parameter _ _
        (middle_reads f inner outer later index value fits))).trans
          ((liftOf f outer later).lift_parameter _ _ fits)
    lift_value index value fits :=
      (liftOf f inner earlier).lift_value _ _ (middle_reads f inner outer later index value fits)
    ext := by
      intro d first next base same
      apply earlier.ext_at ?_ same
      apply later.ext_at base
      exact (congrArg (fun map => map.apply first) earlier.square).trans
        ((congrArg (inner.map Y).apply same).trans
          (congrArg (fun map => map.apply next) earlier.square).symm) }

end Composition

section Opening

variable {S R D : Shape P} (parameter : Morphism S D) (domain : Morphism R D)
  (chosen : Cartesian f domain)

private theorem reachedExternal {d : Nat} (index : (S.space X).At d)
    (value : ((pullback parameter domain).space Y).At d)
    (fits : value.val.1 = (S.change f).apply index) :
    (domain.map Y).apply value.val.2 = (D.change f).apply ((parameter.map X).apply index) :=
  value.property.trans ((congrArg (parameter.map Y).apply fits).trans
    ((congrArg (fun map => map.apply index) (parameter.natural f)).symm))

private def earlierExternal {d : Nat} (index : (S.space X).At d)
    (value : ((pullback parameter domain).space Y).At d)
    (fits : value.val.1 = (S.change f).apply index) :=
  (liftOf f domain chosen).lift ((parameter.map X).apply index) value.val.2
    (reachedExternal f parameter domain index value fits)

/-- Pulling a Cartesian binder back to the actual earlier arity gives
    a Cartesian projection from the opened site. -/
def pullbackProjection : Cartesian f (left parameter domain) :=
  ofArityLift f (left parameter domain) {
    lift index value fits := ⟨(index, earlierExternal f parameter domain chosen index value fits),
      (liftOf f domain chosen).lift_parameter _ _ (reachedExternal f parameter domain index value fits)⟩
    lift_parameter _ _ _ := rfl
    lift_value index value fits := Subtype.ext (Prod.ext fits.symm
      ((liftOf f domain chosen).lift_value _ _ (reachedExternal f parameter domain index value fits)))
    ext := by
      intro d first next base same
      apply Subtype.ext
      refine Prod.ext base ?_
      apply chosen.ext_at
      · exact first.property.trans ((congrArg (parameter.map X).apply base).trans next.property.symm)
      · exact congrArg (fun item => item.val.2) same }

end Opening

/-- A fixed external domain may vary with its external parameters.
    Its transport in the *model* direction is the unchanged slot. -/
def fixed {L K : Context.{u}} (q : Map L K) :
    Cartesian f (SignatureNativePrefixExternalBindings.externalMap (P := P) q) :=
  ofArityLift f (SignatureNativePrefixExternalBindings.externalMap q) {
    lift _ value _ := value
    lift_parameter _ _ fits := fits
    lift_value _ _ _ := rfl
    ext _ same := same }

def externalBinder {S : Shape P} {K : Context.{u}}
    (parameter : Morphism S (external P K)) (domain : Fibrant.{u+1,u} K) :
    Cartesian f (oldInput parameter domain) :=
  pullbackProjection f parameter (externalProjection domain) (fixed f domain.family.projection)

end Pullbacks

section Checked

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {X Y : P.models.Obj}
  (f : P.models.Hom X Y)

/-- The ordinary positive binder uses the selected native member and an
    exact Cartesian lift of that member in the original two sorts. -/
def positiveBinder {scope : Scope.{u}} {site : Site P.paths scope} {written : SignatureKaposiKovacsSyntax.RawTerm}
    (read : SignatureNativePrefixSourceIdentity.CodeRead host site written)
    (lift : Cartesian f (projection P.paths)) : Cartesian f (Positive.prior (.fibre read)) :=
  pullbackProjection f read.index (projection P.paths) lift

/-- Local evidence is needed only at actual positive binders. All
    external binder projections are computed from the checked host choice. -/
def Requirements :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    Opening host P recipe site last atLast → Type (u+1)
  | _, _, _, _, _, _, _, _, _, _, .done _ _ => PUnit
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ chosen rest =>
    Cartesian f chosen.prior × Requirements rest
  | _, _, _, _, _, _, _, _, _, _, .external _ _ _ rest => Requirements rest

def opening :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    (steps : Opening host P recipe site last atLast) → Requirements f steps → Cartesian f steps.arityProjection
  | _, _, _, _, _, _, _, _, _, _, .done _ site, _ => identity f site.input
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ chosen rest, localTests =>
    thenMap f rest.arityProjection chosen.prior (opening rest localTests.2) localTests.1
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ rest, localTests =>
    thenMap f rest.arityProjection (oldInput site.parameter domain) (opening rest localTests)
      (externalBinder f site.parameter domain)

open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

private theorem small_via {A E : Context.{u}} (chart : Iso A E) (small : Small.{u} E) : Small.{u} A :=
  fun degree => SmallAt.of_injective (@chart.forward.apply degree)
    (fun first next same => (chart.backward_forward first).symm.trans
      ((congrArg chart.backward.apply same).trans (chart.backward_forward next))) (small degree)

variable (model : P.models.Obj)

private theorem positive_small {scope : Scope.{u}} {site : Site P.paths scope}
    {written : SignatureKaposiKovacsSyntax.RawTerm} {code : SignatureSurface.Term scope.total russellUniverse.{u}}
    (chosen : Positive host site written code) (prior : Small.{u} (site.input.space model)) :
    Small.{u} (chosen.opened.input.space model) := by
  cases chosen with
  | fibre read =>
    exact small_via (site.selectedIso read.index model)
      (displayedSmall (((SignatureNativeDependentSortDisplays.fibrant (P.carrier.obj model)).reindex
        (read.index.map model)).family) prior)
  | relative read lower upper =>
    let chart := SignatureNativePrefixIdentityDisplays.literalIso model read.index
      (SignatureNativePrefixSourceIdentity.ends read lower upper) (SignatureNativePrefixSourceIdentity.typed read lower upper model)
    exact small_via chart (displayedSmall _ prior)

/-- Every checked binder opens an actual small displayed family over
    the previously reached arity, including the full relative proof binder. -/
theorem openedSmall :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    Opening host P recipe site last atLast → Small.{u} (site.input.space model) → Small.{u} (atLast.input.space model)
  | _, _, _, _, _, _, _, _, _, _, .done _ _, prior => prior
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ chosen rest, prior =>
    openedSmall rest (positive_small model chosen prior)
  | _, _, _, _, _, _, _, _, _, _, .external (domain := domain) site _ _ rest, prior =>
    openedSmall rest (small_via (SignatureNativePrefixExternalBindings.atModel site.parameter domain model)
      (displayedSmall (domain.reindex (site.parameter.map model)).family prior))

end Checked
end
end NatCubical.Glue.Sections.SignatureNativeCheckedOpeningCartesian
