import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureNativePrefixSharedResolutions

namespace NatCubical.Glue.Sections.SignatureNativeUniformArityDescent

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSharedResolutions (Resolution)
open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {A R D : Shape P.paths}

/-- A strict arity map is constant on the actual fibres of the indicated
    projection in every cube degree. -/
abbrev ConstantOnFibres (projection : Morphism R A) (value : Morphism R D) :=
  ∀ (X : P.models.Obj) {d : Nat} {a b : (R.space X).At d},
    (projection.map X).apply a = (projection.map X).apply b → (value.map X).apply a = (value.map X).apply b

variable (resolution : Resolution A) (value : Morphism resolution.arity D)

private abbrev lift (X : P.models.Obj) := (resolution.uniform X).contractedFibres.centre

private theorem lift_reads (X : P.models.Obj) {d : Nat} (q : (A.space X).At d) :
    (resolution.toArgument.map X).apply ((lift resolution X).apply q) = q :=
  (resolution.uniform X).contractedFibres.sectionAt q

/-- Descend a strictly fibre-constant result through a uniform resolution.
    The section is used only objectwise. Both strict model equations follow
    from the projection and fibre constancy, including at the full path. -/
def descend (constant : ConstantOnFibres resolution.toArgument value) : Morphism A D where
  map X := (lift resolution X).thenMap (value.map X)
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d q
    let named := (lift resolution X).apply q
    let next := (A.change f).apply q
    have compares : (resolution.toArgument.map Y).apply ((resolution.arity.change f).apply named) = next :=
      (congrArg (fun map => map.apply named) (resolution.toArgument.natural f)).symm.trans
        (congrArg (A.change f).apply (lift_reads resolution X q))
    exact (congrArg (fun map => map.apply named) (value.natural f)).trans
      (constant Y (compares.trans (lift_reads resolution Y next).symm))
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d q
    let named := (lift resolution (P.paths f).apex).apply q
    let next := (A.motion f).apply q
    have compares : (resolution.toArgument.map Y).apply ((resolution.arity.motion f).apply named) = next :=
      (congrArg (fun map => map.apply named) (resolution.toArgument.preserves f)).symm.trans
        (congrArg (A.motion f).apply (lift_reads resolution (P.paths f).apex q))
    exact (congrArg (fun map => map.apply named) (value.preserves f)).trans
      (constant Y (compares.trans (lift_reads resolution Y next).symm))

theorem descends (constant : ConstantOnFibres resolution.toArgument value) :
    resolution.toArgument.thenMap (descend resolution value constant) = value :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun q =>
    constant X (lift_reads resolution X ((resolution.toArgument.map X).apply q)))

/-- The descended arrow is read by any pointwise section of the same
    original argument, regardless of its behavior on model arrows. -/
theorem descend_reads (constant : ConstantOnFibres resolution.toArgument value)
    (X : P.models.Obj) (selected : Map (A.space X) (resolution.arity.space X))
    (reads : selected.thenMap (resolution.toArgument.map X) = Map.identityMap _) :
    (descend resolution value constant).map X = selected.thenMap (value.map X) :=
  Map.equal_of_apply_eq fun q =>
    constant X ((lift_reads resolution X q).trans (congrArg (fun map => map.apply q) reads).symm)

/-- Two strict factorizations through a uniform resolution agree at the
    original arity. -/
theorem cancel {first next : Morphism A D}
    (same : resolution.toArgument.thenMap first = resolution.toArgument.thenMap next) : first = next := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d q
  have reads := lift_reads resolution X q
  exact (congrArg (first.map X).apply reads).symm.trans
    ((congrArg (fun f : Morphism resolution.arity D => (f.map X).apply ((lift resolution X).apply q)) same).trans
      (congrArg (next.map X).apply reads))

/-- Being constant on the original resolution fibres is exactly the
    condition for a strict factorization on the caller's arity. -/
theorem constant_iff :
    ConstantOnFibres resolution.toArgument value ↔ ∃ ordinary : Morphism A D, resolution.toArgument.thenMap ordinary = value := by
  constructor
  · intro same
    exact ⟨descend resolution value same, descends resolution value same⟩
  · rintro ⟨ordinary, same⟩ X d a b base
    have reads {d : Nat} (point : (resolution.arity.space X).At d) :
        (ordinary.map X).apply ((resolution.toArgument.map X).apply point) = (value.map X).apply point :=
      congrArg (fun f : Morphism resolution.arity D => (f.map X).apply point) same
    exact (reads a).symm.trans ((congrArg (ordinary.map X).apply base).trans (reads b))

variable {E : Shape P.paths}

/-- A target profile detects stationary endpoints when its projected
    whole path is constant. The condition is relative to the retained
    profile, so the target may have arbitrary horizontal paths. -/
abbrev VerticalSeparated (view : Morphism D E) :=
  ∀ (X : P.models.Obj) {d : Nat} (line : (D.space X).At (d+1)),
    (∃ p : (E.space X).At d, (view.map X).apply line = (E.space X).restrict p CubeSub.weaken) →
    (D.space X).restrict line (CubeSub.close false) = (D.space X).restrict line (CubeSub.close true)

/-- If a moving result retains an original profile and that profile
    separates vertical endpoints, uniform contraction of the source
    fibres makes the result strictly fibre-constant. -/
theorem constant_of_vertical (view : Morphism D E) (original : Morphism A E)
    (profile : value.thenMap view = resolution.toArgument.thenMap original)
    (separated : VerticalSeparated view) : ConstantOnFibres resolution.toArgument value := by
  intro X d a b same
  let contract := (resolution.uniform X).contractedFibres
  have collapse (point : (resolution.arity.space X).At d) :
      (value.map X).apply (contract.centre.apply ((resolution.toArgument.map X).apply point)) =
        (value.map X).apply point := by
    let track := contract.line point
    let base := (resolution.toArgument.map X).apply point
    have projected : (view.map X).apply ((value.map X).apply track) =
        (E.space X).restrict ((original.map X).apply base) CubeSub.weaken :=
      (congrArg (fun f : Morphism resolution.arity E => (f.map X).apply track) profile).trans
        ((congrArg (original.map X).apply (contract.overLine point)).trans
          ((original.map X).natural base CubeSub.weaken).symm)
    have vertical := separated X ((value.map X).apply track) ⟨_, projected⟩
    exact (congrArg (value.map X).apply (contract.lower point)).symm.trans
      (((value.map X).natural track (CubeSub.close false)).symm.trans
        (vertical.trans (((value.map X).natural track (CubeSub.close true)).trans
          (congrArg (value.map X).apply (contract.upper point)))))
  exact (collapse a).symm.trans ((congrArg (fun p => (value.map X).apply (contract.centre.apply p)) same).trans (collapse b))

end
end NatCubical.Glue.Sections.SignatureNativeUniformArityDescent
