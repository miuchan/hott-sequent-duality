import CubicalSignatureCodeIdentityMapCubes
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (IdentityField)
open SignatureAlgebraMapCubes (At constant thenMap thenMap_restrict)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

variable {source target : IdentityField.{u}} {base : Map source.base target.base} {rank : Nat}

/-- A strictly commuting target square acts on the entire source comparison cube. -/
def postStrict {last : IdentityField.{u}} {after : Map target.base last.base}
    (cube : Square base rank) (next : IdentityField.Square target last after) : Square (base.thenMap after) rank where
  lower := thenMap cube.lower (constant next.lower)
  upper := thenMap cube.upper (constant next.upper)
  path := thenMap cube.path (constant next.upper)
  atFalse := by
    refine (thenMap_restrict cube.path (constant next.upper) (CubeSub.close false)).trans ?_
    refine (congrArg (fun face => thenMap face (constant next.upper)) cube.atFalse).trans ?_
    apply FamilyMap.equal_of_value_eq
    intro degree point
    exact (congrArg (fun map => map.apply (cube.lower.value.apply point)) next.commutes).symm
  atTrue := by
    refine (thenMap_restrict cube.path (constant next.upper) (CubeSub.close true)).trans ?_
    exact congrArg (fun face => thenMap face (constant next.upper)) cube.atTrue

theorem postStrict_restrict {last : IdentityField.{u}} {after : Map target.base last.base}
    (cube : Square base rank) (next : IdentityField.Square target last after) {degree : Nat} (sub : CubeSub rank degree) :
    restrict (postStrict cube next) sub = postStrict (restrict cube sub) next :=
  Square.ext (thenMap_restrict cube.lower (constant next.lower) sub)
    (thenMap_restrict cube.upper (constant next.upper) sub)
    (thenMap_restrict cube.path (constant next.upper) sub.lift)

section Pullback

variable {X : Context.{u}} (parameters : Map X target.base) (arguments : Map source.base X)
  (cube : Square (source := source) (target := target) (arguments.thenMap parameters) rank)

/-- Factor a whole comparison through a change of terminal parameter context, with both
    endpoint maps and every point of the transport coherence factored at the same inputs. -/
def factor : Square (source := source) (target := target.pull parameters) arguments rank := by
  let lower := SignatureAlgebraMapCubes.factor (source := source.endpoint false) (target := target.endpoint false)
    parameters arguments cube.lower
  let upper := SignatureAlgebraMapCubes.factor (source := source.endpoint true) (target := target.endpoint true)
    parameters arguments cube.upper
  let change := target.projection parameters
  refine ⟨lower, upper,
    SignatureAlgebraMapCubes.factor (source := source.endpoint false) (target := target.endpoint true)
      parameters arguments cube.path, ?_, ?_⟩
  · refine (SignatureAlgebraMapCubes.factor_restrict (source := source.endpoint false) (target := target.endpoint true)
      parameters arguments cube.path (CubeSub.close false)).trans ?_
    symm
    apply SignatureAlgebraMapCubes.factor_unique (source := source.endpoint false) (target := target.endpoint true)
    apply FamilyMap.equal_of_value_eq
    intro degree point
    have projects := congrArg (fun map => map.value.apply point)
      (SignatureAlgebraMapCubes.factor_projection (source := source.endpoint false) (target := target.endpoint false)
        parameters arguments cube.lower)
    exact (congrArg (fun map => map.apply (lower.value.apply point)) change.commutes).symm.trans
      ((congrArg target.transport.forward.value.apply projects).trans
        (congrArg (fun map => map.value.apply point) cube.atFalse).symm)
  · refine (SignatureAlgebraMapCubes.factor_restrict (source := source.endpoint false) (target := target.endpoint true)
      parameters arguments cube.path (CubeSub.close true)).trans ?_
    symm
    apply SignatureAlgebraMapCubes.factor_unique (source := source.endpoint false) (target := target.endpoint true)
    apply FamilyMap.equal_of_value_eq
    intro degree point
    have projects := congrArg (fun map => map.value.apply (source.transport.forward.value.apply point.1, point.2))
      (SignatureAlgebraMapCubes.factor_projection (source := source.endpoint true) (target := target.endpoint true)
        parameters arguments cube.upper)
    exact projects.trans (congrArg (fun map => map.value.apply point) cube.atTrue).symm

theorem factor_projection : postStrict (factor parameters arguments cube) (target.projection parameters) = cube :=
  Square.ext
    (SignatureAlgebraMapCubes.factor_projection (source := source.endpoint false) (target := target.endpoint false) parameters arguments cube.lower)
    (SignatureAlgebraMapCubes.factor_projection (source := source.endpoint true) (target := target.endpoint true) parameters arguments cube.upper)
    (SignatureAlgebraMapCubes.factor_projection (source := source.endpoint false) (target := target.endpoint true) parameters arguments cube.path)

theorem factor_unique (other : Square (source := source) (target := target.pull parameters) arguments rank)
    (projects : postStrict other (target.projection parameters) = cube) : other = factor parameters arguments cube :=
  Square.ext
    (SignatureAlgebraMapCubes.factor_unique (source := source.endpoint false) (target := target.endpoint false)
      parameters arguments cube.lower other.lower (congrArg Square.lower projects))
    (SignatureAlgebraMapCubes.factor_unique (source := source.endpoint true) (target := target.endpoint true)
      parameters arguments cube.upper other.upper (congrArg Square.upper projects))
    (SignatureAlgebraMapCubes.factor_unique (source := source.endpoint false) (target := target.endpoint true)
      parameters arguments cube.path other.path (congrArg Square.path projects))

theorem factor_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (factor parameters arguments cube) sub = factor parameters arguments (restrict cube sub) :=
  Square.ext
    (SignatureAlgebraMapCubes.factor_restrict (source := source.endpoint false) (target := target.endpoint false) parameters arguments cube.lower sub)
    (SignatureAlgebraMapCubes.factor_restrict (source := source.endpoint true) (target := target.endpoint true) parameters arguments cube.upper sub)
    (SignatureAlgebraMapCubes.factor_restrict (source := source.endpoint false) (target := target.endpoint true) parameters arguments cube.path sub.lift)

/-- The square presheaf of the decoded pullback is the presheaf for the composite base map. -/
def factorIso : Iso
    (squares (source := source) (target := target.pull parameters) arguments)
    (squares (source := source) (target := target) (arguments.thenMap parameters)) where
  forward := ⟨fun value => postStrict value (target.projection parameters), fun cube sub =>
    (postStrict_restrict cube (target.projection parameters) sub).symm⟩
  backward := ⟨factor parameters arguments, fun cube sub => (factor_restrict parameters arguments cube sub).symm⟩
  backward_forward := by
    intro degree cube
    exact (factor_unique parameters arguments _ cube rfl).symm
  forward_backward := by
    intro degree cube
    exact factor_projection parameters arguments cube

end Pullback

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
