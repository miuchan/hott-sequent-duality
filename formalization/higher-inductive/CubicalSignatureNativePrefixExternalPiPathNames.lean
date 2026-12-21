import CubicalSignatureNativePrefixExternalPiPathProbes
import CubicalSignatureNativePrefixEndpointNamingSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathNames

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixExternalEndpointArguments
  (opened lower upper cartesian lowerMotions bodyMotions readOpenedMorphism)
open SignatureNativePrefixExternalPiMotions (piMotions)
open SignatureNativePrefixExternalPiPathProbes
  (Arg Body Compact encode running running_at compact_probe section_probe_eq)
open SmallDisplayedProducts (decodeMap decodeMap_encodeMap)
open DependentProduct (Section)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint)
open BoundSides (CubeSub)

universe u x y

noncomputable section

namespace Native

open SignatureNativePrefixExternalEndpointArguments (Frame)
open SignatureNativePrefixExternalEndpointArguments.Native (openedFrame lower upper cartesian)
open SignatureNativePrefixExternalPiMotions.Native (Arg Body Compact encode)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Frame P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (openedFrame site domain).input) (motion : Motions body)

private abbrev Base (Z : C.Obj) := site.input.space Z
private abbrev Low {U V : C.Obj} (g : C.Hom U V) := (lower site domain).change g
private abbrev Up {U V : C.Obj} (g : C.Hom U V) := (upper site domain body).change g

section Strict

variable {U V : C.Obj} (g : C.Hom U V)
  {d e : Nat} (value : ((Compact site domain body).family U).family.total.At d)
  (sub : CubeSub d e) (arg : (Arg site domain U).total.At e)
  (fits : (Arg site domain U).projection.apply arg = (Base site U).restrict value.1 sub)

include fits in
theorem changed_at :
    (Arg site domain V).projection.apply ((Low site domain g).value.apply arg) =
      (Base site V).restrict ((site.input.change g).apply value.1) sub :=
  ((Low site domain g).over arg).trans
    ((congrArg (site.input.change g).apply fits).trans ((site.input.change g).natural value.1 sub).symm)

/-- Reading a strict product map at the image of an actual source argument
    gives the strict map of its body at that same source argument. -/
theorem changed_probe :
    ((encode site domain body V).apply (((Compact site domain body).change g).value.apply value)).2.apply
      sub ((Low site domain g).value.apply arg) (changed_at site domain body g value sub arg fits) =
    ((Up site domain body g).value.apply (((encode site domain body U).apply value).2.apply sub arg fits)) := by
  let downstairs := Low site domain g
  let pull := cartesian site domain g
  let actual := downstairs.value.apply arg
  let good := changed_at site domain body g value sub arg fits
  let back := SignatureNativePrefixPiEndpoints.argument downstairs pull value.1 sub actual good
  have reads := SignatureNativePrefixPiEndpoints.compact_probe downstairs (Up site domain body g) pull value sub actual good
  have lifted := SignatureNativePrefixPiEndpoints.argument_unique downstairs pull value.1 sub actual good arg fits rfl
  exact reads.trans (congrArg (Up site domain body g).value.apply
    (((encode site domain body U).apply value).2.apply_arg_eq sub lifted
      (SignatureNativePrefixPiEndpoints.argument_at downstairs pull value.1 sub actual good) fits))

end Strict

end Native

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) (motion : Motions body)

private abbrev Base (Z : C.Obj) := site.input.space Z
private abbrev Low {U V : C.Obj} (g : C.Hom U V) := (lower site domain).change g
private abbrev Up {U V : C.Obj} (g : C.Hom U V) := (upper site domain body).change g

section Strict

variable {U V : C.Obj} (g : C.Hom U V)
  {d e : Nat} (value : ((Compact site domain body).family U).family.total.At d)
  (sub : CubeSub d e) (arg : (Arg site domain U).total.At e)
  (fits : (Arg site domain U).projection.apply arg = (Base site U).restrict value.1 sub)

include fits in
abbrev changed_at := Native.changed_at (SignatureNativePrefixExternalEndpointArguments.Frame.ofSite site) domain body g value sub arg fits

abbrev changed_probe := Native.changed_probe (SignatureNativePrefixExternalEndpointArguments.Frame.ofSite site) domain body g value sub arg fits

end Strict

private abbrev LiftedBody := SignatureNativePrefixSigmaEndpoints.upperEndpoint
  (lower site domain) (upper site domain body) (lowerMotions site domain)

/-- Body names over the actual opened prefix also name the body over the
    compact external-argument display, including the whole model motion. -/
def liftedNaming (named : Naming body motion) :
    Naming (LiftedBody site domain body) (bodyMotions site domain body motion) :=
  SignatureNativePrefixEndpointNamingSubstitution.naming body (readOpenedMorphism site domain) motion named

/-- The base, original cap and whole line jointly determine a probe of the
    interpreted external product, whenever they do so for its body. -/
theorem product_ext (named : Naming body motion) {X Y : C.Obj} (f : C.Hom X Y)
    {d : Nat} {first next : ((Compact site domain body).family (P f).apex).family.total.At d}
    (bases : first.1 = next.1)
    (caps : ((Compact site domain body).change (P f).left).value.apply first =
      ((Compact site domain body).change (P f).left).value.apply next)
    (lines : ((piMotions site domain body motion).value f).apply first =
      ((piMotions site domain body motion).value f).apply next) : first = next := by
  let read := encode site domain body (P f).apex
  let write := decodeMap (Arg site domain (P f).apex) (Body site domain body (P f).apex)
  have sections : read.apply first = read.apply next := by
    have encodedBases : (read.apply first).1 = (read.apply next).1 := bases
    apply Sigma.ext encodedBases
    apply Section.dependent_ext encodedBases
    intro e sub arg firstFit nextFit
    apply (liftedNaming site domain body motion named).ext f
    · exact ((read.apply first).2.atArgument sub arg firstFit).trans
        ((read.apply next).2.atArgument sub arg nextFit).symm
    · exact (changed_probe site domain body (P f).left first sub arg firstFit).symm.trans
        ((section_probe_eq (congrArg (encode site domain body X).apply caps) sub
          ((Low site domain (P f).left).value.apply arg)
          (changed_at site domain body (P f).left first sub arg firstFit)
          (changed_at site domain body (P f).left next sub arg nextFit)).trans
          (changed_probe site domain body (P f).left next sub arg nextFit))
    · exact (compact_probe site domain body motion f first sub arg firstFit).symm.trans
        ((section_probe_eq (congrArg (encode site domain body Y).apply lines) sub.lift
          (running site domain f arg)
          (running_at site domain f first.1 sub arg firstFit)
          (running_at site domain f next.1 sub arg nextFit)).trans
          (compact_probe site domain body motion f next sub arg nextFit))
  exact (decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg write.apply sections).trans (decodeMap_encodeMap _ _ next))

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathNames
