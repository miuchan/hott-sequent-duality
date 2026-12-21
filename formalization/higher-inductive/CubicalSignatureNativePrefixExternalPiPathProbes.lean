import CubicalSignatureNativePrefixExternalPiMotions

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathProbes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixExternalEndpointArguments
  (opened lower upper cartesian lowerMotions bodyMotions exterior timeAt probeArgument
   probeArgument_base probeArgument_slot lowerMotions_external moveProbe)
open SignatureNativePrefixExternalPiMotions (moveSection piMotions piMotions_reads)
open SignatureNativePrefixPiEndpoints (pi)
open SmallDisplayedProducts (encodeMap)
open DependentProduct (Section)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)
open BoundSides (CubeSub Dimension)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) (motion : Motions body)
  {X Y : C.Obj} (f : C.Hom X Y)

abbrev Arg (Z : C.Obj) := ((lower site domain).family Z).family
abbrev Body (Z : C.Obj) := ((upper site domain body).family Z).family
private abbrev Base (Z : C.Obj) := site.input.space Z
private abbrev slot (Z : C.Obj) := (domain.family.reindexFamilyMap (site.parameter.map Z)).value

private theorem restores_clock (sub : CubeSub d e) :
    (CubeSub.weaken : CubeSub e (e+1)).lift.thenDo (timeAt sub.lift) = CubeSub.identity := by
  funext axis
  refine Fin.cases rfl (fun prev => ?_) axis
  change ((CubeSub.weaken prev).subst CubeSub.weaken).subst (timeAt sub.lift) = CubeSub.weaken prev
  rw [Dimension.subst_compose, show CubeSub.weaken.thenDo (timeAt sub.lift) = CubeSub.identity from rfl,
    Dimension.subst_identity]

variable {d e : Nat} (base : (Base site (P f).apex).At d) (sub : CubeSub d e)
  (arg : (Arg site domain (P f).apex).total.At e)
  (fits : (Arg site domain (P f).apex).projection.apply arg = (Base site (P f).apex).restrict base sub)

abbrev running := ((lowerMotions site domain).value f).apply arg

include fits in

theorem running_at :
    (Arg site domain Y).projection.apply (running site domain f arg) =
      (Base site Y).restrict ((site.input.motion f).apply base) sub.lift :=
  (congrArg (fun map => map.apply arg) ((lowerMotions site domain).projects f)).trans
    ((congrArg (site.input.motion f).apply fits).trans ((site.input.motion f).natural base sub).symm)

private theorem running_argument :
    probeArgument site domain f base sub.lift (running site domain f arg)
      (running_at site domain f base sub arg fits) =
      (Arg site domain (P f).apex).total.restrict arg CubeSub.weaken := by
  let moved := running site domain f arg
  let named := running_at site domain f base sub arg fits
  apply (domain.family.reindexLift (site.parameter.map (P f).apex)).ext
  · exact (probeArgument_base site domain f base sub.lift moved named).trans
      ((congrArg ((Base site (P f).apex).restrict base) (weaken_lift sub)).trans
        (((Base site (P f).apex).compose base sub CubeSub.weaken).symm.trans
          ((congrArg (fun p => (Base site (P f).apex).restrict p CubeSub.weaken) fits.symm).trans
            (((Arg site domain (P f).apex).projection.natural arg CubeSub.weaken).symm))))
  · have unchanged : (slot site domain Y).apply moved =
        domain.family.total.restrict ((slot site domain (P f).apex).apply arg) CubeSub.weaken :=
      congrArg (fun map => map.apply arg) (lowerMotions_external site domain f)
    let read : Map (Arg site domain (P f).apex).total domain.family.total := slot site domain (P f).apex
    have next := read.natural arg (CubeSub.weaken : CubeSub e (e+1))
    exact (probeArgument_slot site domain f base sub.lift moved named).trans (unchanged.trans next)

variable (sectionValue : Section (Arg site domain (P f).apex).projection (Body site domain body (P f).apex).projection base)

/-- Evaluating the whole product path on a running external argument reads
    the whole original body path, retaining the exterior substitution. -/
theorem running_probe :
    (moveSection site domain body motion f base sectionValue).apply sub.lift (running site domain f arg)
      (running_at site domain f base sub arg fits) =
    ((bodyMotions site domain body motion).value f).apply (sectionValue.apply sub arg fits) := by
  let moved := running site domain f arg
  let named := running_at site domain f base sub arg fits
  let slotAt := probeArgument_base site domain f base sub.lift moved named
  let upperMove := (bodyMotions site domain body motion).value f
  let result := sectionValue.apply sub arg fits
  let total := (Body site domain body Y).total
  let clock := timeAt sub.lift
  have same := running_argument site domain f base sub arg fits
  have atWeak : (Arg site domain (P f).apex).projection.apply
      ((Arg site domain (P f).apex).total.restrict arg CubeSub.weaken) =
        (Base site (P f).apex).restrict base (sub.thenDo CubeSub.weaken) :=
    ((Arg site domain (P f).apex).projection.natural arg CubeSub.weaken).symm.trans
      ((congrArg (fun p => (Base site (P f).apex).restrict p CubeSub.weaken) fits).trans
        ((Base site (P f).apex).compose base sub CubeSub.weaken))
  have sameSub : exterior sub.lift = sub.thenDo CubeSub.weaken := weaken_lift sub
  have equiv : CubeEquivalent (exterior sub.lift) (sub.thenDo CubeSub.weaken) := by
    rw [sameSub]
    exact fun _ _ => rfl
  have reads : sectionValue.apply (exterior sub.lift) (probeArgument site domain f base sub.lift moved named) slotAt =
      (Body site domain body (P f).apex).total.restrict result CubeSub.weaken :=
    (sectionValue.apply_arg_eq _ same slotAt (atWeak.trans (congrArg ((Base site (P f).apex).restrict base) sameSub.symm))).trans
      ((sectionValue.congruent equiv _ _ atWeak).trans (sectionValue.natural sub arg fits CubeSub.weaken atWeak).symm)
  change total.restrict (upperMove.apply _) clock = upperMove.apply result
  exact (congrArg (fun value => total.restrict (upperMove.apply value) clock) reads).trans
    ((congrArg (fun line => total.restrict line clock) (upperMove.natural result CubeSub.weaken).symm).trans
      ((total.compose _ _ _).trans
        ((congrArg (total.restrict (upperMove.apply result)) (restores_clock sub)).trans (total.identity _))))

abbrev Compact := pi (lower site domain) (upper site domain body) (cartesian site domain)

abbrev encode (Z : C.Obj) := encodeMap (Arg site domain Z) (Body site domain body Z)

theorem section_probe_eq {Q A E : Context.{u}} {a : Map A Q} {b : Map E A}
    {left right : (DependentProduct.displayed a b).total.At d} (same : left = right)
    (sub : CubeSub d e) (arg : A.At e)
    (atLeft : a.apply arg = Q.restrict left.1 sub) (atRight : a.apply arg = Q.restrict right.1 sub) :
    left.2.apply sub arg atLeft = right.2.apply sub arg atRight := by
  cases same
  rfl

/-- The probe equality for the actual compact product, without replacing
    its chosen display by the larger raw presheaf of sections. -/
theorem compact_probe {d e : Nat}
    (value : ((Compact site domain body).family (P f).apex).family.total.At d)
    (sub : CubeSub d e) (arg : (Arg site domain (P f).apex).total.At e)
    (fits : (Arg site domain (P f).apex).projection.apply arg = (Base site (P f).apex).restrict value.1 sub) :
    ((encode site domain body Y).apply (((piMotions site domain body motion).value f).apply value)).2.apply
      sub.lift (running site domain f arg) (running_at site domain f value.1 sub arg fits) =
    ((bodyMotions site domain body motion).value f).apply
      (((encode site domain body (P f).apex).apply value).2.apply sub arg fits) := by
  have reads := congrArg (fun map => map.apply value) (piMotions_reads site domain body motion f)
  exact (section_probe_eq reads sub.lift (running site domain f arg)
    (running_at site domain f value.1 sub arg fits) (running_at site domain f value.1 sub arg fits)).trans
    (running_probe site domain body motion f value.1 sub arg fits ((encode site domain body (P f).apex).apply value).2)

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathProbes
