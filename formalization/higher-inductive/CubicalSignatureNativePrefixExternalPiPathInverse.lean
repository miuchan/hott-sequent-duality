import CubicalSignatureNativePrefixExternalPiPathRequests

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathInverse

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixExternalEndpointArguments
  (opened lower upper cartesian bodyMotions exterior timeAt probeArgument probeArgument_base
   probeArgument_motion probe_decompose)
open SignatureNativePrefixExternalPiMotions (piMotions piMotions_reads)
open SignatureNativePrefixExternalPiPathProbes (Arg Body Compact encode section_probe_eq)
open SignatureNativePrefixExternalPiPathNames (changed_at changed_probe liftedNaming product_ext)
open SignatureNativePrefixExternalPiPathRequests
  (Arguments bodyRequest capValue capTable capArgument cap_fits lineValue lineTable lineArgument line_fits evaluate_probe)
open SmallDisplayedProducts (decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open DependentProduct (displayed Section evaluate evaluate_natural evaluate_eq)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths)
open BoundSides (CubeSub)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) (motion : Motions body) (named : Naming body motion)
  {X Y : C.Obj} (f : C.Hom X Y) {V : Context.{u}} (request : Request (Compact site domain body) f V)

private abbrev Base (Z : C.Obj) := site.input.space Z
private abbrev Raw (Z : C.Obj) := displayed (Arg site domain Z).projection (Body site domain body Z).projection
private abbrev Low {U W : C.Obj} (g : C.Hom U W) := (lower site domain).change g
private abbrev Up {U W : C.Obj} (g : C.Hom U W) := (upper site domain body).change g
private abbrev bodyNames := liftedNaming site domain body motion named
private abbrev req := bodyRequest site domain body f request
private abbrev picked := (bodyNames site domain body motion named).value f (req site domain body f request)

private def probe {d e : Nat} (point : V.At d) (sub : CubeSub d e)
    (arg : (Arg site domain (P f).apex).total.At e)
    (fits : (Arg site domain (P f).apex).projection.apply arg = (Base site (P f).apex).restrict (request.base.apply point) sub) :
    (Arguments site domain body f request).At e :=
  ⟨(V.restrict point sub, arg), fits.trans (request.base.natural point sub)⟩

private def table {d : Nat} (point : V.At d) :
    Section (Arg site domain (P f).apex).projection (Body site domain body (P f).apex).projection
      (request.base.apply point) where
  apply sub arg fits := (picked site domain body motion named f request).apply (probe site domain body f request point sub arg fits)
  atArgument sub arg fits := by
    let localProbe := probe site domain body f request point sub arg fits
    exact congrArg (fun map => map.apply localProbe)
      ((bodyNames site domain body motion named).atBase f (req site domain body f request))
  natural sub arg fits next after :=
    ((picked site domain body motion named f request).natural (probe site domain body f request point sub arg fits) next).trans
      (congrArg (picked site domain body motion named f request).apply (Subtype.ext (Prod.ext (V.compose point sub next) rfl)))
  congruent same arg fits after :=
    congrArg (picked site domain body motion named f request).apply (Subtype.ext (Prod.ext (V.congruent point same) rfl))

private def rawName : Map V (Raw site domain body (P f).apex).total where
  apply point := ⟨request.base.apply point, table site domain body motion named f request point⟩
  natural point sub := by
    apply Sigma.ext (request.base.natural point sub)
    apply Section.dependent_ext (request.base.natural point sub)
    intro e next arg firstFit nextFit
    exact congrArg (picked site domain body motion named f request).apply
      (Subtype.ext (Prod.ext (V.compose point sub next).symm rfl))

/-- Assemble the unique body names into the original compact product. -/
def name : Map V ((Compact site domain body).family (P f).apex).family.total :=
  (rawName site domain body motion named f request).thenMap (decodeMap (Arg site domain (P f).apex) (Body site domain body (P f).apex))

private theorem name_encode {d : Nat} (point : V.At d) :
    (encode site domain body (P f).apex).apply ((name site domain body motion named f request).apply point) =
      (rawName site domain body motion named f request).apply point :=
  encodeMap_decodeMap _ _ _

theorem name_base : (name site domain body motion named f request).thenMap
    ((Compact site domain body).family (P f).apex).family.projection = request.base := rfl

private theorem cap_reads {d : Nat} (point : V.At d) :
    (encode site domain body X).apply (((Compact site domain body).change (P f).left).value.apply
      ((name site domain body motion named f request).apply point)) = (encode site domain body X).apply (request.cap.apply point) := by
  let value := (name site domain body motion named f request).apply point
  let out := (encode site domain body X).apply (((Compact site domain body).change (P f).left).value.apply value)
  let target := (encode site domain body X).apply (request.cap.apply point)
  have bases : out.1 = target.1 := (congrArg (fun map => map.apply point) request.cap_over).symm
  apply Sigma.ext bases
  apply Section.dependent_ext bases
  intro e sub arg firstFit nextFit
  let strict := (P f).left
  let down := Low site domain strict
  let lift := cartesian site domain strict
  let before := SignatureNativePrefixPiEndpoints.argument down lift value.1 sub arg firstFit
  let beforeFit := SignatureNativePrefixPiEndpoints.argument_at down lift value.1 sub arg firstFit
  let imageFit := changed_at site domain body strict value sub before beforeFit
  let slot := probe site domain body f request point sub before beforeFit
  have back := SignatureNativePrefixPiEndpoints.argument_reads down lift value.1 sub arg firstFit
  have namedCap : (Up site domain body strict).value.apply ((picked site domain body motion named f request).apply slot) =
      (capValue site domain body f request).apply slot :=
    congrArg (fun map => map.apply slot) ((bodyNames site domain body motion named).atCap f (req site domain body f request))
  have capTableAt : (capTable site domain body f request).apply slot = (Raw site domain body X).total.restrict target sub :=
    (((request.cap.thenMap (encode site domain body X)).natural point sub)).symm
  have capReadback : (capValue site domain body f request).apply slot = target.2.apply sub arg nextFit :=
    (evaluate_eq capTableAt back (cap_fits site domain body f request slot) nextFit).trans
      (evaluate_probe target sub arg nextFit)
  exact (out.2.apply_arg_eq sub back.symm firstFit imageFit).trans
    ((changed_probe site domain body strict value sub before beforeFit).trans
      ((congrArg (Up site domain body strict).value.apply (section_probe_eq
        (name_encode site domain body motion named f request point) sub before beforeFit beforeFit)).trans
        (namedCap.trans capReadback)))

theorem name_cap : (name site domain body motion named f request).thenMap
    ((Compact site domain body).change (P f).left).value = request.cap := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := ((name site domain body motion named f request).thenMap ((Compact site domain body).change (P f).left).value).apply point
  let write := decodeMap (Arg site domain X) (Body site domain body X)
  exact (decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg write.apply (cap_reads site domain body motion named f request point)).trans (decodeMap_encodeMap _ _ _))

private theorem line_reads {d : Nat} (point : V.At d) :
    (encode site domain body Y).apply (d := d+1) (((piMotions site domain body motion).value f).apply
      ((name site domain body motion named f request).apply point)) =
    (encode site domain body Y).apply (d := d+1) (request.full.apply point) := by
  let productMove := (piMotions site domain body motion).value f
  let value := (name site domain body motion named f request).apply point
  let whole := productMove.apply value
  let out := (encode site domain body Y).apply (d := d+1) whole
  let target := (encode site domain body Y).apply (d := d+1) (request.full.apply point)
  have projections : out.1 = target.1 :=
    (congrArg (fun map => map.apply value) ((piMotions site domain body motion).projects f)).trans
      (congrArg (fun map => map.apply point) request.full_over).symm
  apply Sigma.ext projections
  apply Section.dependent_ext projections
  intro e sub arg firstFit nextFit
  let before := probeArgument site domain f value.1 sub arg firstFit
  let beforeFit := probeArgument_base site domain f value.1 sub arg firstFit
  let slot := probe site domain body f request point (exterior sub) before beforeFit
  let clock := timeAt sub
  let localTable := (lineTable site domain body f request).apply slot
  let localArg := (lineArgument site domain body f request).apply slot
  let atLocal := line_fits site domain body f request slot
  let rawTarget := (Raw site domain body Y).total
  let argTarget := (Arg site domain Y).total
  let bodyTarget := (Body site domain body Y).total
  let move := (bodyMotions site domain body motion).value f
  have readMoved : out = (SignatureNativePrefixExternalPiMotions.rawMotion site domain body motion f).apply
      ((encode site domain body (P f).apex).apply value) :=
    congrArg (fun map => map.apply value) (piMotions_reads site domain body motion f)
  have namedLine : move.apply ((picked site domain body motion named f request).apply slot) =
      (lineValue site domain body f request).apply slot :=
    congrArg (fun map => map.apply slot) ((bodyNames site domain body motion named).atFull f (req site domain body f request))
  have restrictedArg : argTarget.restrict localArg clock = arg :=
    probeArgument_motion site domain f value.1 sub arg firstFit
  have readTable : localTable = rawTarget.restrict target (exterior sub).lift :=
    ((request.full.thenMap (applyPaths (encode site domain body Y))).natural point (exterior sub)).symm
  have restrictedTable : rawTarget.restrict localTable clock = rawTarget.restrict target sub :=
    (congrArg (fun cube => rawTarget.restrict cube clock) readTable).trans
      ((rawTarget.compose target (exterior sub).lift clock).trans
        (congrArg (rawTarget.restrict target) (probe_decompose sub)))
  have atRestricted : (Arg site domain Y).projection.apply (argTarget.restrict localArg clock) =
      (rawTarget.restrict localTable clock).1 :=
    ((Arg site domain Y).projection.natural localArg clock).symm.trans
      (congrArg (fun base => (Base site Y).restrict base clock) atLocal)
  have readEval : bodyTarget.restrict ((lineValue site domain body f request).apply slot) clock =
      target.2.apply sub arg nextFit :=
    (evaluate_natural localTable localArg atLocal clock atRestricted).trans
      ((evaluate_eq restrictedTable restrictedArg atRestricted nextFit).trans (evaluate_probe target sub arg nextFit))
  have sectionRead := section_probe_eq (name_encode site domain body motion named f request point)
    (exterior sub) before beforeFit beforeFit
  have movedRead : out.2.apply sub arg firstFit =
      bodyTarget.restrict (move.apply (((encode site domain body (P f).apex).apply value).2.apply
        (exterior sub) before beforeFit)) clock :=
    section_probe_eq readMoved sub arg firstFit firstFit
  exact movedRead.trans ((congrArg (fun member => bodyTarget.restrict (move.apply member) clock) sectionRead).trans
    ((congrArg (fun path => bodyTarget.restrict path clock) namedLine).trans readEval))

theorem name_full : (name site domain body motion named f request).thenMap
    ((piMotions site domain body motion).value f) = request.full := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := ((name site domain body motion named f request).thenMap ((piMotions site domain body motion).value f)).apply point
  let write := decodeMap (Arg site domain Y) (Body site domain body Y)
  exact (decodeMap_encodeMap _ _ (d := d+1) first).symm.trans
    ((congrArg (@write.apply (d+1)) (line_reads site domain body motion named f request point)).trans
      (decodeMap_encodeMap _ _ (d := d+1) (request.full.apply point)))

/-- Whole-path naming for the actual native external dependent product,
    constructed uniformly from naming for the body over the opened site. -/
def naming : Naming (Compact site domain body) (piMotions site domain body motion) where
  value {_ _} f {_} request := name site domain body motion named f request
  atBase {_ _} f {_} request := name_base site domain body motion named f request
  atCap {_ _} f {_} request := name_cap site domain body motion named f request
  atFull {_ _} f {_} request := name_full site domain body motion named f request
  ext {_ _} f {_ first next} base cap full := product_ext site domain body motion named f (first := first) (next := next) base cap full

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathInverse
