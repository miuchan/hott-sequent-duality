import CubicalSignatureNativeCheckedPositiveProductHead
import CubicalSignatureNativePrefixNativePullbackDisplays
import CubicalSignatureNativePrefixCartesianEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPositivePi

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureNativePrefixNativePullbackDisplays (actual)
open SignatureNativePrefixProductBinderSections (positiveSite positive_checked)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex change_reads includeFamily)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixSigmaEndpoints (Over)
open SignatureNativePrefixPiEndpoints (pi compactLift compact_probe argument argument_at)
open SignatureNativePrefixCartesianEndpoints (reindexedLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SmallDisplayedProducts (encodeMap presentation)
open SignatureKaposiKovacsDisplayedPathOverChange (ambientMap ambientLift)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
  {site : Site P.paths scope} {domain bodySource : RawTerm} (selected : CodeRead host site domain)
  (body : Meaning host (positiveSite selected) bodySource)

abbrev lower := SignatureNativePrefixNativePullbackDisplays.endpoint selected.index

private abbrev lowerMotion := SignatureNativePrefixNativePullbackDisplays.motion selected.index
private abbrev lowerTotal := total (lower selected) (lowerMotion selected)
private abbrev readNative := SignatureNativePrefixNativePullbackDisplays.read selected.index

/-- The evaluated lower member reopens the exact original native
    argument slot, including its whole earlier-model trajectory. -/
def openedRead : Morphism (lowerTotal selected) (positiveSite selected).input :=
  SignatureNativePrefixArityLimits.lift selected.index (SignatureNativePrefixExpressions.projection P.paths)
    (projection (lower selected) (lowerMotion selected)) (readNative selected)
    (fun X => congrArg (fun map => map.map X) (actual selected.index).cartesian.square.symm)

theorem openedRead_exact (X : P.models.Obj) :
    (openedRead selected).map X = (site.selectedIso selected.index X).backward := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := site.selectedIso selected.index X
  let old := chart.backward.apply point
  let round := chart.forward_backward point
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (lower selected |>.family X |>.family.projection).apply round.symm).trans
      (congrArg (fun m => m.apply old) (site.selected_original selected.index X))
  · exact (congrArg ((readNative selected).map X).apply round.symm).trans
      (congrArg (fun m => m.apply old) (site.selected_payload selected.index X))

private def retype {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    Map F.family.total G.family.total :=
  same ▸ Map.identityMap _

private theorem retype_readSame {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    retype same.symm = readSame same := by
  cases same
  rfl

private abbrev lexicalDomainAt (X : P.models.Obj) :=
  (readSame (selected.relativeFamily X)).thenMap (selected.kernel.family.reindexFamilyMap (site.chart X)).value

/-- The positive opening reads exactly the checked lexical argument,
    including its original native value. -/
theorem openedRead_lexical (X : P.models.Obj) :
    ((openedRead selected).map X).thenMap ((positiveSite selected).chart X) =
      (lexicalDomainAt selected X) := by
  rw [openedRead_exact]
  apply Map.equal_of_apply_eq
  intro d point
  let put := (selected.kernel.family.reindexFamilyMap (site.chart X)).value
  let castName := retype (selected.relativeFamily X).symm
  change put.apply (castName.apply ((site.selectedIso selected.index X).forward.apply
    ((site.selectedIso selected.index X).backward.apply point))) = put.apply ((readSame (selected.relativeFamily X)).apply point)
  exact (congrArg (fun value => put.apply (castName.apply value)) ((site.selectedIso selected.index X).forward_backward point)).trans
    (congrArg (fun map => put.apply (map.apply point)) (retype_readSame (selected.relativeFamily X)))

private abbrev retainedBody := reindex body.endpoint (openedRead selected)

/-- The actual compiled body's endpoint over the selected positive
    argument. Reindexing retains its chosen Kan operations. -/
def upper : Over (lower selected) where
  family := (retainedBody selected body).family
  change := (retainedBody selected body).change
  map_id := (retainedBody selected body).map_id
  map_comp := (retainedBody selected body).map_comp

abbrev lowerCartesian := ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
  ((native P.paths).endpoint.change f).Lift

variable (ambient : lowerCartesian (P := P))

def lowerLift {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((lower selected).change f).Lift :=
  reindexedLift (native P.paths).endpoint selected.index f (ambient f)

def endpoint : Endpoint site.input :=
  pi (lower selected) (upper selected body) (lowerLift selected ambient)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

/-- The compact comparison is Cartesian on the checked positive
    product whenever the ambient argument and actual body maps are. -/
def cartesian (bodyLift : (body.endpoint.change f).Lift) :
    ((endpoint selected body ambient).change f).Lift :=
  compactLift ((lower selected).change f) ((upper selected body).change f)
    (lowerLift selected ambient f) (reindexedLift body.endpoint (openedRead selected) f bodyLift)

abbrev lexicalForm := TypeForm.inductiveProduct selected.code (.decoded body.code)

theorem formation_checked :
    RawType.Derives host scope (.positiveProduct domain (.decode bodySource)) (lexicalForm selected body) :=
  positive_checked selected (.decoded body.code) (.decode body.checked)

private abbrev lexicalBody := Russell.decodeFibrant body.code.name

private theorem body_exact (X : P.models.Obj) :
    (lexicalBody (body := body)).reindex (lexicalDomainAt selected X) = (upper selected body).family X := by
  have opened := openedRead_lexical selected X
  exact ((congrArg (lexicalBody (body := body)).reindex opened).symm.trans
    (((lexicalBody (body := body)).reindex_compose ((positiveSite selected).chart X) ((openedRead selected).map X)).symm.trans
      (congrArg (fun family => family.reindex ((openedRead selected).map X))
        ((Russell.decodeFibrant_reindex _ _).trans (body.decodes X).symm))))

private theorem pi_align {A : Context.{u}} {first next : Fibrant.{u+1,u} A}
    (left : Fibrant.{u+1,u} first.family.total) (right : Fibrant.{u+1,u} next.family.total)
    (same : first = next) (body : left.reindex (readSame same) = right) :
    SmallDisplayedProducts.fibrant first left = SmallDisplayedProducts.fibrant next right := by
  cases same
  have agrees := left.reindex_identity.symm.trans body
  cases agrees
  rfl

/-- The chosen small family is the actual compact presentation of the
    written dependent product, with the original lexical argument chart. -/
def lexicalCompact : Fibrant.{u+1,u} scope.total :=
  SmallDisplayedProducts.fibrant selected.kernel (lexicalBody (body := body))

theorem family_exact (Z : P.models.Obj) :
    (endpoint selected body ambient).family Z = (lexicalCompact selected body).reindex (site.chart Z) := by
  let same := selected.relativeFamily Z
  let left := (lexicalBody (body := body)).reindex (selected.kernel.family.reindexFamilyMap (site.chart Z)).value
  let next := (upper selected body).family Z
  have factor : left.reindex (readSame same) = next :=
    ((lexicalBody (body := body)).reindex_compose _ _).trans (body_exact selected body Z)
  exact (pi_align left next same factor).symm.trans
    (StrictSmallProductKan.reindex_fibrant (site.chart Z) selected.kernel (lexicalBody (body := body))).symm

private abbrev asCompact (Z : P.models.Obj) :=
  ambientMap (lexicalCompact selected body) ((endpoint selected body ambient).family Z) (site.chart Z)
    (family_exact selected body ambient Z).symm

private abbrev unpackPi := (presentation selected.kernel.family (lexicalBody (body := body)).family).encode
private abbrev packPi := (presentation selected.kernel.family (lexicalBody (body := body)).family).decode

/-- Read the literal ordinary dependent function of the checked source
    type from the native compact presentation. -/
def literalReader (Z : P.models.Obj) :
    FamilyMap ((endpoint selected body ambient).family Z).family.projection
      (lexicalForm selected body).formed.projection (site.chart Z) :=
  (asCompact selected body ambient Z).thenFamily (unpackPi selected body)

private def unpackLift : (unpackPi selected body).Lift where
  lift _ value _ := (packPi selected body).value.apply value
  lift_parameter _ value fits := ((packPi selected body).over value).trans fits
  lift_value _ value _ := SmallDisplayedProducts.encodeMap_decodeMap _ _ value
  ext _ same := (SmallDisplayedProducts.decodeMap_encodeMap _ _ _).symm.trans
    ((congrArg (packPi selected body).value.apply same).trans (SmallDisplayedProducts.decodeMap_encodeMap _ _ _))

/-- The original lexical function is reconstructed uniquely at the
    chosen caller, through the actual compact product chart. -/
def literalLift (Z : P.models.Obj) : (literalReader selected body ambient Z).Lift :=
  (ambientLift (lexicalCompact selected body) ((endpoint selected body ambient).family Z) (site.chart Z)
    (family_exact selected body ambient Z).symm).thenLift (unpackLift selected body)

private theorem compact_preserves_at {A D : Context.{u}} {F : Fibrant.{u+1,u} A} {G : Fibrant.{u+1,u} D}
    (base : Map D A) (same : F.reindex base = G) : (ambientMap F G base same).Preserves G.kan F.kan := by
  cases same
  exact F.reindex_preserves base

/-- The lexical reader carries the actual chosen compact composition
    to the source formation's ordinary chosen Π composition. -/
theorem literal_preserves (Z : P.models.Obj) :
    (literalReader selected body ambient Z).Preserves ((endpoint selected body ambient).family Z).kan
      (selected.kernel.pi (lexicalBody (body := body))).kan :=
  FamilyMap.Preserves.thenFamily (compact_preserves_at (site.chart Z) (family_exact selected body ambient Z).symm)
    ((presentation selected.kernel.family (lexicalBody (body := body)).family).encode_preserves _)

private abbrev readBody (Z : P.models.Obj) := (includeFamily body.endpoint (openedRead selected) Z).value

/-- Evaluation after comparison uses the actual source argument lifted
    at the given substitution, and reads the result in the original
    decoded opened body. -/
theorem evaluated {d e : Nat} (sectionValue : ((endpoint selected body ambient).family X).family.total.At d)
    (sub : CubeSub d e) (demand : ((lower selected).family Y).family.total.At e)
    (fits : ((lower selected).family Y).family.projection.apply demand =
      (site.input.space Y).restrict ((site.input.change f).apply sectionValue.1) sub) :
    let lifted := argument ((lower selected).change f) (lowerLift selected ambient f) sectionValue.1 sub demand fits
    (readBody selected body Y).apply
      (((encodeMap ((lower selected).family Y).family ((upper selected body).family Y).family).apply
        (((endpoint selected body ambient).change f).value.apply sectionValue)).2.apply sub demand fits) =
    (body.endpoint.change f).value.apply
      ((readBody selected body X).apply
        (((encodeMap ((lower selected).family X).family ((upper selected body).family X).family).apply
          sectionValue).2.apply sub lifted (argument_at ((lower selected).change f) (lowerLift selected ambient f) _ _ _ fits))) := by
  let lifted := argument ((lower selected).change f) (lowerLift selected ambient f) sectionValue.1 sub demand fits
  let result := (((encodeMap ((lower selected).family X).family ((upper selected body).family X).family).apply
    sectionValue).2.apply sub lifted (argument_at ((lower selected).change f) (lowerLift selected ambient f) _ _ _ fits))
  exact
    (congrArg (readBody selected body Y).apply
      (compact_probe ((lower selected).change f) ((upper selected body).change f)
        (lowerLift selected ambient f) sectionValue sub demand fits)).trans
      (congrArg (fun map => map.apply result) (change_reads body.endpoint (openedRead selected) f))

section Installed

open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next)
open SignatureNativePrefixProductBinderSections (positiveGraph boundSite_fresh)
open SignatureNativeCheckedPositiveProductHead (retainedDomain selectedBody bind earlier)

variable {motion : Motions body.endpoint} {boundary : Boundary body motion}
  (chosen : Declaration body motion boundary)

private abbrev originalGraph (Z : (next chosen).models.Obj) :=
  positiveGraph (retainedDomain selected chosen) (.decoded body.code) (selectedBody selected chosen) Z

private theorem originalFits (Z : (next chosen).models.Obj) {d : Nat} (point : (site.input.space Z.old).At d) :
    (lexicalForm selected body).formed.projection.apply ((originalGraph selected body chosen Z).value.apply point) =
      (site.chart Z.old).apply point :=
  congrArg (fun map => map.apply point) (originalGraph selected body chosen Z).over

/-- The function selected by the actual guarded positive-product head
    has a unique native compact product name at the same caller. -/
def installedProduct (Z : (next chosen).models.Obj) :
    Map (site.input.space Z.old) ((endpoint selected body ambient).family Z.old).family.total :=
  liftMap (literalLift selected body ambient Z.old) (Map.identityMap _)
    (originalGraph selected body chosen Z).value (originalFits selected body chosen Z)

theorem installedProduct_parameter (Z : (next chosen).models.Obj) :
    (installedProduct selected body ambient chosen Z).thenMap ((endpoint selected body ambient).family Z.old).family.projection =
      Map.identityMap (site.input.space Z.old) :=
  Map.equal_of_apply_eq fun point => (literalLift selected body ambient Z.old).lift_parameter
    _ _ (originalFits selected body chosen Z point)

/-- Reading the lifted function through the literal checked declaration
    yields exactly the fresh lexical slot produced by the compiler. -/
theorem installedProduct_fresh (Z : (next chosen).models.Obj) :
    (installedProduct selected body ambient chosen Z).thenMap (literalReader selected body ambient Z.old).value =
      ((bind selected chosen).chart Z).thenMap (Section.fresh (original := scope) (lexicalForm selected body)).term.name :=
  (Map.equal_of_apply_eq fun point => (literalLift selected body ambient Z.old).lift_value
    _ _ (originalFits selected body chosen Z point)).trans
    (boundSite_fresh (earlier selected chosen) (originalGraph selected body chosen) Z).symm

end Installed

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPositivePi
