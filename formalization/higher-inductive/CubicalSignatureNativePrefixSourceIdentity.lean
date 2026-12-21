import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureNativePrefixIdentityDisplays
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixSourceIdentity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureSurface.Binding (memberMeaning)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeDependentSortDisplays (fibrant classify decode_classify pack)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambientMap ambientLift ambient_universal ambient_value_at classify_decoded reindex_code)
open SignatureNativePrefixIdentityDisplays (relatives)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {site : Site P scope} {host : Host.{u}}

/-- The actual checked small code and its interpretation on the native index. -/
structure CodeRead (host : Host.{u}) (site : Site P scope) (written : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope written = some code
  index : Morphism site.input (indices P)
  agrees : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (carrier.obj X))

namespace CodeRead

variable {written : RawTerm} (read : CodeRead host site written)

abbrev kernel := Russell.decodeFibrant read.code.name

theorem relativeFamily (X : C.Obj) :
    read.kernel.reindex (site.chart X) = (fibrant (carrier.obj X)).reindex (read.index.map X) :=
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant (read.agrees X)).trans
      ((Russell.decodeFibrant_reindex _ _).symm.trans
        (congrArg (fun family => family.reindex (read.index.map X)) (decode_classify (carrier.obj X)))))

end CodeRead

/-- A checked endpoint retains its ordinary selection, actual value,
    fibre index and universal decoded payload. -/
structure Endpoint {written : RawTerm} (read : CodeRead host site written) (source : RawTerm) where
  inferred : Value scope.total
  checked : RawTerm.elaborate host scope source = some inferred
  member : MemberAt read.code.name
  selected : host.atMember read.code inferred = some member
  value : Morphism site.input (totals P)
  typed : ∀ X, (value.map X).thenMap (carrier.obj X).projection.value = read.index.map X
  payload : ∀ X,
    ((site.chart X).thenMap member.term.name).thenMap (Russell.decoded.reindexFamilyMap read.code.name).value =
    ((value.map X).thenMap (pack (carrier.obj X))).thenMap (Russell.classifyTotal (fibrant (carrier.obj X))).value

variable {written first last : RawTerm} (read : CodeRead host site written)
  (a : Endpoint read first) (b : Endpoint read last)

def meaning : MemberIdentity scope.total := memberMeaning a.member b.member

def sourceType : Term scope.total russellUniverse.{u} := Term.named (meaning read a b).code

theorem source_checks :
    RawTerm.code host scope (.memberIdentity written first last) = some (sourceType read a b) := by
  unfold RawTerm.code
  rw [RawTerm.elaborate]
  rw [a.checked, b.checked]
  rw [show (RawTerm.elaborate host scope written).bind SignatureKaposiKovacsSyntax.Host.asCode =
    some read.code from read.checked]
  simp only [Option.bind_eq_bind, Option.bind_some, a.selected, b.selected, Option.pure_def]
  rfl

def ends : Bool → Morphism site.input (totals P)
  | false => a.value
  | true => b.value

theorem typed (X : C.Obj) (side : Bool) :
    ((ends read a b side).map X).thenMap (carrier.obj X).projection.value = read.index.map X := by
  cases side
  · exact a.typed X
  · exact b.typed X

section Compare

variable (X : C.Obj)

private abbrev S := site.input.space X
private abbrev native := fibrant (carrier.obj X)
private abbrev chosen := (native (carrier := carrier) X).reindex (read.index.map X)
private abbrev nativeLine := SignatureNativePrefixIdentityDisplays.line X read.index (ends read a b) (typed read a b X)

private def pullShape :
    PathLine.LinePull (nativeLine read a b X) (Map.identityMap (S (site := site) X)) (read.index.map X) where
  line entry := (S (site := site) X).restrict entry CubeSub.weaken
  natural := restrict_weaken_lift (S (site := site) X)
  over entry := ((read.index.map X).natural entry CubeSub.weaken).symm

private abbrev chosenLine :=
  StrictSmallDisplayedPaths.namedLine (native (carrier := carrier) X) (nativeLine read a b X)
    (Map.identityMap _) (read.index.map X) (pullShape read a b X) rfl

private theorem nativeCode :
    (SmallDisplayedPaths.fibrant (chosen read X) (chosenLine read a b X)).classify =
      SignatureNativePrefixIdentityDisplays.code X read.index (ends read a b) (typed read a b X) :=
  congrArg Fibrant.classify
    ((SmallDisplayedPaths.fibrant (native (carrier := carrier) X) (nativeLine read a b X)).reindex_identity.symm.trans
      (StrictSmallDisplayedPaths.reindex_named_fibrant (native (carrier := carrier) X) (nativeLine read a b X)
        (Map.identityMap _) (read.index.map X) (pullShape read a b X) rfl)).symm

private theorem chosen_end_universal {d : Nat} (point : (S (site := site) X).At d) (side : Bool) :
    (Russell.classifyTotal (chosen read X)).value.apply ((chosenLine read a b X).endpoint side |>.apply point) =
      (Russell.classifyTotal (native (carrier := carrier) X)).value.apply
        ((nativeLine read a b X).endpoint side |>.apply point) := by
  let found := ((chosenLine read a b X).endpoint side).apply point
  let selected := ambientMap (native (carrier := carrier) X) (chosen read X) (read.index.map X) rfl
  have before : (Russell.classifyTotal (chosen read X)).value.apply found =
      (Russell.classifyTotal (native (carrier := carrier) X)).value.apply (selected.value.apply found) :=
    (congrArg (fun map => map.apply found)
      (ambient_universal (native (carrier := carrier) X) (chosen read X) (read.index.map X) rfl)).symm
  exact before.trans (congrArg (Russell.classifyTotal (native (carrier := carrier) X)).value.apply
    ((pullShape read a b X).endpoint_maps selected
      (ambientLift (native (carrier := carrier) X) (chosen read X) (read.index.map X) rfl) side point))

private theorem source_end_universal {d : Nat} (point : (S (site := site) X).At d) (side : Bool) :
    (Russell.classifyTotal (chosen read X)).value.apply ((chosenLine read a b X).endpoint side |>.apply point) =
      (Russell.classifyTotal read.kernel).value.apply
        ((meaning read a b).line.endpoint side |>.apply ((site.chart X).apply point)) := by
  refine (chosen_end_universal read a b X point side).trans ?_
  rw [classify_decoded]
  cases side with
  | false => exact (congrArg (fun name => name.apply point) (a.payload X)).symm
  | true => exact (congrArg (fun name => name.apply point) (b.payload X)).symm

private theorem source_endpoint {d : Nat} (point : (S (site := site) X).At d) (side : Bool) :
    (ambientMap read.kernel (chosen read X) (site.chart X) (read.relativeFamily X)).value.apply
      (((chosenLine read a b X).endpoint side).apply point) =
      ((meaning read a b).line.endpoint side).apply ((site.chart X).apply point) := by
  apply ambient_value_at
  · exact (congrArg (site.chart X).apply
      (((chosenLine read a b X).endpoint_at side point).trans (restrict_weaken_close _ point side))).trans
      ((((meaning read a b).line.endpoint_at side ((site.chart X).apply point)).trans
        (restrict_weaken_close _ ((site.chart X).apply point) side)).symm)
  · exact source_end_universal read a b X point side

/-- The checked member-identity code is exactly the classifier of the
    native relative input. Its chosen composition is included in the equality. -/
theorem code_agrees :
    (site.chart X).thenMap (sourceType read a b).name =
      SignatureNativePrefixIdentityDisplays.code X read.index (ends read a b) (typed read a b X) := by
  have named := reindex_code read.kernel (chosen read X) (meaning read a b).line (chosenLine read a b X)
    (site.chart X) (site.chart X) (read.relativeFamily X) (fun point => ((site.chart X).natural point CubeSub.weaken).symm)
    (source_endpoint read a b X)
  exact named.symm.trans (nativeCode read a b X)

private abbrev sourceDisplay := Russell.decodeFibrant (sourceType read a b).name

private abbrev targetDisplay :=
  SignatureNativePrefixIdentityDisplays.family X read.index (ends read a b) (typed read a b X)

theorem decoded_agrees : (sourceDisplay read a b).reindex (site.chart X) = targetDisplay read a b X :=
  (Russell.decodeFibrant_reindex _ _).trans ((congrArg Russell.decodeFibrant (code_agrees read a b X)).trans
    (SignatureNativePrefixIdentityDisplays.code_reads X read.index (ends read a b) (typed read a b X)))

end Compare

variable {Y : Presheaf.{u+1}} {F G : Fibrant.{u+1,u} Y}

private def retag (same : F = G) : Map F.family.total G.family.total :=
  same ▸ Map.identityMap _

private theorem retag_over (same : F = G) :
    (retag same).thenMap G.family.projection = F.family.projection := by
  cases same
  rfl

private theorem retag_cancel (same : F = G) :
    (retag same).thenMap (retag same.symm) = Map.identityMap _ := by
  cases same
  rfl

variable (X : C.Obj)

def nativeArity : Shape P :=
  SignatureNativePrefixIdentityInputs.identityArity (projection P) read.index (ends read a b)

def prior : Morphism (nativeArity read a b) site.input :=
  SignatureNativePrefixIdentityInputs.parameter (projection P) read.index (ends read a b)

def proofAtSite : Map ((nativeArity read a b).space X)
    ((sourceDisplay read a b).reindex (site.chart X)).family.total :=
  (SignatureNativePrefixIdentityDisplays.literalIso X read.index (ends read a b) (typed read a b X)).forward.thenMap
    (retag (decoded_agrees read a b X).symm)

private theorem localProof_over :
    (proofAtSite read a b X).thenMap ((sourceDisplay read a b).reindex (site.chart X)).family.projection =
      (prior read a b).map X :=
  (congrArg (SignatureNativePrefixIdentityDisplays.literalIso X read.index (ends read a b) (typed read a b X)).forward.thenMap
    (retag_over (decoded_agrees read a b X).symm)).trans
      (SignatureNativePrefixIdentityDisplays.reads_projection X read.index (ends read a b) (typed read a b X))

/-- Read a full proof in the reindexed lexical display into the original native carrier. -/
def sourceLine : Map ((sourceDisplay read a b).reindex (site.chart X)).family.total
    (PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths.paths
      (carrier.obj X).total.family.total) :=
  (retag (decoded_agrees read a b X)).thenMap
    (SignatureNativePrefixIdentityDisplays.proofLine X read.index (ends read a b) (typed read a b X))

/-- Comparing the actual source proof with the native relative argument is exact
    on all generalized probes and reads the entire line. -/
theorem reads_source_line :
    (proofAtSite read a b X).thenMap (sourceLine read a b X) =
      (SignatureNativePrefixIdentityInputs.line (projection P) read.index (ends read a b)).map X := by
  have cancels := retag_cancel (decoded_agrees read a b X).symm
  apply Map.equal_of_apply_eq
  intro d point
  let readback := SignatureNativePrefixIdentityDisplays.literalIso X read.index (ends read a b) (typed read a b X)
  let whole := SignatureNativePrefixIdentityDisplays.proofLine X read.index (ends read a b) (typed read a b X)
  exact (congrArg whole.apply (congrArg (fun move => move.apply (readback.forward.apply point)) cancels)).trans
    (SignatureNativePrefixIdentityDisplays.reads_proof X read.index (ends read a b) (typed read a b X) point)

private def chart : Map ((nativeArity read a b).space X) (scope.decoded (sourceType read a b)).total :=
  (proofAtSite read a b X).thenMap ((sourceDisplay read a b).family.reindexFamilyMap (site.chart X)).value

theorem chart_reads_parameter :
    (chart read a b X).thenMap (sourceDisplay read a b).family.projection =
      ((prior read a b).map X).thenMap (site.chart X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let lift := ((sourceDisplay read a b).family.reindexFamilyMap (site.chart X))
  exact (lift.over ((proofAtSite read a b X).apply point)).trans
    (congrArg (site.chart X).apply (congrArg (fun move => move.apply point) (localProof_over read a b X)))

/-- A written identity domain is bound by its generated relative arity
    once the original code and both checked member readings agree. -/
def binder : Site P (scope.decoded (sourceType read a b)) where
  input := nativeArity read a b
  generated := SignatureNativePrefixExactExpressions.relative (projection P) read.index (ends read a b)
    site.generated .total .index
  parameter := (prior read a b).thenMap site.parameter
  chart := chart read a b
  over X := (congrArg (fun name => name.thenMap scope.parameters) (chart_reads_parameter read a b X)).trans
    (congrArg ((prior read a b).map X).thenMap (site.over X))

theorem binder_checks :
    RawTerm.code host scope (.memberIdentity written first last) = some (sourceType read a b) :=
  source_checks read a b


end
end NatCubical.Glue.Sections.SignatureNativePrefixSourceIdentity
