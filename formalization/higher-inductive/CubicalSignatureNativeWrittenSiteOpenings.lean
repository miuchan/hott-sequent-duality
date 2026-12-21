import CubicalSignatureNativeWrittenBoundarySubstitution

namespace NatCubical.Glue.Sections.SignatureNativeWrittenSiteOpenings

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRecursiveSignatureReplay (underDecoded CodeReplay)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixArityLimits (lift lift_left lift_right square)
open SignatureNativePrefixExternalBindings (externalMap externalProjection oldInput newParameter binding_square)
open SignatureNativePrefixExpressions (Morphism indices projection)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeWrittenBoundarySubstitution (SiteChange)
open SignatureLocatedSourceReindex (decodedSquare)
open SignatureBasedSourceReindex (decoded_map_read)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {old next : Scope.{u}} {move : ScopeChange old next}
  {firstSite : Site P.paths old} {nextSite : Site P.paths next} (sites : SiteChange move firstSite nextSite)

section External

variable (domain : Fibrant.{u+1,u} old.base)

private abbrev oldProjection := oldInput firstSite.parameter domain
private abbrev nextProjection := oldInput nextSite.parameter (move.nextExternal domain)
private abbrev newSlot := newParameter nextSite.parameter (move.nextExternal domain)
private abbrev slotMove := (domain.family.reindexFamilyMap move.base).value
private abbrev outer : Morphism (nextSite.externalBinder (move.nextExternal domain)).input firstSite.input :=
  (nextProjection (nextSite := nextSite) (move := move) domain).thenMap sites.arity
private abbrev slot : Morphism (nextSite.externalBinder (move.nextExternal domain)).input
    (SignatureNativePrefixExpressions.external P.paths domain.family.total) :=
  (newSlot (nextSite := nextSite) (move := move) domain).thenMap (externalMap (slotMove (move := move) domain))

private theorem external_square (X : P.models.Obj) :
    ((outer sites domain).map X).thenMap (firstSite.parameter.map X) =
      ((slot (nextSite := nextSite) (move := move) domain).map X).thenMap domain.family.projection := by
  have parameter := congrArg ((nextProjection (nextSite := nextSite) (move := move) domain).map X).thenMap
    (sites.parameter X)
  have binding := congrArg (fun map => map.thenMap move.base)
    (binding_square nextSite.parameter (move.nextExternal domain) X)
  have over : (slotMove (move := move) domain).thenMap domain.family.projection =
      (move.nextExternal domain).family.projection.thenMap move.base :=
    Map.equal_of_apply_eq fun point => (domain.family.reindexFamilyMap move.base).over point
  exact parameter.trans (binding.trans
    (congrArg ((newSlot (nextSite := nextSite) (move := move) domain).map X).thenMap over.symm))

/-- The site map on the actual external opening keeps the original
    argument and transports the newly bound external slot by its pullback. -/
def externalArity :
    Morphism (nextSite.externalBinder (move.nextExternal domain)).input (firstSite.externalBinder domain).input :=
  lift firstSite.parameter (externalProjection domain) (outer sites domain)
    (slot (nextSite := nextSite) (move := move) domain) (external_square sites domain)

theorem external_old (X : P.models.Obj) :
    ((externalArity sites domain).map X).thenMap ((oldProjection (firstSite := firstSite) domain).map X) =
      ((nextProjection (nextSite := nextSite) (move := move) domain).map X).thenMap (sites.arity.map X) :=
  lift_left firstSite.parameter (externalProjection domain) _ _ (external_square sites domain) X

theorem external_slot (X : P.models.Obj) :
    ((externalArity sites domain).map X).thenMap ((firstSite.externalBinder domain).parameter.map X) =
      ((nextSite.externalBinder (move.nextExternal domain)).parameter.map X).thenMap (slotMove (move := move) domain) :=
  lift_right firstSite.parameter (externalProjection domain) _ _ (external_square sites domain) X

/-- Extend the actual two-zone SiteChange through an external binder,
    with the lexical chart determined by its two original projections. -/
def underExternal : SiteChange (move.underExternal domain) (firstSite.externalBinder domain)
    (nextSite.externalBinder (move.nextExternal domain)) where
  arity := externalArity sites domain
  parameter := external_slot sites domain
  lexical X := by
    let incoming := (nextSite.externalBinder (move.nextExternal domain)).chart X
    let original := (firstSite.externalBinder domain).chart X
    let arityMap := (externalArity sites domain).map X
    have sameOld : (incoming.thenMap (move.totalComparison domain).value).thenMap (domain.reindex old.parameters).family.projection =
        (arityMap.thenMap original).thenMap (domain.reindex old.parameters).family.projection := by
      have projection : (move.totalComparison domain).value.thenMap (domain.reindex old.parameters).family.projection =
          ((move.nextExternal domain).reindex next.parameters).family.projection.thenMap move.rename.change :=
        Map.equal_of_apply_eq fun point => (move.totalComparison domain).over point
      have first := congrArg incoming.thenMap projection
      have opened := congrArg (fun map => map.thenMap move.rename.change)
        (nextSite.external_chart_old (move.nextExternal domain) X)
      have lexical := congrArg ((nextProjection (nextSite := nextSite) (move := move) domain).map X).thenMap (sites.lexical X)
      have oldArg := congrArg (fun map => map.thenMap (firstSite.chart X)) (external_old sites domain X).symm
      have oldChart := congrArg arityMap.thenMap (firstSite.external_chart_old domain X).symm
      exact first.trans (opened.trans (lexical.trans (oldArg.trans oldChart)))
    have sameSlot : (incoming.thenMap (move.totalComparison domain).value).thenMap
          (domain.family.reindexFamilyMap old.parameters).value =
        (arityMap.thenMap original).thenMap (domain.family.reindexFamilyMap old.parameters).value := by
      have first := congrArg incoming.thenMap (move.parameters_afterExternal domain).symm
      have moved := congrArg (fun map => map.thenMap (slotMove (move := move) domain))
        ((nextSite.externalBinder (move.nextExternal domain)).over X)
      have oldSlot := external_slot sites domain X
      have oldChart := congrArg arityMap.thenMap ((firstSite.externalBinder domain).over X).symm
      exact first.trans (moved.trans (oldSlot.symm.trans oldChart))
    apply Map.equal_of_apply_eq
    intro d point
    exact (domain.family.reindexLift old.parameters).ext
      (congrArg (fun map => map.apply point) sameOld) (congrArg (fun map => map.apply point) sameSlot)

end External

section Positive

variable {source target : Host.{u}} {written : RawTerm} (first : CodeRead source firstSite written)
variable {nextCode : Term next.total russellUniverse.{u}}
    (checked : RawTerm.code target next (term move.rename.index written) = some nextCode)
    (names : nextCode.name = move.rename.change.thenMap first.code.name)

/-- Rechecking the original positive domain needs only the moved native
    code name. Its index is the actual old index after substitution. -/
def positiveCode : CodeRead target nextSite (term move.rename.index written) where
  code := nextCode
  checked := checked
  index := sites.arity.thenMap first.index
  agrees X := (congrArg (nextSite.chart X).thenMap names).trans
    ((congrArg (fun map => map.thenMap first.code.name) (sites.lexical X)).trans
      (congrArg (sites.arity.map X).thenMap (first.agrees X)))

abbrev oldPositive := firstSite.positiveBinder first.code first.index first.agrees
abbrev nextPositive := nextSite.positiveBinder nextCode (positiveCode sites first checked names).index
  (positiveCode sites first checked names).agrees

private abbrev nextIndex := (positiveCode sites first checked names).index

private def positiveArity :
    Morphism (nextPositive sites first checked names).input (oldPositive first).input :=
  lift first.index (projection P.paths)
    (((nextSite.selectedOld (nextIndex sites first checked names))).thenMap sites.arity)
    (nextSite.selectedMember (nextIndex sites first checked names))
    (square (nextIndex sites first checked names) (projection P.paths))

theorem positive_old (X : P.models.Obj) :
    ((positiveArity sites first checked names).map X).thenMap ((firstSite.selectedOld first.index).map X) =
      ((nextSite.selectedOld (nextIndex sites first checked names)).map X).thenMap (sites.arity.map X) :=
  lift_left first.index (projection P.paths) _ _ (square (nextIndex sites first checked names) (projection P.paths)) X

theorem positive_member (X : P.models.Obj) :
    ((positiveArity sites first checked names).map X).thenMap ((firstSite.selectedMember first.index).map X) =
      (nextSite.selectedMember (nextIndex sites first checked names)).map X :=
  lift_right first.index (projection P.paths) _ _ (square (nextIndex sites first checked names) (projection P.paths)) X

private theorem square_payload {S T : Context.{u}} (f : Map T S)
    (earlier : Term S russellUniverse.{u}) (moved : Term T russellUniverse.{u})
    (same : moved.name = f.thenMap earlier.name) :
    (decodedSquare earlier moved same).value.thenMap (Russell.decoded.reindexFamilyMap earlier.name).value =
      (Russell.decoded.reindexFamilyMap moved.name).value := by
  rcases moved with ⟨name, expr⟩
  change name = _ at same
  subst name
  exact decoded_map_read f earlier.name

/-- Extend the site map through the genuine positive pullback, keeping
    the same actual recursive member and checked external parameter. -/
def underPositive :
    SiteChange (underDecoded move first.code nextCode names) (oldPositive first) (nextPositive sites first checked names) where
  arity := positiveArity sites first checked names
  parameter X :=
    (congrArg (fun map => map.thenMap (firstSite.parameter.map X)) (positive_old sites first checked names X)).trans
      (congrArg ((nextSite.selectedOld (nextIndex sites first checked names)).map X).thenMap (sites.parameter X))
  lexical X := by
    let oldBinder := oldPositive first
    let nextBinder := nextPositive sites first checked names
    let link := (positiveArity sites first checked names).map X
    let nextRead := positiveCode sites first checked names
    let square := decodedSquare first.code nextCode names
    have oldSquare : ((nextBinder.chart X).thenMap square.value).thenMap (Russell.decodeFibrant first.code.name).family.projection =
        (link.thenMap (oldBinder.chart X)).thenMap (Russell.decodeFibrant first.code.name).family.projection := by
      have projection : square.value.thenMap (Russell.decodeFibrant first.code.name).family.projection =
          (Russell.decodeFibrant nextCode.name).family.projection.thenMap move.rename.change :=
        Map.equal_of_apply_eq fun point => square.over point
      have firstProjection := congrArg (nextBinder.chart X).thenMap projection
      have nextProjection := congrArg (fun map => map.thenMap move.rename.change)
        (nextSite.positive_chart_old nextCode nextRead.index nextRead.agrees X)
      have lexical := congrArg ((nextSite.selectedOld nextRead.index).map X).thenMap (sites.lexical X)
      have argument := congrArg (fun map => map.thenMap (firstSite.chart X)) (positive_old sites first checked names X).symm
      have original := congrArg link.thenMap (firstSite.positive_chart_old first.code first.index first.agrees X).symm
      exact firstProjection.trans (nextProjection.trans (lexical.trans (argument.trans original)))
    have sameValue : ((nextBinder.chart X).thenMap square.value).thenMap
          (Russell.decoded.reindexFamilyMap first.code.name).value =
        (link.thenMap (oldBinder.chart X)).thenMap (Russell.decoded.reindexFamilyMap first.code.name).value := by
      have firstPayload := congrArg (nextBinder.chart X).thenMap (square_payload move.rename.change first.code nextCode names)
      have nextPayload := nextSite.positive_chart_payload nextCode nextRead.index nextRead.agrees X
      have oldPayload := congrArg link.thenMap (firstSite.positive_chart_payload first.code first.index first.agrees X).symm
      have same := congrArg (fun map => (map.thenMap (SignatureNativeDependentSortDisplays.pack (P.carrier.obj X))).thenMap
        (Russell.classifyTotal (SignatureNativeDependentSortDisplays.fibrant (P.carrier.obj X))).value)
        (positive_member sites first checked names X).symm
      exact firstPayload.trans (nextPayload.trans (same.trans oldPayload))
    apply Map.equal_of_apply_eq
    intro d point
    exact (Russell.decoded.reindexLift first.code.name).ext
      (congrArg (fun map => map.apply point) oldSquare) (congrArg (fun map => map.apply point) sameValue)

end Positive

end
end NatCubical.Glue.Sections.SignatureNativeWrittenSiteOpenings
