import CubicalSignatureNativeCheckedTorusPointSync
import CubicalSignatureNativeCheckedTorusLoopSync
import CubicalSignatureNativeCheckedTorusLoopNormalize
import CubicalSignatureNativeDeclaredLoopLexical

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSynchronization

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedPointedDisplays (point point_over)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusPointSync (Read native_point_payload point_by_observation)
open SignatureNativeCheckedTorusLoopSync (first_payload second_payload)
open SignatureNativeCheckedTorusPrefix (admitted)
open SignatureNativePrefixGuardedEndpointSource (bind_old fresh fresh_checks freshCode formed finish)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeDeclaredLoopLexical (whole_of_observation)
open SignatureNativeCheckedTorusFifthLocal (prefixAt)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary nativeSynchronous family_exact)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
    (host : Host.{u}) (converts : Reflexive host) (X : (installed site host converts).models.Obj)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

set_option maxHeartbeats 160000 in
theorem point_payload :
    (actualChart site host converts X).thenMap (observeMember (checkedReader site host converts).point) =
      (point site host X.old.old).thenMap (Russell.classifyTotal X.old.old.old.family).value := by
  have exactRead := native_point_payload site host converts X
  exact exactRead

/-- The local checked point and the original stored point have the
    same whole map in the chosen native display. -/
abbrev point_sync :=
  let read := checkedReader site host converts
  let chart := actualChart site host converts X
  let visible := nativeBoundary site host converts X
  let family := family_exact visible read chart (chosen_family site host converts X)
  point_by_observation read chart visible.family (point site host X.old.old) family
    (point_over site host X.old.old)
    (fun probe => congrArg (fun name => name.apply probe) (point_payload site host converts X))

private theorem chart_from_pair {A Γ : Context.{u}} {host : Host.{u}} {scope : Scope.{u}}
    (reader : PrefixRead host scope) (current : Map A scope.total)
    (previous : Map A Γ) {previousCode : Map Γ russellUniverse.{u}} (original : MemberAt previousCode)
    (names : (current.thenMap reader.domain.name, current.thenMap (observeMember reader.point)) =
      (previous.thenMap previousCode, previous.thenMap (observeMember original))) :
    MemberChart previous original (prefixAt current reader).after.point :=
  let localCharts := (prefixAt current reader).point
  ⟨localCharts.code_exact.trans (congrArg Prod.fst names),
    localCharts.observed.trans (congrArg Prod.snd names)⟩

private abbrev pointType := (SignatureNativeCheckedPointedUniverse.freshTree site host).evaluate
private abbrev loopDecl := SignatureNativeCheckedPointedLoop.declaration site host (admitted site host converts)
private abbrev loopType := SignatureNativeCheckedPointedLoop.loopCode site host (admitted site host converts)
private abbrev secondDecl := SignatureNativeCheckedTorusPrefix.declaration site host converts
private abbrev secondType := SignatureNativeCheckedTorusPrefix.loopCode site host converts
private abbrev pointScope := finish (old := P.adjoinUniverse site.input) (pointType site host)
private abbrev sinceFirst := ScopeWeakening.bind (pointScope site host) (formed (loopType site host converts))
private abbrev sinceSecond := ScopeWeakening.bind (finish (loopType site host converts)) (formed (secondType site host converts))

private abbrev freshPoint : Read host (pointScope site host) 0 :=
  ⟨freshCode (old := P.adjoinUniverse site.input) (pointType site host),
    fresh (old := P.adjoinUniverse site.input) (pointType site host),
    fresh_checks (old := P.adjoinUniverse site.input) (pointType site host)⟩

private abbrev shiftedOnce := (freshPoint site host).shift (sinceFirst site host converts)
private abbrev shiftedTwice := (shiftedOnce site host converts).shift (sinceSecond site host converts)

private abbrev atPoint := (SignatureNativeCheckedPointedUniverse.finish site host).chart X.old.old
private abbrev atFirst := (SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)).chart X.old
private abbrev atSecond := actualChart site host converts X

private abbrev livePoint : Read host (finish (secondType site host converts)) 2 :=
  ⟨(checkedReader site host converts).domain.name, (checkedReader site host converts).point,
    (checkedReader site host converts).pointAt⟩

private abbrev firstPoint := SignatureNativeCheckedPointedLoop.endpointRead site host (admitted site host converts)
private abbrev secondPoint := SignatureNativeCheckedTorusPrefix.pointRead site host converts

private theorem to_third :
    (livePoint site host converts).atChart (atSecond site host converts X) =
      (shiftedOnce site host converts).atChart (atFirst site host converts X) :=
  (Read.same_chart (livePoint site host converts) (shiftedTwice site host converts) (atSecond site host converts X)).trans
    ((shiftedOnce site host converts).shift_at (sinceSecond site host converts)
      (atFirst site host converts X) (atSecond site host converts X) (bind_old (secondDecl site host converts) X))

/-- The fourth declaration's original selected point and the final local
    point have equal evaluated code and complete member observations. -/
abbrev second_point_chart :=
  let member := secondPoint site host converts
  let compared := (to_third site host converts X).trans
    ((shiftedOnce site host converts).conversion_at member.checked member.selected (atFirst site host converts X))
  chart_from_pair (checkedReader site host converts) (atSecond site host converts X)
    (atFirst site host converts X) member.member compared

/-- The third declaration's original selected point and the final local
    point agree after passing both retained binders. -/
abbrev first_point_chart :=
  let member := firstPoint site host converts
  let drops := (freshPoint site host).shift_at (sinceFirst site host converts)
    (atPoint site host converts X) (atFirst site host converts X) (bind_old (loopDecl site host converts) X.old)
  let birth := (freshPoint site host).conversion_at member.checked member.selected (atPoint site host converts X)
  let compared := (to_third site host converts X).trans (drops.trans birth)
  chart_from_pair (checkedReader site host converts) (atSecond site host converts X)
    (atPoint site host converts X) member.member compared

private abbrev localReader := (prefixAt (actualChart site host converts X) (checkedReader site host converts)).after
private abbrev firstDomain := SignatureNativeCheckedPointedLoop.code site host
private abbrev firstMotion := SignatureNativeCheckedPointedLoop.motion site host
private abbrev secondDomain := SignatureNativeCheckedTorusPrefix.universeRead site host converts
private abbrev secondMotion := (SignatureNativeCheckedTorusPrefix.pointData site host converts).motions

private abbrev first_local_payload :=
  let compare := (prefixAt (actualChart site host converts X) (checkedReader site host converts)).loops false
  compare.observed.trans (first_payload site host converts X)

private abbrev second_local_payload :=
  let compare := (prefixAt (actualChart site host converts X) (checkedReader site host converts)).loops true
  compare.observed.trans (second_payload site host converts X)

/-- The third lexical proof decodes to the original declared loop. -/
abbrev first_whole :=
  whole_of_observation (firstDomain site host) (firstMotion site host) (firstPoint site host converts) X.old
    (localReader site host converts X).point (first_point_chart site host converts X)
    ((localReader site host converts X).loop false) (first_local_payload site host converts X)

/-- The fourth lexical proof decodes to the original declared loop. -/
abbrev second_whole :=
  whole_of_observation (secondDomain site host converts) (secondMotion site host converts)
    (secondPoint site host converts) X (localReader site host converts X).point (second_point_chart site host converts X)
    ((localReader site host converts X).loop true) (second_local_payload site host converts X)

open SignatureNativeCheckedTorusLoopNormalize (firstFamily_eq firstLine first_normalized)
open SignatureNativeCheckedTorusLoops (firstLoop secondLoop secondLoop_path secondPath)
open SignatureNativeTorusJTransport (loopName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

private theorem through_retag {A : Context.{u}} {F G H : Fibrant.{u+1,u} A} (first : F = G) (next : G = H)
    (source : Map A (paths F.family.total)) (middle : Map A (paths G.family.total)) (target : Map A (paths H.family.total))
    (read : source.thenMap (applyPaths (readSame first.symm)) = middle)
    (normalized : middle.thenMap (applyPaths (readSame next.symm)) = target) :
    source.thenMap (applyPaths (readSame (first.trans next).symm)) = target := by
  cases first
  cases next
  exact read.trans normalized

private abbrev firstDisplay :=
  (congrArg Russell.decodeFibrant (first_point_chart site host converts X).code_exact).trans
    ((firstDomain site host).decodes X.old.old).symm

/-- Match the local third-slot proof to the whole first loop read over
    the common native family. -/
abbrev first_sync :=
  through_retag (firstDisplay site host converts X) (firstFamily_eq site host converts X)
    (loopName (localReader site host converts X) false)
    (firstLine site host converts X) (firstLoop site host converts X).pathMap
    (first_whole site host converts X) (first_normalized site host converts X).symm

open SignatureNativeCheckedTorusPrefix (universeRead universe_endpoint pointData pointRead)
open SignatureNativeCheckedLoopDisplays (displayed)
open SignatureKaposiKovacsSyntax (RawTerm)

open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember meaning)

private abbrev declaredLine {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
    {site : Site P.paths scope} {written point : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
    (atPoint : SelectedMember code motion point) {naming : Naming code.endpoint motion}
    {boundary : Boundary (meaning code motion atPoint atPoint) (meaningPaths code motion atPoint atPoint naming).1}
    (X : Model boundary.rule) : Map (site.input.space X.old) (paths (code.endpoint.family X.old).family.total) :=
  SignatureNativeDeclaredLoopRead.whole code motion atPoint X

private abbrev normalizeLine {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
    {site : Site P.paths scope} {written point : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
    (atPoint : SelectedMember code motion point) {naming : Naming code.endpoint motion}
    {boundary : Boundary (meaning code motion atPoint atPoint) (meaningPaths code motion atPoint atPoint naming).1}
    (X : Model boundary.rule) {out : Fibrant.{u+1,u} (site.input.space X.old)}
    (family : code.endpoint.family X.old = out) :=
  (declaredLine code motion atPoint X).thenMap (applyPaths (readSame family.symm))

attribute [local irreducible] SignatureNativeCheckedTorusPrefix.universeRead
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.pointRead
attribute [local irreducible] SignatureNativeDeclaredLoopRead.whole
attribute [local irreducible] SignatureNativePrefixCodeLineEndpointPaths.readSame
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.pointData

private abbrev secondFamily_eq :=
  (congrArg (fun entry => entry.family X.old) (universe_endpoint site host converts)).trans
    (displayed site host X.old.old)

private abbrev priorSite := SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)

private def secondParameter :
    Map (site.input.space (display site host converts X).old) ((priorSite site host converts).input.space X.old) :=
  ⟨fun probe => probe, fun _ _ => rfl⟩

private abbrev secondLine :=
  normalizeLine
    (site := priorSite site host converts)
    (boundary := SignatureNativeCheckedTorusPrefix.boundary site host converts)
    (universeRead site host converts) (pointData site host converts).motions (pointRead site host converts) X
    (secondFamily_eq site host converts X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- At an arbitrary cube, the fourth declaration's original whole
    line is read through the exact shared-display cast. -/
private theorem second_normalized {d : Nat} (probe : (site.input.space (display site host converts X).old).At d) :
    ((secondLoop site host converts X).pathMap).apply probe =
      (secondLine site host converts X).apply ((secondParameter site host converts X).apply probe) := by
  rw [secondLoop_path]
  unfold SignatureNativeCheckedTorusLoops.secondPath
  rfl

private abbrev secondDeclared :=
  declaredLine
    (site := priorSite site host converts)
    (boundary := SignatureNativeCheckedTorusPrefix.boundary site host converts)
    (universeRead site host converts) (pointData site host converts).motions (pointRead site host converts) X

private abbrev secondDisplay :=
  (congrArg Russell.decodeFibrant (second_point_chart site host converts X).code_exact).trans
    ((secondDomain site host converts).decodes X.old).symm

private theorem second_normalized_map :
    (secondDeclared site host converts X).thenMap (applyPaths (readSame (secondFamily_eq site host converts X).symm)) =
      (secondLoop site host converts X).pathMap :=
  Map.equal_of_apply_eq fun probe => (second_normalized site host converts X probe).symm

/-- Match the local fourth-slot proof to the whole second loop read
    over the common native family. -/
abbrev second_sync :=
  through_retag (secondDisplay site host converts X) (secondFamily_eq site host converts X)
    (loopName (localReader site host converts X) true)
    (secondDeclared site host converts X) (secondLoop site host converts X).pathMap
    (second_whole site host converts X) (second_normalized_map site host converts X)

/-- The native four-declaration carrier supplies the actual selected point
    and both entire original loops at every evaluated lexical site. -/
theorem native_sync : nativeSynchronous site host converts X where
  point := point_sync site host converts X
  loops side := by
    cases side
    · exact first_sync site host converts X
    · exact second_sync site host converts X

section Transport

open SignatureNativeCheckedTorusFifthCoherentTransport (nativeForward nativeForwardComparison)
open SignatureNativeCheckedTorusProofNames (RawSectionAt)

variable {X} {Y : (installed site host converts).models.Obj} (f : (installed site host converts).models.Hom X Y)
  (raw : RawSectionAt (checkedReader site host converts) (actualChart site host converts X))

/-- The independently checked fifth proof transports along every
    native four-declaration arrow at the original exterior arity. -/
abbrev transport := nativeForward site host converts f (native_sync site host converts X) (native_sync site host converts Y) raw

/-- The whole protected comparison accompanying native transport. -/
abbrev transportComparison {d : Nat} (probe : (site.input.space (display site host converts X).old).At d) :=
  nativeForwardComparison site host converts f (native_sync site host converts X) (native_sync site host converts Y) raw probe

end Transport

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSynchronization
