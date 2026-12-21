import CubicalSignatureNativeCheckedTorusFifthCoherentTransport

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPointSync

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalChartReindex (MemberChart observeMember eraseCore_weaken_member)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeCheckedTorusFifthLocal (prefixAt)
open SignatureNativeCheckedTorusFifthCoherentTransport (Boundary Synchronous family_exact nativeBoundary)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixGuardedEndpointSource (bind_old fresh fresh_checks fresh_reads)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusPrefix (installed admitted)
open SignatureNativeCheckedPointedDisplays (point chosenFamily)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A successful variable observation retaining the original core member
    rather than an independently stipulated member at the same type. -/
structure Read (host : Host.{u}) (scope : Scope.{u}) (slot : Nat) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  returns : (RawTerm.elaborate host scope (.variable slot)).bind Value.eraseCore = some (.member code member)

private def observed {Γ : Context.{u}} : Synthesized Γ → Option (Map Γ Russell.decoded.{u}.total)
  | .member _ value => some (observeMember value)
  | _ => none

theorem Read.same {host : Host.{u}} {scope : Scope.{u}} {slot : Nat} (first next : Read host scope slot) :
    observeMember first.member = observeMember next.member :=
  Option.some.inj (congrArg (fun got => got.bind observed) (first.returns.symm.trans next.returns))

private theorem Read.exists_shift {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (first : Read host scope slot) (weakens : ScopeWeakening scope next) :
    ∃ nextRead : Read host next (slot + weakens.offset), MemberChart weakens.map first.member nextRead.member := by
  obtain ⟨actual, lookup, stored⟩ := Option.bind_eq_some_iff.mp first.returns
  obtain ⟨code, member, read, compare⟩ := eraseCore_weaken_member weakens.map stored
  refine ⟨⟨code, member, Option.bind_eq_some_iff.mpr ⟨actual.weaken weakens.map, ?_, read⟩⟩, compare⟩
  exact (weakens.locals slot).trans (congrArg (Option.map (Value.weaken weakens.map)) lookup)

def Read.shift {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (first : Read host scope slot) (weakens : ScopeWeakening scope next) : Read host next (slot + weakens.offset) :=
  Classical.choose (first.exists_shift weakens)

theorem Read.shift_chart {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (first : Read host scope slot) (weakens : ScopeWeakening scope next) :
    MemberChart weakens.map first.member (first.shift weakens).member :=
  Classical.choose_spec (first.exists_shift weakens)

private theorem classify_retag {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same.symm).thenMap (Russell.classifyTotal G).value = (Russell.classifyTotal F).value := by
  cases same
  rfl

private theorem projects_retag {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same.symm).thenMap G.family.projection = F.family.projection := by
  cases same
  rfl

/-- A section in an evaluated display is determined by the universal
    observation of the original selected point and its section equation. -/
theorem point_by_observation {A : Context.{u}} {host : Host.{u}} {scope : Scope.{u}}
    (reader : PrefixRead host scope) (chart : Map A scope.total)
    (F : Fibrant.{u+1,u} A) (p : Map A F.family.total)
    (retag : Russell.decodeFibrant (prefixAt chart reader).after.domain.name = F)
    (over : p.thenMap F.family.projection = Map.identityMap A)
    (sees : ∀ {d : Nat} (probe : A.At d),
      (observeMember reader.point).apply (chart.apply probe) = (Russell.classifyTotal F).value.apply (p.apply probe)) :
    (data (prefixAt chart reader).after).point.thenMap (readSame retag.symm) =
      p := by
  let localRead := (prefixAt chart reader).after
  let value := localRead.point
  apply Map.equal_of_apply_eq
  intro d probe
  apply (Russell.classifyLift F).ext
  · exact (congrArg (fun name => name.apply (value.term.name.apply probe)) (projects_retag retag)).trans
      ((value.atParameter probe).trans (congrArg (fun name => name.apply probe) over).symm)
  · exact (congrArg (fun name => name.apply (value.term.name.apply probe)) (classify_retag retag)).trans
      ((congrArg (fun name => name.apply (value.term.name.apply probe)) (classify_decoded localRead.domain.name)).trans
        ((congrArg (fun name => name.apply probe) (prefixAt chart reader).point.observed).trans (sees probe)))

private def readCode {Γ : Context.{u}} : Synthesized Γ → Option (Map Γ russellUniverse.{u})
  | .member code _ => some code
  | _ => none

theorem Read.same_code {host : Host.{u}} {scope : Scope.{u}} {slot : Nat} (first next : Read host scope slot) :
    first.code = next.code :=
  Option.some.inj (congrArg (fun got => got.bind readCode) (first.returns.symm.trans next.returns))

/-- Reading a checked converted point retains both coordinates of
    its original core witness. -/
theorem Read.conversion {host : Host.{u}} {scope : Scope.{u}} {slot : Nat} (read : Read host scope slot)
    {value : Value scope.total} {type : SignatureSurface.Term scope.total russellUniverse.{u}}
    {member : MemberAt type.name}
    (checked : RawTerm.elaborate host scope (.variable slot) = some value)
    (selected : host.atMember type value = some member) :
    read.code = type.name ∧ observeMember read.member = observeMember member := by
  have returned := read.returns
  rw [checked] at returned
  change value.eraseCore = some (.member read.code read.member) at returned
  unfold Host.atMember at selected
  rw [returned] at selected
  change host.identity.member read.member = some member at selected
  exact ⟨host.identity.sound ((host.identity.member_eq_some read.member member).mp selected).1,
    (SignaturePositiveApplicationRecheck.observed_conversion host.identity selected).symm⟩

theorem Read.evaluated_shift_code {A : Context.{u}} {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (first : Read host scope slot) (weakens : ScopeWeakening scope next)
    (before : Map A scope.total) (after : Map A next.total) (drops : after.thenMap weakens.map = before) :
    after.thenMap (first.shift weakens).code = before.thenMap first.code :=
  (congrArg after.thenMap (first.shift_chart weakens).code_exact).trans
    (congrArg (fun (chart : Map A scope.total) => chart.thenMap first.code) drops)

theorem Read.evaluated_shift {A : Context.{u}} {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (first : Read host scope slot) (weakens : ScopeWeakening scope next)
    (before : Map A scope.total) (after : Map A next.total) (drops : after.thenMap weakens.map = before) :
    after.thenMap (observeMember (first.shift weakens).member) = before.thenMap (observeMember first.member) :=
  (congrArg after.thenMap (first.shift_chart weakens).observed).trans
    (congrArg (fun (chart : Map A scope.total) => chart.thenMap (observeMember first.member)) drops)

abbrev Read.atChart {A : Context.{u}} {host : Host.{u}} {scope : Scope.{u}} {slot : Nat}
    (read : Read host scope slot) (chart : Map A scope.total) :
    Map A russellUniverse.{u} × Map A Russell.decoded.{u}.total :=
  (chart.thenMap read.code, chart.thenMap (observeMember read.member))

theorem Read.same_chart {A : Context.{u}} {host : Host.{u}} {scope : Scope.{u}} {slot : Nat}
    (read next : Read host scope slot) (chart : Map A scope.total) :
    read.atChart chart = next.atChart chart :=
  Prod.ext (congrArg chart.thenMap (read.same_code next)) (congrArg chart.thenMap (read.same next))

theorem Read.shift_at {A : Context.{u}} {host : Host.{u}} {scope next : Scope.{u}} {slot : Nat}
    (read : Read host scope slot) (weakens : ScopeWeakening scope next)
    (before : Map A scope.total) (after : Map A next.total) (drops : after.thenMap weakens.map = before) :
    (read.shift weakens).atChart after = read.atChart before :=
  Prod.ext (read.evaluated_shift_code weakens before after drops) (read.evaluated_shift weakens before after drops)

theorem Read.conversion_at {A : Context.{u}} {host : Host.{u}} {scope : Scope.{u}} {slot : Nat}
    (read : Read host scope slot) {value : Value scope.total} {type : SignatureSurface.Term scope.total russellUniverse.{u}}
    {member : MemberAt type.name}
    (checked : RawTerm.elaborate host scope (.variable slot) = some value)
    (selected : host.atMember type value = some member) (chart : Map A scope.total) :
    read.atChart chart = (chart.thenMap type.name, chart.thenMap (observeMember member)) :=
  let result := read.conversion checked selected
  Prod.ext (congrArg chart.thenMap result.1) (congrArg chart.thenMap result.2)

private theorem chart_from_pair {A Γ : Context.{u}} {host : Host.{u}} {scope : Scope.{u}}
    (reader : PrefixRead host scope) (current : Map A scope.total)
    (previous : Map A Γ) {previousCode : Map Γ russellUniverse.{u}} (original : MemberAt previousCode)
    (names : (current.thenMap reader.domain.name, current.thenMap (observeMember reader.point)) =
      (previous.thenMap previousCode, previous.thenMap (observeMember original))) :
    MemberChart previous original (prefixAt current reader).after.point :=
  let localCharts := (prefixAt current reader).point
  ⟨localCharts.code_exact.trans (congrArg Prod.fst names),
    localCharts.observed.trans (congrArg Prod.snd names)⟩

section Native

open SignatureNativePrefixGuardedEndpointSource (formed finish freshCode)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private abbrev pointDecl := SignatureNativeCheckedPointedUniverse.declaration site host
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

variable (X : (installed site host converts).models.Obj)

private abbrev atPoint := (SignatureNativeCheckedPointedUniverse.finish site host).chart X.old.old
private abbrev atFirst := (SignatureNativeCheckedPointedLoop.finish site host (admitted site host converts)).chart X.old
private abbrev atSecond := actualChart site host converts X

private def livePoint : Read host (finish (secondType site host converts)) 2 :=
  ⟨(checkedReader site host converts).domain.name, (checkedReader site host converts).point,
    (checkedReader site host converts).pointAt⟩

/-- Follow the exact variable lookup from the declared point through
    both ordered loop binders. Its complete universal member is
    precisely the native point in the chosen universe display. -/
abbrev native_point_payload :=
  have live := Read.same (livePoint site host converts) (shiftedTwice site host converts)
  have fourth := (shiftedOnce site host converts).evaluated_shift (sinceSecond site host converts)
    (atFirst site host converts X) (atSecond site host converts X) (bind_old (secondDecl site host converts) X)
  have third := (freshPoint site host).evaluated_shift (sinceFirst site host converts)
    (atPoint site host converts X) (atFirst site host converts X) (bind_old (loopDecl site host converts) X.old)
  have second := fresh_reads (old := P.adjoinUniverse site.input) (pointDecl site host) X.old.old
  let same := chosenFamily site host X.old.old.old
  let original := (atSecond site host converts X).thenMap (observeMember (livePoint site host converts).member)
  let atFourth := (atSecond site host converts X).thenMap (observeMember (shiftedTwice site host converts).member)
  let atThird := (atFirst site host converts X).thenMap (observeMember (shiftedOnce site host converts).member)
  let atBirth := (atPoint site host converts X).thenMap (observeMember (freshPoint site host).member)
  let initial := X.old.old.value.thenMap (Russell.classifyTotal _).value
  let native := (point site host X.old.old).thenMap (Russell.classifyTotal X.old.old.old.family).value
  have firstStep : original = atFourth := congrArg (atSecond site host converts X).thenMap live
  have throughFourth : atFourth = atThird := fourth
  have throughThird : atThird = atBirth := third
  have atStored : atBirth = initial := second
  have normalized : initial = native := congrArg X.old.old.value.thenMap (classify_retag same).symm
  @Eq.trans _ original atFourth native firstStep
    (@Eq.trans _ atFourth atThird native throughFourth
      (@Eq.trans _ atThird atBirth native throughThird (@Eq.trans _ atBirth initial native atStored normalized)))


end Native
end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPointSync
