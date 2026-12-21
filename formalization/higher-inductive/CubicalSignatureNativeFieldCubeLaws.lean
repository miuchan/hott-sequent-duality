import CubicalSignatureNativeFieldCubeTrace

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName)
open SignatureKaposiKovacsDecodedFields (Field)
open SignatureNativeAlgebraFieldMaps (samplePoint sampleLine identityAt)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureAlgebraMapCubes (At)
open SignatureDecodedFieldCubes (PointPreserves LinePreserves)
open SignatureMixedDependentChoices (OverMap split)

universe u

variable {X Y : Context.{u}} {first next : Scope.{u}} {rank : Nat}
  {parameter : Map X first.total} {targetParameter : Map Y next.total} {change : Map X Y}
  {sourceHost targetHost : Host.{u}}

namespace Step

variable {env env' : Environment parameter targetParameter change rank}

theorem universe_congr {source : Graph .universeType parameter} {target : Graph .universeType targetParameter}
    {a b : At (source := ⟨X, universeName source⟩) (target := ⟨Y, universeName target⟩) change rank}
    (environments : env = env') (same : a = b) :
    HEq (Step.universe (sourceHost := sourceHost) (targetHost := targetHost) (environment := env) a)
      (Step.universe (sourceHost := sourceHost) (targetHost := targetHost) (environment := env') b) := by
  cases environments
  cases same
  rfl

theorem point_congr {index : Nat}
    {code : Term first.total russellUniverse.{u}} {nextCode : Term next.total russellUniverse.{u}}
    {source : Field code parameter} {target : Field nextCode targetParameter}
    {a b : Anchor parameter targetParameter change rank index}
    (left : RawTerm.code sourceHost first (.variable index) = some code)
    (right : RawTerm.code targetHost next (.variable index) = some nextCode)
    (found : env index = some a) (found' : env' index = some b)
    (law : PointPreserves (readMap a left right) change (samplePoint source) (samplePoint target))
    (law' : PointPreserves (readMap b left right) change (samplePoint source) (samplePoint target))
    (environments : env = env') :
    HEq (Step.point a found left right law) (Step.point b found' left right law') := by
  cases environments
  have same := Option.some.inj (found.symm.trans found')
  cases same
  rfl

theorem identity_congr {index : Nat} {low high : RawTerm}
    {code : Term first.total russellUniverse.{u}} {nextCode : Term next.total russellUniverse.{u}}
    {source : Field code parameter} {target : Field nextCode targetParameter}
    {a b : Anchor parameter targetParameter change rank index}
    (left : RawTerm.code sourceHost first (.memberIdentity (.variable index) low high) = some code)
    (right : RawTerm.code targetHost next (.memberIdentity (.variable index) low high) = some nextCode)
    (found : env index = some a) (found' : env' index = some b)
    (law : LinePreserves (a.atCodes rfl rfl) change (sampleLine left a.names.first source) (sampleLine right a.names.next target))
    (law' : LinePreserves (b.atCodes rfl rfl) change (sampleLine left b.names.first source) (sampleLine right b.names.next target))
    (environments : env = env') :
    HEq (Step.identity a found left right law) (Step.identity b found' left right law') := by
  cases environments
  have same := Option.some.inj (found.symm.trans found')
  cases same
  rfl

theorem code_congr {lower upper : Nat}
    {firstLow firstHigh : Term first.total russellUniverse.{u}} {nextLow nextHigh : Term next.total russellUniverse.{u}}
    {source : Graph (.codeIdentity firstLow firstHigh) parameter} {target : Graph (.codeIdentity nextLow nextHigh) targetParameter}
    {a : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) env source target lower upper}
    {b : CodeComparison (sourceHost := sourceHost) (targetHost := targetHost) env' source target lower upper}
    (environments : env = env') (actual : a.square = b.square) :
    HEq (Step.codeIdentity a) (Step.codeIdentity b) := by
  cases environments
  have low := Option.some.inj (a.lowFound.symm.trans b.lowFound)
  have high := Option.some.inj (a.highFound.symm.trans b.highFound)
  cases a
  cases b
  cases low
  cases high
  cases actual
  rfl

variable {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l parameter} {target : Graph r targetParameter}
  (step : Step (sourceHost := sourceHost) (targetHost := targetHost) env written source target)

theorem restrict_id : HEq (step.restrict CubeSub.identity) step := by
  cases step with
  | «universe» fibres => exact universe_congr env.restrict_id (SignatureAlgebraMapCubes.restrict_id fibres)
  | @point index code nextCode source target anchor found left right preserves =>
    exact point_congr (source := source) (target := target) left right _ _
      (fun point => point_restrict anchor left right (source := source) (target := target)
        (fun probe => preserves probe) CubeSub.identity point)
      (fun point => preserves point) env.restrict_id
  | @identity index low high code nextCode source target anchor found left right preserves =>
    exact identity_congr (source := source) (target := target) left right _ _
      (fun point => identity_restrict anchor left right (source := source) (target := target)
        (fun probe => preserves probe) CubeSub.identity point)
      (fun point => preserves point) env.restrict_id
  | @codeIdentity lower upper firstLow firstHigh nextLow nextHigh source target comparison =>
    exact code_congr env.restrict_id
      ((SignatureCodeIdentityMapCubes.squares (source := identityAt source) (target := identityAt target) change).identity comparison.square)

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((step.restrict one).restrict two) (step.restrict (one.thenDo two)) := by
  cases step with
  | «universe» fibres =>
    exact universe_congr (env.restrict_compose one two) (SignatureAlgebraMapCubes.restrict_compose fibres one two)
  | @point index code nextCode source target anchor found left right preserves =>
    exact point_congr (source := source) (target := target) left right _ _
      (fun point => point_restrict (anchor.restrict one) left right (source := source) (target := target)
        (fun probe => point_restrict anchor left right (source := source) (target := target)
          (fun site => preserves site) one probe) two point)
      (fun point => point_restrict anchor left right (source := source) (target := target)
        (fun probe => preserves probe) (one.thenDo two) point) (env.restrict_compose one two)
  | @identity index low high code nextCode source target anchor found left right preserves =>
    exact identity_congr (source := source) (target := target) left right _ _
      (fun point => identity_restrict (anchor.restrict one) left right (source := source) (target := target)
        (fun probe => identity_restrict anchor left right (source := source) (target := target)
          (fun site => preserves site) one probe) two point)
      (fun point => identity_restrict anchor left right (source := source) (target := target)
        (fun probe => preserves probe) (one.thenDo two) point) (env.restrict_compose one two)
  | @codeIdentity lower upper firstLow firstHigh nextLow nextHigh source target comparison =>
    exact code_congr (env.restrict_compose one two)
      ((SignatureCodeIdentityMapCubes.squares (source := identityAt source) (target := identityAt target) change).compose
        comparison.square one two)

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (step.restrict one) (step.restrict two) := by
  cases step with
  | «universe» fibres =>
    exact universe_congr (env.restrict_congruent same) (SignatureAlgebraMapCubes.restrict_congruent fibres same)
  | @point index code nextCode source target anchor found left right preserves =>
    exact point_congr (source := source) (target := target) left right _ _
      (fun point => point_restrict anchor left right (source := source) (target := target) (fun probe => preserves probe) one point)
      (fun point => point_restrict anchor left right (source := source) (target := target) (fun probe => preserves probe) two point)
      (env.restrict_congruent same)
  | @identity index low high code nextCode source target anchor found left right preserves =>
    exact identity_congr (source := source) (target := target) left right _ _
      (fun point => identity_restrict anchor left right (source := source) (target := target) (fun probe => preserves probe) one point)
      (fun point => identity_restrict anchor left right (source := source) (target := target) (fun probe => preserves probe) two point)
      (env.restrict_congruent same)
  | @codeIdentity lower upper firstLow firstHigh nextLow nextHigh source target comparison =>
    exact code_congr (env.restrict_congruent same)
      ((SignatureCodeIdentityMapCubes.squares (source := identityAt source) (target := identityAt target) change).congruent
        comparison.square same)

end Step

namespace Trace

theorem empty_congr {p : Map X first.total} {q : Map Y next.total}
    (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
    {left right : Environment p q change rank} (same : left = right) :
    HEq (Trace.empty (sourceHost := sourceHost) (targetHost := targetHost) source target left)
      (Trace.empty (sourceHost := sourceHost) (targetHost := targetHost) source target right) := by
  cases same
  rfl

theorem extend_congr {written : RawType} {rest : RawSignature} {l : TypeForm first.total} {r : TypeForm next.total}
    {sourceRead : RawType.Derives sourceHost first written l} {targetRead : RawType.Derives targetHost next written r}
    {sourceFields : Fields sourceHost (first.bind l) rest} {targetFields : Fields targetHost (next.bind r) rest}
    {source : OverMap (basePrefix (.extend l sourceRead sourceFields)) parameter}
    {target : OverMap (basePrefix (.extend r targetRead targetFields)) targetParameter}
    {env env' : Environment parameter targetParameter change rank}
    {head : Step (sourceHost := sourceHost) (targetHost := targetHost) env written
      (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1}
    {head' : Step (sourceHost := sourceHost) (targetHost := targetHost) env' written
      (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1}
    {tail : Trace sourceFields targetFields (split (basePrefix sourceFields) source).2 (split (basePrefix targetFields) target).2
      head.nextEnvironment}
    {tail' : Trace sourceFields targetFields (split (basePrefix sourceFields) source).2 (split (basePrefix targetFields) target).2
      head'.nextEnvironment}
    (same : env = env') (heads : HEq head head') (tails : HEq tail tail') :
    HEq (Trace.extend head tail) (Trace.extend head' tail') := by
  cases same
  cases heads
  cases tails
  rfl

variable {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {source : OverMap (basePrefix sourceFields) parameter} {target : OverMap (basePrefix targetFields) targetParameter}
  {environment : Environment parameter targetParameter change rank}
  (checked : Trace sourceFields targetFields source target environment)

theorem transport_heq {environment' : Environment parameter targetParameter change rank}
    (same : environment = environment') :
    HEq (same ▸ checked : Trace sourceFields targetFields source target environment') checked := by
  cases same
  rfl

theorem restrict_transport_heq {environment' : Environment parameter targetParameter change rank}
    (same : environment = environment') {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((same ▸ checked : Trace sourceFields targetFields source target environment').restrict sub) (checked.restrict sub) := by
  cases same
  rfl

theorem restrict_id : HEq (checked.restrict CubeSub.identity) checked := by
  induction checked with
  | empty source target current => exact empty_congr source target current.restrict_id
  | extend morphism tail induction =>
    refine extend_congr (Environment.restrict_id _) morphism.restrict_id ?_
    exact (transport_heq (tail.restrict CubeSub.identity) (morphism.nextEnvironment_restrict CubeSub.identity).symm).trans induction

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((checked.restrict one).restrict two) (checked.restrict (one.thenDo two)) := by
  induction checked with
  | empty source target current => exact empty_congr source target (current.restrict_compose one two)
  | extend morphism tail induction =>
    let moved := (morphism.nextEnvironment_restrict one).symm ▸ tail.restrict one
    let after := moved.restrict two
    refine extend_congr (Environment.restrict_compose _ one two) (morphism.restrict_compose one two) ?_
    refine (transport_heq after ((morphism.restrict one).nextEnvironment_restrict two).symm).trans ?_
    refine (restrict_transport_heq (tail.restrict one) (morphism.nextEnvironment_restrict one).symm two).trans ?_
    exact induction.trans (transport_heq (tail.restrict (one.thenDo two))
      (morphism.nextEnvironment_restrict (one.thenDo two)).symm).symm

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (checked.restrict one) (checked.restrict two) := by
  induction checked with
  | empty source target current => exact empty_congr source target (current.restrict_congruent same)
  | extend morphism tail induction =>
    refine extend_congr (Environment.restrict_congruent _ same) (morphism.restrict_congruent same) ?_
    exact (transport_heq (tail.restrict one) (morphism.nextEnvironment_restrict one).symm).trans
      (induction.trans (transport_heq (tail.restrict two) (morphism.nextEnvironment_restrict two).symm).symm)

end Trace

section Spaces

variable {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  (source : OverMap (basePrefix sourceFields) parameter) (target : OverMap (basePrefix targetFields) targetParameter)
  (change : Map X Y)

/-- The arbitrary-rank comparisons of fixed checked models, including the incoming
    environment, form a genuine cubical presheaf with whole recursive restriction. -/
noncomputable def traces : Presheaf.{u+2} where
  At rank := (environment : Environment parameter targetParameter change rank) × Trace sourceFields targetFields source target environment
  restrict cube sub := ⟨cube.1.restrict sub, cube.2.restrict sub⟩
  identity cube := Sigma.ext cube.1.restrict_id cube.2.restrict_id
  compose cube one two := Sigma.ext (cube.1.restrict_compose one two) (cube.2.restrict_compose one two)
  congruent := by
    intro d e cube one two same
    exact Sigma.ext (cube.1.restrict_congruent same) (cube.2.restrict_congruent same)

/-- The cubical comparisons relative to a prescribed incoming family map keep that
    incoming environment constant, and retain all relative coherence on subsequent fields. -/
noncomputable def tracesOver (initial : SignatureNativeAlgebraFieldMaps.Environment parameter targetParameter change) :
    Presheaf.{u+2} where
  At rank := {cube : (traces source target change).At rank // cube.1 = Environment.ofFixed rank initial}
  restrict cube sub := ⟨(traces source target change).restrict cube.val sub,
    (congrArg (fun environment => Environment.restrict environment sub) cube.property).trans
      (Environment.ofFixed_restrict initial sub)⟩
  identity cube := Subtype.ext ((traces source target change).identity cube.val)
  compose cube one two := Subtype.ext ((traces source target change).compose cube.val one two)
  congruent := by
    intro d e cube one two same
    exact Subtype.ext ((traces source target change).congruent cube.val same)

noncomputable def outgoing : Presheaf.{u+2} where
  At rank := Environment (first := sourceFields.finish) (next := targetFields.finish) source.val target.val change rank
  restrict environment sub := environment.restrict sub
  identity environment := environment.restrict_id
  compose environment one two := environment.restrict_compose one two
  congruent := by
    intro d e environment one two same
    exact environment.restrict_congruent same

/-- Reading the whole final lexical environment is a cubical map. -/
noncomputable def finish : Map (traces source target change) (outgoing source target change) where
  apply cube := cube.2.finalEnvironment
  natural cube sub := (cube.2.finalEnvironment_restrict sub).symm

end Spaces

end NatCubical.Glue.Sections.SignatureNativeFieldCubes
