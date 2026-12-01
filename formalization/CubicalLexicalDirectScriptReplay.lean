import CubicalLexicalDirectMixedConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (PathPremises GluePremises KanPremises FullWall upperWallCut upperWallFrame fullWallTarget)
open DependentPaths (endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Replay the original full decorated read, including the chosen
formation and all proofs used in boundary and conversion queries. -/
theorem ScriptEquivalent.recheck {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) {reading : SurfaceReading scope}
    (checked : Derives host first reading) : Derives host next reading :=
  eliminate_reflects host next reading ((same.eliminate_eq host).symm.trans checked.accepts)

/-- Changing visible annotations uniformly still identifies exactly
the same pairs of cut maps. This holds inside all dependent walls. -/
theorem ScriptEquivalent.mapAnnotations {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) (change : AnnotationMap) :
    ScriptEquivalent (first.mapAnnotations change) (next.mapAnnotations change) := by
  induction same with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ first next => exact .trans first next
  | ascribeBuilt _ _ ih => exact .ascribeBuilt _ ih
  | ascribeBuiltCode _ _ ih => exact .ascribeBuiltCode _ ih
  | cut ctx written geometry chosen _ ih => exact .cut ctx written geometry chosen ih
  | lambda _ _ ih => exact .lambda _ ih
  | apply _ _ fn arg => exact .apply fn arg
  | pair _ _ _ _ first next => exact .pair _ _ first next
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathAt _ _ _ _ low high body => exact .pathAt _ low high body
  | pathApply _ _ ih => exact .pathApply _ ih
  | glue _ _ _ whole part => exact .glue _ whole part
  | unglue _ ih => exact .unglue ih
  | compose _ _ _ _ cap walls => exact .compose _ _ cap walls

theorem ScriptEquivalent.normalizeAnnotations {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) :
    ScriptEquivalent first.normalizeAnnotations next.normalizeAnnotations :=
  same.mapAnnotations UniverseReduction.normalize

def normalizeScriptClassAnnotations :
    ScriptClass scope decls → ScriptClass scope decls :=
  Quotient.lift (fun term => scriptClass term.normalizeAnnotations)
    (fun _ _ same => Quotient.sound (ScriptEquivalent.normalizeAnnotations same))

/-- Quotient equality comes from using the same checked position and
re-encoding the possibly changed body under its actual cut binder. -/
theorem ScriptEquivalent.fixedCut (ctx : SubstitutionContext)
    {first next : CutSource ctx.source ctx.sourceDecls} (same : ScriptEquivalent first next) :
    ScriptEquivalent (.cut ctx first) (.cut ctx next) :=
  .cut ctx ctx.written ctx.geometry rfl same

section Path

variable {body body' : CutSource scope.dimension decls.dimensionExtension}
variable {lineRead : SurfaceReading scope.dimension}

theorem replayComputedPath_on_scripts (same : ScriptEquivalent body body')
    (bodyAt : Derives host body lineRead) (position : Dimension scope.dimensionCount) :
    PrincipalRoot host (CutSource.pathApply (.pathAbstract body') position)
      (.cut (SubstitutionContext.singleDimension decls position) body') ∧
    ScriptEquivalent (.pathApply (.pathAbstract body) position) (.pathApply (.pathAbstract body') position) ∧
    ScriptEquivalent (.cut (SubstitutionContext.singleDimension decls position) body)
      (.cut (SubstitutionContext.singleDimension decls position) body') :=
  ⟨.path (same.recheck bodyAt) position, .pathApply position (.pathAbstract same), same.fixedCut _⟩

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower lower' upper upper' : CutSource scope decls}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {low high : SurfaceReading scope}

theorem replayDeclaredPath_on_scripts
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body lineRead)
    (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
    (lo : ScriptEquivalent lower lower') (hi : ScriptEquivalent upper upper') (line : ScriptEquivalent body body')
    (position : Dimension scope.dimensionCount) :
    PrincipalRoot host (.pathApply (.pathAt family lower' upper' body') position)
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body')) ∧
    ScriptEquivalent (.pathApply (.pathAt family lower upper body) position)
      (.pathApply (.pathAt family lower' upper' body') position) ∧
    ScriptEquivalent (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body')) :=
  ⟨.declaredPath familyAt (lo.recheck lowAt) (hi.recheck highAt) (line.recheck bodyAt) boundary position,
    .pathApply position (.pathAt family lo hi line), (ScriptEquivalent.ascribeBuilt family line).fixedCut _⟩

theorem replayPathEndpoint_on_scripts
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body lineRead)
    (boundary : PathPremises host.lexical ambient.expected.form low high lineRead)
    (lo : ScriptEquivalent lower lower') (hi : ScriptEquivalent upper upper') (line : ScriptEquivalent body body')
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : DependentPiSigma.Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpoint : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpoint
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    PrincipalRoot host (.pathApply (.pathAt family lower' upper' body') position)
      (.ascribeBuilt endpoint (if side then upper' else lower')) ∧
    ScriptEquivalent (.pathApply (.pathAt family lower upper body) position)
      (.pathApply (.pathAt family lower' upper' body') position) ∧
    ScriptEquivalent (.ascribeBuilt endpoint (if side then upper else lower))
      (.ascribeBuilt endpoint (if side then upper' else lower')) := by
  refine ⟨.endpoint familyAt (lo.recheck lowAt) (hi.recheck highAt) (line.recheck bodyAt) boundary
    position side atEnd endpointAt, .pathApply position (.pathAt family lo hi line), ?_⟩
  cases side
  · exact .ascribeBuilt endpoint lo
  · exact .ascribeBuilt endpoint hi

end Path

private def OptionRelated {A : Type u} (rel : A → A → Prop) : Option A → Option A → Prop
  | none, none => True
  | some left, some right => rel left right
  | _, _ => False

private theorem OptionRelated.refl {A : Type u} {rel : A → A → Prop}
    (reflexive : ∀ value, rel value value) (value : Option A) : OptionRelated rel value value := by
  cases value
  · exact True.intro
  · exact reflexive _

private theorem OptionRelated.symm {A : Type u} {rel : A → A → Prop}
    (flip : ∀ {x y}, rel x y → rel y x) {before after : Option A}
    (same : OptionRelated rel before after) : OptionRelated rel after before := by
  cases before <;> cases after <;> first | exact same | exact flip same

private theorem OptionRelated.trans {A : Type u} {rel : A → A → Prop}
    (compose : ∀ {x y z}, rel x y → rel y z → rel x z) {before middle after : Option A}
    (left : OptionRelated rel before middle) (right : OptionRelated rel middle after) :
    OptionRelated rel before after := by
  cases before <;> cases middle <;> cases after <;>
    first | exact left | exact right | exact compose left right | exact False.elim left | exact False.elim right

private def pathApplication {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : CutSource scope decls →
    Option (CutSource scope decls × Dimension scope.dimensionCount)
  | .pathApply term position => some (term, position)
  | _ => none

private def RelatesPathApplication {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (first next : CutSource scope decls × Dimension scope.dimensionCount) : Prop :=
  ScriptEquivalent first.1 next.1 ∧ first.2 = next.2

private theorem ScriptEquivalent.pathApplication_related {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) :
    OptionRelated RelatesPathApplication (pathApplication first) (pathApplication next) := by
  induction same with
  | refl term => exact OptionRelated.refl (fun _ => ⟨.refl _, rfl⟩) (pathApplication term)
  | symm _ ih => exact OptionRelated.symm (fun edge => ⟨edge.1.symm, edge.2.symm⟩) ih
  | trans _ _ first next => exact OptionRelated.trans (fun left right => ⟨left.1.trans right.1, left.2.trans right.2⟩) first next
  | pathApply _ children _ => exact ⟨children, rfl⟩
  | _ => exact True.intro

private theorem ScriptEquivalent.pathApplication_shape (position : Dimension scope.dimensionCount)
    {term next : CutSource scope decls} (same : ScriptEquivalent (.pathApply term position) next) :
    ∃ nextTerm, next = .pathApply nextTerm position ∧ ScriptEquivalent term nextTerm := by
  have related := same.pathApplication_related
  cases next <;> simp only [pathApplication, OptionRelated, RelatesPathApplication] at related
  case pathApply nextPosition nextTerm =>
    exact ⟨nextTerm, congrArg (CutSource.pathApply nextTerm) related.2.symm, related.1⟩

private inductive PathIntroduction (scope : Telescope context count) (decls : VariableDeclarations scope)
  | computed (body : CutSource scope.dimension decls.dimensionExtension)
  | declared (family : Expr .formation count (scope.dimensionCount + 1))
      (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)

private def pathIntroduction (term : CutSource scope decls) : Option (PathIntroduction scope decls) :=
  match term with
  | .pathAbstract body => some (.computed body)
  | .pathAt family lower upper body => some (.declared family lower upper body)
  | _ => none

private def RelatesPathIntro : PathIntroduction scope decls → PathIntroduction scope decls → Prop
  | .computed left, .computed right => ScriptEquivalent left right
  | .declared oldFamily low high body, .declared newFamily low' high' body' =>
    oldFamily = newFamily ∧ ScriptEquivalent low low' ∧ ScriptEquivalent high high' ∧ ScriptEquivalent body body'
  | _, _ => False

private theorem RelatesPathIntro.refl (term : PathIntroduction scope decls) : RelatesPathIntro term term := by
  cases term
  · exact ScriptEquivalent.refl _
  · exact ⟨rfl, .refl _, .refl _, .refl _⟩

private theorem RelatesPathIntro.symm {first next : PathIntroduction scope decls}
    (relates : RelatesPathIntro first next) : RelatesPathIntro next first := by
  cases first <;> cases next
  · exact ScriptEquivalent.symm relates
  · exact relates
  · exact relates
  · exact ⟨relates.1.symm, relates.2.1.symm, relates.2.2.1.symm, relates.2.2.2.symm⟩

private theorem RelatesPathIntro.trans {first middle next : PathIntroduction scope decls}
    (left : RelatesPathIntro first middle) (right : RelatesPathIntro middle next) : RelatesPathIntro first next := by
  cases first <;> cases middle <;> cases next <;>
    first
    | exact False.elim left
    | exact False.elim right
    | exact ScriptEquivalent.trans left right
    | exact ⟨left.1.trans right.1, left.2.1.trans right.2.1, left.2.2.1.trans right.2.2.1, left.2.2.2.trans right.2.2.2⟩

private theorem ScriptEquivalent.pathIntroduction_related {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) :
    OptionRelated RelatesPathIntro (pathIntroduction first) (pathIntroduction next) := by
  induction same with
  | refl term => exact OptionRelated.refl RelatesPathIntro.refl (pathIntroduction term)
  | symm _ ih => exact OptionRelated.symm RelatesPathIntro.symm ih
  | trans _ _ first next => exact OptionRelated.trans (rel := RelatesPathIntro) (fun left right => RelatesPathIntro.trans left right) first next
  | pathAbstract body _ => exact body
  | pathAt _ low high body _ _ _ => exact ⟨rfl, low, high, body⟩
  | _ => exact True.intro

private theorem ScriptEquivalent.pathAbstract_shape {body : CutSource scope.dimension decls.dimensionExtension}
    {next : CutSource scope decls} (same : ScriptEquivalent (.pathAbstract body) next) :
    ∃ nextBody, next = .pathAbstract nextBody ∧ ScriptEquivalent body nextBody := by
  have related := same.pathIntroduction_related
  cases next <;> simp only [pathIntroduction, OptionRelated, RelatesPathIntro] at related
  case pathAbstract nextBody => exact ⟨nextBody, rfl, related⟩

private theorem ScriptEquivalent.pathAt_shape
    {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper : CutSource scope decls}
    {body : CutSource scope.dimension decls.dimensionExtension} {next : CutSource scope decls}
    (same : ScriptEquivalent (.pathAt family lower upper body) next) :
    ∃ low high line, next = .pathAt family low high line ∧
      ScriptEquivalent lower low ∧ ScriptEquivalent upper high ∧ ScriptEquivalent body line := by
  have related := same.pathIntroduction_related
  cases next <;> simp only [pathIntroduction, OptionRelated, RelatesPathIntro] at related
  case pathAt nextFamily low high line =>
    obtain ⟨rfl, lowRel, highRel, lineRel⟩ := related
    exact ⟨low, high, line, rfl, lowRel, highRel, lineRel⟩

def IsPathPrincipalSource (source : CutSource scope decls) : Prop :=
  match source with
  | .pathApply (.pathAbstract _) _ | .pathApply (.pathAt _ _ _ _) _ => True
  | _ => False

/-- Every actual Path root can be replayed at an arbitrary
script-equivalent source representative. The matched constructor
shape follows from script equivalence itself. -/
theorem PrincipalRoot.replayPathRepresentative {source target recoded : CutSource scope decls}
    (step : PrincipalRoot host source target) (path : IsPathPrincipalSource source)
    (same : ScriptEquivalent source recoded) :
    ∃ target', PrincipalRoot host recoded target' ∧ ScriptEquivalent target target' := by
  cases step with
  | path body position =>
    obtain ⟨term, rfl, inner⟩ := same.pathApplication_shape position
    obtain ⟨line, rfl, scripts⟩ := inner.pathAbstract_shape
    obtain ⟨move, _, agrees⟩ := replayComputedPath_on_scripts scripts body position
    exact ⟨_, move, agrees⟩
  | declaredPath formed low high body boundary position =>
    obtain ⟨term, rfl, inner⟩ := same.pathApplication_shape position
    obtain ⟨lower', upper', line, rfl, lowerScripts, upperScripts, bodyScripts⟩ := inner.pathAt_shape
    obtain ⟨move, _, agrees⟩ := replayDeclaredPath_on_scripts formed low high body boundary
      lowerScripts upperScripts bodyScripts position
    exact ⟨_, move, agrees⟩
  | endpoint formed low high body boundary position side atEnd endpoint =>
    obtain ⟨term, rfl, inner⟩ := same.pathApplication_shape position
    obtain ⟨lower', upper', line, rfl, lowerScripts, upperScripts, bodyScripts⟩ := inner.pathAt_shape
    obtain ⟨move, _, agrees⟩ := replayPathEndpoint_on_scripts formed low high body boundary
      lowerScripts upperScripts bodyScripts position side atEnd endpoint
    exact ⟨_, move, agrees⟩
  | _ => exact path.elim

section OtherPrincipal

variable {domain : Small context} {head : Derivation context domain}
variable {body body' : CutSource (.term scope domain) (decls.termExtension head)}
variable {argument argument' : CutSource scope decls}

theorem replayLambda_on_scripts
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyAt : Derives host body bodyRead) (argAt : Derives host argument argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used)
    (sameBody : ScriptEquivalent body body') (sameArg : ScriptEquivalent argument argument')
    (script : LexicalTerm count scope.dimensionCount) :
    PrincipalRoot host (.apply (.lambda head body') argument')
      (.cut (SubstitutionContext.singleTerm decls head script used.member) body') ∧
    ScriptEquivalent (.apply (.lambda head body) argument) (.apply (.lambda head body') argument') ∧
    ScriptEquivalent (.cut (SubstitutionContext.singleTerm decls head script used.member) body)
      (.cut (SubstitutionContext.singleTerm decls head script used.member) body') :=
  ⟨.lambda (sameBody.recheck bodyAt) (sameArg.recheck argAt) chosen script,
    .apply (.lambda head sameBody) sameArg, sameBody.fixedCut _⟩

variable {family : Small domain.family.total} {tail : Derivation _ family}
variable {lhs lhs' rhs rhs' : CutSource scope decls}

def PairPremises.recode (old : PairPremises host head tail lhs rhs)
    (left : ScriptEquivalent lhs lhs') (right : ScriptEquivalent rhs rhs') : PairPremises host head tail lhs' rhs' :=
  ⟨old.firstReading, old.secondReading, old.left, old.right, left.recheck old.firstAccepted,
    old.leftSelected, right.recheck old.secondAccepted, old.rightSelected⟩

theorem replayFirst_on_scripts (old : PairPremises host head tail lhs rhs)
    (left : ScriptEquivalent lhs lhs') (right : ScriptEquivalent rhs rhs')
    {annotation : Expr .formation count scope.dimensionCount}
    {path : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host scope decls annotation ⟨⟨domain, head⟩, path⟩) :
    PrincipalRoot host (.first (.pair head tail lhs' rhs')) (.ascribeBuilt annotation lhs') ∧
    ScriptEquivalent (.first (.pair head tail lhs rhs)) (.first (.pair head tail lhs' rhs')) ∧
    ScriptEquivalent (.ascribeBuilt annotation lhs) (.ascribeBuilt annotation lhs') :=
  ⟨.first (old.recode left right) formed, .first (.pair head tail left right), .ascribeBuilt annotation left⟩

theorem replaySecond_on_scripts (old : PairPremises host head tail lhs rhs)
    (left : ScriptEquivalent lhs lhs') (right : ScriptEquivalent rhs rhs')
    {annotation : Expr .formation count scope.dimensionCount}
    {path : Option (ExpectedType.StandardPathHead ⟨_, .pull tail old.left.member.member⟩)}
    (formed : Forms host scope decls annotation ⟨⟨_, .pull tail old.left.member.member⟩, path⟩) :
    PrincipalRoot host (.second (.pair head tail lhs' rhs')) (.ascribeBuilt annotation rhs') ∧
    ScriptEquivalent (.second (.pair head tail lhs rhs)) (.second (.pair head tail lhs' rhs')) ∧
    ScriptEquivalent (.ascribeBuilt annotation rhs) (.ascribeBuilt annotation rhs') :=
  ⟨.second (old.recode left right) formed, .second (.pair head tail left right), .ascribeBuilt annotation right⟩

variable {formedGlue : DependentGlue.Formation context} {base base' : CutSource scope decls}
variable {part part' : CutSource (.face scope formedGlue.input.face) (decls.faceExtension formedGlue.input.face)}
variable {faceRead : SurfaceReading (.face scope formedGlue.input.face)}

theorem replayUnglue_on_scripts {baseRead : SurfaceReading scope}
    (boundary : GluePremises host.lexical formedGlue baseRead faceRead)
    {annotation : Expr .formation count scope.dimensionCount}
    {path : Option (ExpectedType.StandardPathHead ⟨formedGlue.input.base, formedGlue.base⟩)}
    (formed : Forms host scope decls annotation ⟨⟨formedGlue.input.base, formedGlue.base⟩, path⟩)
    (baseAt : Derives host base baseRead) (partAt : Derives host part faceRead)
    (baseScripts : ScriptEquivalent base base') (partScripts : ScriptEquivalent part part') :
    PrincipalRoot host (.unglue (.glue formedGlue base' part')) (.ascribeBuilt annotation base') ∧
    ScriptEquivalent (.unglue (.glue formedGlue base part)) (.unglue (.glue formedGlue base' part')) ∧
    ScriptEquivalent (.ascribeBuilt annotation base) (.ascribeBuilt annotation base') :=
  ⟨.unglue boundary formed (baseScripts.recheck baseAt) (partScripts.recheck partAt),
    .unglue (.glue formedGlue baseScripts partScripts), .ascribeBuilt annotation baseScripts⟩

theorem replayUnglueIdentity_on_scripts {baseRead : SurfaceAt scope formedGlue.base}
    (boundary : GluePremises host.lexical formedGlue (.ofDecorated baseRead.term) faceRead)
    (baseAt : Derives host base (.ofDecorated baseRead.term)) (partAt : Derives host part faceRead)
    (identity : host.lexical.conversions.query baseRead.term.read.formation formedGlue.base =
      some (FibrantIso.identity formedGlue.input.base))
    (baseScripts : ScriptEquivalent base base') (partScripts : ScriptEquivalent part part') :
    PrincipalRoot host (.unglue (.glue formedGlue base' part')) base' ∧
    ScriptEquivalent (.unglue (.glue formedGlue base part)) (.unglue (.glue formedGlue base' part')) ∧
    ScriptEquivalent base base' :=
  ⟨.unglueIdentity boundary (baseScripts.recheck baseAt) (partScripts.recheck partAt) identity,
    .unglue (.glue formedGlue baseScripts partScripts), baseScripts⟩

/-- The new cap and each changing whole wall read exactly the old
checked operands. In particular the compatibility and selected
full-face conversion remain the actual certificates. -/
theorem replayFullKan_on_scripts {arity : Nat}
    {family : Expr .formation count (scope.dimensionCount + 1)}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
    {cap : SurfaceReading scope} {capCode capCode' : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls walls' : (i : Fin arity) → WallSource (decls := decls) guards i}
    {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (capScripts : ScriptEquivalent capCode capCode') (wallScripts : ∀ i, ScriptEquivalent (walls i) (walls' i))
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation count (scope.dimensionCount + 1)} {upperType : Expr .formation count scope.dimensionCount}
    {wallPath : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩)}
    {upperPath : Option (ExpectedType.StandardPathHead ⟨_, .pull ambient.expected.form (endpointSite context true)⟩)}
    (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallPath⟩)
    (upperTypeAt : Forms host scope decls upperType
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperPath⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval) (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
    PrincipalRoot host (.compose family capCode' guards walls')
      (fullWallTarget (guards index) full (walls' index) wallType upperType) ∧
    ScriptEquivalent (.compose family capCode guards walls) (.compose family capCode' guards walls') ∧
    ScriptEquivalent (fullWallTarget (guards index) full (walls index) wallType upperType)
      (fullWallTarget (guards index) full (walls' index) wallType upperType) :=
  ⟨.kanFull familyAt (capScripts.recheck capAt) (fun i => (wallScripts i).recheck (wallsAt i)) boundary index full
    wallTypeAt upperTypeAt offered, .compose family guards capScripts wallScripts,
    .ascribeBuilt upperType ((ScriptEquivalent.ascribeBuilt wallType (wallScripts index)).fixedCut _)⟩

end OtherPrincipal

section Fusion

variable {first : SubstitutionContext}
variable {writtenFirst : LexicalSubstitution first.n first.source.dimensionCount first.m first.target.dimensionCount}
variable {newFirst : Geometry first.source first.target writtenFirst}
variable {writtenSecond nextWrittenSecond : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
variable {second : Geometry first.target scope writtenSecond} {newSecond : Geometry first.target scope nextWrittenSecond}
variable {body body' : CutSource first.source first.sourceDecls}

private def exactFusionQueries {old intermediate final : Presheaf.{0}} {n : Nat} {source : Telescope old n}
    (host : Host) (reading : SurfaceReading source) (goal : ExpectedType final)
    (outer : Map intermediate old) (inner : Map final intermediate) :=
  { staged : FibrantIso ((reading.type.reindex outer).reindex inner) goal.type //
    host.lexical.conversions.query (.pull (.pull reading.formation outer) inner) goal.form = some staged ∧
    host.lexical.conversions.query (.pull reading.formation (inner.thenMap outer)) goal.form =
      some (fusedCutConversion outer inner staged) }

def CutFusionPremises.recode {goal : ExpectedType context}
    (original : CutFusionPremises scope second host body goal) (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map) :
    CutFusionPremises scope (first := recodeCut first writtenFirst newFirst) newSecond host body' goal := by
  let rebuilt : exactFusionQueries host original.initial goal newFirst.map newSecond.map := by
    rw [← agreesFirst, ← agreesSecond]
    exact ⟨original.stagedIso, original.stagedOffered, original.fusedOffered⟩
  exact ⟨original.initial, inside.recheck original.checked, rebuilt.val, rebuilt.property.1, rebuilt.property.2⟩

theorem ScriptEquivalent.stagedCuts_recode (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map) :
    ScriptEquivalent (stagedCuts scope decls second body)
      (stagedCuts scope decls (first := recodeCut first writtenFirst newFirst) newSecond body') :=
  .cut (first.next scope decls second) nextWrittenSecond newSecond agreesSecond
    (.cut first writtenFirst newFirst agreesFirst inside)

theorem ScriptEquivalent.fusedCut_recode (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map) :
    ScriptEquivalent (fusedCut scope decls second body)
      (fusedCut scope decls (first := recodeCut first writtenFirst newFirst) newSecond body') := by
  let composed := (recodeCut first writtenFirst newFirst).thenDo scope decls newSecond
  have mapEq : (first.thenDo scope decls second).geometry.map = composed.geometry.map := by
    change second.map.thenMap first.geometry.map = newSecond.map.thenMap newFirst.map
    rw [agreesFirst, agreesSecond]
  exact .cut (first.thenDo scope decls second) composed.written composed.geometry mapEq inside

/-- A re-encoded pair of cuts with the same maps still takes the
checked type fusion step; both the staged and composed residuals are
literally related by script equivalence. -/
theorem replayTypeFusion_on_scripts {goal : ExpectedType context}
    (original : CutFusionPremises scope second host body goal) (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map)
    {type : Expr .formation count scope.dimensionCount} {path : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls type ⟨goal, path⟩) :
    let staged := stagedCuts scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    let fused := fusedCut scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    CutFusionRoot host (.ascribeBuilt type staged) (.ascribeBuilt type fused) ∧
      ScriptEquivalent (.ascribeBuilt type (stagedCuts scope decls second body)) (.ascribeBuilt type staged) ∧
      ScriptEquivalent (.ascribeBuilt type (fusedCut scope decls second body)) (.ascribeBuilt type fused) :=
  ⟨.type (original.recode inside agreesFirst agreesSecond) formed,
    .ascribeBuilt type (inside.stagedCuts_recode agreesFirst agreesSecond),
    .ascribeBuilt type (inside.fusedCut_recode agreesFirst agreesSecond)⟩

theorem replayCodeFusion_on_scripts {read : Reading context}
    (original : CutFusionPremises scope second host body read.formed.expected) (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map)
    {type : Expr .code count scope.dimensionCount} (formed : Forms host scope decls type read) :
    let staged := stagedCuts scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    let fused := fusedCut scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    CutFusionRoot host (.ascribeBuiltCode type staged) (.ascribeBuiltCode type fused) ∧
      ScriptEquivalent (.ascribeBuiltCode type (stagedCuts scope decls second body)) (.ascribeBuiltCode type staged) ∧
      ScriptEquivalent (.ascribeBuiltCode type (fusedCut scope decls second body)) (.ascribeBuiltCode type fused) :=
  ⟨.code (original.recode inside agreesFirst agreesSecond) formed,
    .ascribeBuiltCode type (inside.stagedCuts_recode agreesFirst agreesSecond),
    .ascribeBuiltCode type (inside.fusedCut_recode agreesFirst agreesSecond)⟩

/-- The calibrated identity/fusion bridge uses the recoded staged
cut's exact old decorated read to retain its identity query. -/
theorem replayIdentityFusion_on_scripts {goal : ExpectedType context}
    (original : CutFusionPremises scope second host body goal) (inside : ScriptEquivalent body body')
    (agreesFirst : first.geometry.map = newFirst.map) (agreesSecond : second.map = newSecond.map)
    {type : Expr .formation count scope.dimensionCount} {path : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls type ⟨goal, path⟩) {literal : SurfaceAt scope goal.form}
    (bare : Derives host (stagedCuts scope decls second body) (.ofDecorated literal.term))
    (identity : host.lexical.conversions.query literal.term.read.formation goal.form =
      some (FibrantIso.identity goal.type)) :
    let staged := stagedCuts scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    let fused := fusedCut scope decls (first := recodeCut first writtenFirst newFirst) newSecond body'
    IdentityFusionRoot host staged (.ascribeBuilt type fused) ∧
      ScriptEquivalent (stagedCuts scope decls second body) staged ∧
      ScriptEquivalent (.ascribeBuilt type (fusedCut scope decls second body)) (.ascribeBuilt type fused) := by
  have staged := inside.stagedCuts_recode agreesFirst agreesSecond (scope := scope) (decls := decls)
  obtain ⟨fusion, _, fused⟩ := replayTypeFusion_on_scripts original inside agreesFirst agreesSecond formed
  exact ⟨.bridge (.erase formed (staged.recheck bare) identity) fusion, staged, fused⟩

end Fusion

private def NameLeaf : {localContext : Presheaf.{0}} → {localCount : Nat} →
    {localScope : Telescope localContext localCount} → {localDecls : VariableDeclarations localScope} →
    CutSource localScope localDecls → Prop
  | _, _, _, _, .name _ => True
  | _, _, _, _, _ => False

private def SingleNameCut : {localContext : Presheaf.{0}} → {localCount : Nat} →
    {localScope : Telescope localContext localCount} → {localDecls : VariableDeclarations localScope} →
    CutSource localScope localDecls → Prop
  | _, _, _, _, .cut _ child => NameLeaf child
  | _, _, _, _, _ => False

private theorem mixedName_noStep {before after : CutSource scope decls}
    (step : ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) before after) :
    NameLeaf before → False := by
  cases step with
  | root move =>
    intro literal
    rcases move with ((((((principal | fusion) | endpoint) | erase) | rename) | script) | bridge) | annotation
    · cases principal <;> exact literal
    · cases fusion <;> exact literal
    · cases endpoint with
      | toEndpoint fork _ => exact (congrArg NameLeaf fork.betaShape).mp literal
      | toBeta fork _ =>
        obtain ⟨_, _, shape⟩ := fork.endpointShape
        exact (congrArg NameLeaf shape).mp literal
    · cases erase
      exact literal
    · cases rename
      exact literal
    · cases script
      exact literal
    · cases bridge with
      | bridge erase fuse =>
        cases erase
        cases fuse
        exact literal
    · cases annotation <;> exact literal
  | _ => exact id

private theorem canonicalSingleCut_noStep {before after : CutSource scope decls}
    (step : ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) before after) :
    SingleNameCut before → before.betaScriptCost = 0 → False := by
  cases step with
  | root move =>
    intro literal cost
    rcases move with ((((((principal | fusion) | endpoint) | erase) | rename) | script) | bridge) | annotation
    · cases principal <;> exact literal
    · cases fusion <;> exact literal
    · cases endpoint with
      | toEndpoint fork _ => exact (congrArg SingleNameCut fork.betaShape).mp literal
      | toBeta fork _ =>
        obtain ⟨_, _, shape⟩ := fork.endpointShape
        exact (congrArg SingleNameCut shape).mp literal
    · cases erase
      exact literal
    · cases rename
      exact literal
    · have decreases := ((ContextStep.root (rule := canonicalBetaScriptRules host) script).betaScripts_descend
        writtenFormationRank).2.2
      rw [cost] at decreases
      exact Nat.not_lt_zero _ decreases
    · cases bridge with
      | bridge erase fuse =>
        cases erase
        cases fuse
        exact literal
    · cases annotation <;> exact literal
  | cut _ child => exact fun named _ => mixedName_noStep child named
  | _ => exact fun impossible _ => impossible

/-- In the full mixed compatible relation a single cut over a name
can only alter its ordinary script. Zero script cost therefore makes
this concrete kind of representative terminal. -/
theorem canonicalNameCut_terminal (host : Host) (ctx : SubstitutionContext) (label : Nat)
    (cost : (CutSource.cut ctx (.name label)).betaScriptCost = 0) :
    ∀ after, ¬ ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) (.cut ctx (.name label)) after :=
  fun _ step => canonicalSingleCut_noStep step True.intro cost

namespace ScriptRepresentativeExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso registry)

private abbrev closed := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default closed

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev head : Derivation terminal (natAt terminal) := .given (natAt terminal)

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natAt context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private noncomputable def exampleHost : Host where
  lexical :=
    { conversions := registry
      typeName _ _ := none
      termName scope _ := some (numeral scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private def used : SurfaceAt closed head :=
  ⟨_, .convert head (FibrantIso.identity _) (numeral closed).term, rfl⟩

private theorem usesNumeral :
    (numeral closed).coerce exampleHost.lexical.conversions head = some used := by
  apply ((numeral closed).coerce_exact exampleHost.lexical.conversions head used).mpr
  refine ⟨FibrantIso.identity _, ?_, rfl⟩
  classical
  change (if equal : natAt terminal = natAt terminal then some (eqIso equal) else none) =
    some (FibrantIso.identity _)
  exact dite_eq_left rfl

private abbrev body : CutSource (.term closed (natAt terminal)) (declarations.termExtension head) := .name 7
private abbrev named : CutSource closed declarations :=
  .cut (SubstitutionContext.singleTerm declarations head (.name 7) used.member) body
private abbrev canonical : CutSource closed declarations :=
  .cut (SubstitutionContext.singleTerm declarations head (.name 0) used.member) body

private theorem resets : CanonicalBetaScriptRoot exampleHost named canonical :=
  .reset head (.name rfl) (argument := .name 7) (.name rfl) usesNumeral (by intro same; cases same)

/-- An actual reset has a checked representative whose script class
is identical, while that canonical representative is terminal even
for the full mixed relation. Its quotient image must be a stutter
rather than a strict representative-independent step. -/
theorem accepted_reset_disappears :
    ScriptEquivalent named canonical ∧ CanonicalBetaScriptRoot exampleHost named canonical ∧
    (∃ reading, eliminate exampleHost named = some reading ∧ eliminate exampleHost canonical = some reading) ∧
    ∀ after, ¬ ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge exampleHost)) canonical after := by
  obtain ⟨checked⟩ := resets.exact
  refine ⟨resets.scriptEquivalent, resets, ⟨checked.before, checked.sourceAt.accepts, ?_⟩, ?_⟩
  · exact ((resets.scriptEquivalent.eliminate_eq exampleHost).symm.trans checked.sourceAt.accepts)
  · have cost : canonical.betaScriptCost = 0 := rfl
    exact canonicalNameCut_terminal exampleHost (SubstitutionContext.singleTerm declarations head (.name 0) used.member) 7 cost

end ScriptRepresentativeExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
