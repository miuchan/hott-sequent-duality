import CubicalLexicalDirectEndpointRepair
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (GluePremises)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {rule : RootRelation}

/-- The contextual relation may contain more roots. The square uses
the same original checked principal rule after replaying an operand. -/
def IncludesPrincipal (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls},
    PrincipalRoot host first next → rule.moves first next

private theorem replayCoercion {type : Small context} (registry : Conversions)
    (form : Derivation context type) {before after : SurfaceReading scope}
    (reads : before.inferredMember = after.inferredMember) {first : SurfaceAt scope form}
    (selected : before.coerce registry form = some first) :
    ∃ next : SurfaceAt scope form, after.coerce registry form = some next ∧ first.member = next.member := by
  have observations := (Observation.coerceMember_exact registry form before).trans
    ((congrArg (Observation.coerceMember registry form) reads).trans
      (Observation.coerceMember_exact registry form after).symm)
  rw [selected] at observations
  cases actual : after.coerce registry form with
  | none =>
    rw [actual] at observations
    cases observations
  | some next =>
    rw [actual] at observations
    exact ⟨next, rfl, Option.some.inj observations⟩

section Pair

variable {domain : Small context} {family : Small domain.family.total}
variable {head : Derivation context domain} {tail : Derivation _ family}
variable {lhs rhs newLhs newRhs : CutSource scope decls}

/-- Both new operands recheck. Equality of the converted left section
keeps the exact dependent formation against which the right is checked. -/
theorem PairPremises.replayOperands (pair : PairPremises host head tail lhs rhs)
    (left : ContextualEquality host lhs newLhs) (right : ContextualEquality host rhs newRhs) :
    ∃ next : PairPremises host head tail newLhs newRhs, pair.left.member = next.left.member := by
  obtain ⟨first, firstAccepted, firstReads⟩ := left.transport pair.firstAccepted
  obtain ⟨nextLeft, leftSelected, agrees⟩ := replayCoercion host.lexical.conversions head firstReads pair.leftSelected
  obtain ⟨second, secondAccepted, secondReads⟩ := right.transport pair.secondAccepted
  obtain ⟨nextRight, rightSelected, _⟩ :=
    replayCoercion host.lexical.conversions (.pull tail pair.left.member.member) secondReads pair.rightSelected
  rcases nextLeft with ⟨member, term, form⟩
  change pair.left.member = member at agrees
  subst member
  exact ⟨⟨first, second, ⟨pair.left.member, term, form⟩, nextRight, firstAccepted, leftSelected,
    secondAccepted, rightSelected⟩, rfl⟩

private theorem replaySelectedFibre {left next : Section domain} (agrees : left = next)
    {written : Expr .formation count scope.dimensionCount}
    {oldCanonical : Option (ExpectedType.StandardPathHead ⟨_, .pull tail left.member⟩)}
    (original : Forms host scope decls written ⟨⟨_, .pull tail left.member⟩, oldCanonical⟩) :
    ∃ newCanonical, Forms host scope decls written ⟨⟨_, .pull tail next.member⟩, newCanonical⟩ := by
  subst next
  exact ⟨oldCanonical, original⟩

variable (sounds : RootSound rule host) (includes : IncludesPrincipal rule host)
include sounds includes

theorem PairPremises.first_inside_left (pair : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount} {canonical : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host scope decls written ⟨⟨domain, head⟩, canonical⟩) (step : ContextStep rule lhs newLhs) :
    ContextStep rule (.first (.pair head tail newLhs rhs)) (.ascribeBuilt written newLhs) ∧
      ContextStep rule (.ascribeBuilt written lhs) (.ascribeBuilt written newLhs) := by
  obtain ⟨next, _⟩ := pair.replayOperands (step.toEquality sounds) (.refl rhs)
  exact ⟨.root (includes (.first next formed)), .ascribeBuilt written step⟩

theorem PairPremises.first_inside_right (pair : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount} {canonical : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host scope decls written ⟨⟨domain, head⟩, canonical⟩) (step : ContextStep rule rhs newRhs) :
    ContextStep rule (.first (.pair head tail lhs newRhs)) (.ascribeBuilt written lhs) := by
  obtain ⟨next, _⟩ := pair.replayOperands (.refl lhs) (step.toEquality sounds)
  exact .root (includes (.first next formed))

theorem PairPremises.second_inside_left (pair : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨_, .pull tail pair.left.member.member⟩)}
    (formed : Forms host scope decls written ⟨⟨_, .pull tail pair.left.member.member⟩, canonical⟩)
    (step : ContextStep rule lhs newLhs) :
    ContextStep rule (.second (.pair head tail newLhs rhs)) (.ascribeBuilt written rhs) := by
  obtain ⟨next, agrees⟩ := pair.replayOperands (step.toEquality sounds) (.refl rhs)
  obtain ⟨_, formedNext⟩ := replaySelectedFibre agrees formed
  exact .root (includes (.second next formedNext))

theorem PairPremises.second_inside_right (pair : PairPremises host head tail lhs rhs)
    {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨_, .pull tail pair.left.member.member⟩)}
    (formed : Forms host scope decls written ⟨⟨_, .pull tail pair.left.member.member⟩, canonical⟩)
    (step : ContextStep rule rhs newRhs) :
    ContextStep rule (.second (.pair head tail lhs newRhs)) (.ascribeBuilt written newRhs) ∧
      ContextStep rule (.ascribeBuilt written rhs) (.ascribeBuilt written newRhs) := by
  obtain ⟨next, agrees⟩ := pair.replayOperands (.refl lhs) (step.toEquality sounds)
  obtain ⟨_, formedNext⟩ := replaySelectedFibre agrees formed
  exact ⟨.root (includes (.second next formedNext)), .ascribeBuilt written step⟩

end Pair

section Lambda

variable (sounds : RootSound rule host) (includes : IncludesPrincipal rule host)
include sounds includes
variable {domain : Small context} {head : Derivation context domain}
variable {body newBody : CutSource (.term scope domain) (decls.termExtension head)}
variable {argument newArgument : CutSource scope decls}
variable {bodyRead : SurfaceReading (.term scope domain)} {argumentRead : SurfaceReading scope}
variable {used : SurfaceAt scope head}

theorem lambda_inside_body (bodyAt : Derives host body bodyRead) (argumentAt : Derives host argument argumentRead)
    (chosen : argumentRead.coerce host.lexical.conversions head = some used)
    (written : LexicalTerm count scope.dimensionCount) (step : ContextStep rule body newBody) :
    let cut := SubstitutionContext.singleTerm decls head written used.member
    ContextStep rule (.apply (.lambda head newBody) argument) (.cut cut newBody) ∧
      ContextStep rule (.cut cut body) (.cut cut newBody) := by
  obtain ⟨_, moved, _⟩ := (step.toEquality sounds).transport bodyAt
  exact ⟨.root (includes (.lambda moved argumentAt chosen written)), .cut _ step⟩

/-- An argument step fixes the converted member, hence fixes the
entire cut index when the original written argument script is reused. -/
theorem lambda_inside_argument (bodyAt : Derives host body bodyRead) (argumentAt : Derives host argument argumentRead)
    (chosen : argumentRead.coerce host.lexical.conversions head = some used)
    (written : LexicalTerm count scope.dimensionCount) (step : ContextStep rule argument newArgument) :
    ContextStep rule (.apply (.lambda head body) newArgument)
      (.cut (SubstitutionContext.singleTerm decls head written used.member) body) := by
  obtain ⟨_, moved, reads⟩ := (step.toEquality sounds).transport argumentAt
  obtain ⟨next, selected, agrees⟩ := replayCoercion host.lexical.conversions head reads chosen
  rw [agrees]
  exact .root (includes (.lambda bodyAt moved selected written))

end Lambda

section Glue

variable {formed : DependentGlue.Formation context}
variable {base nextBase : CutSource scope decls}
variable {part nextPart : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
variable {whole wholeAfter : SurfaceReading scope}
variable {localPart partAfter : SurfaceReading (.face scope formed.input.face)}

/-- The actual offered Glue boundary test remains applicable because
the converted base and partial sections have exactly the old values. -/
theorem replayGlueOperands (boundary : GluePremises host.lexical formed whole localPart)
    (baseReads : whole.inferredMember = wholeAfter.inferredMember)
    (partReads : localPart.inferredMember = partAfter.inferredMember) :
    Nonempty (GluePremises host.lexical formed wholeAfter partAfter) := by
  obtain ⟨base, baseAt, baseAgrees⟩ :=
    replayCoercion host.lexical.conversions formed.base baseReads boundary.baseChecked
  obtain ⟨part, partAt, partAgrees⟩ :=
    replayCoercion host.lexical.conversions formed.part partReads boundary.partChecked
  refine ⟨⟨base, part, baseAt, partAt, boundary.boundary, boundary.offered, ?_⟩⟩
  rw [← baseAgrees, ← partAgrees]
  exact boundary.fits

variable (sounds : RootSound rule host) (includes : IncludesPrincipal rule host)
include sounds includes

theorem unglue_inside_base (boundary : GluePremises host.lexical formed whole localPart)
    {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (formedAt : Forms host scope decls written ⟨⟨formed.input.base, formed.base⟩, canonical⟩)
    (baseAt : Derives host base whole) (partAt : Derives host part localPart)
    (step : ContextStep rule base nextBase) :
    ContextStep rule (.unglue (.glue formed nextBase part)) (.ascribeBuilt written nextBase) ∧
      ContextStep rule (.ascribeBuilt written base) (.ascribeBuilt written nextBase) := by
  obtain ⟨_, moved, reads⟩ := (step.toEquality sounds).transport baseAt
  obtain ⟨checked⟩ := replayGlueOperands boundary reads rfl
  exact ⟨.root (includes (.unglue checked formedAt moved partAt)), .ascribeBuilt written step⟩

theorem unglue_inside_part (boundary : GluePremises host.lexical formed whole localPart)
    {written : Expr .formation count scope.dimensionCount}
    {canonical : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (formedAt : Forms host scope decls written ⟨⟨formed.input.base, formed.base⟩, canonical⟩)
    (baseAt : Derives host base whole) (partAt : Derives host part localPart)
    (step : ContextStep rule part nextPart) :
    ContextStep rule (.unglue (.glue formed base nextPart)) (.ascribeBuilt written base) := by
  obtain ⟨_, moved, reads⟩ := (step.toEquality sounds).transport partAt
  obtain ⟨checked⟩ := replayGlueOperands boundary rfl reads
  exact .root (includes (.unglue checked formedAt baseAt moved))

omit sounds includes in
private theorem readingAt {type : Small context} {form : Derivation context type} (first : SurfaceAt scope form)
    (next : SurfaceReading scope) (same : (SurfaceReading.ofDecorated first.term).inferredMember = next.inferredMember) :
    ∃ moved : SurfaceAt scope form, next = .ofDecorated moved.term ∧
      first.term.read.formation = moved.term.read.formation := by
  cases next with
  | mk nextType member term =>
    have matched : type = nextType := congrArg InferredMember.type same
    subst nextType
    have formed : first.term.read.formation = term.read.formation :=
      eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.2
    exact ⟨⟨member, term, formed.symm.trans first.formation⟩, rfl, formed⟩

theorem unglueIdentity_inside_base {exactBase : SurfaceAt scope formed.base}
    (boundary : GluePremises host.lexical formed (.ofDecorated exactBase.term) localPart)
    (baseAt : Derives host base (.ofDecorated exactBase.term)) (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query exactBase.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) (step : ContextStep rule base nextBase) :
    ContextStep rule (.unglue (.glue formed nextBase part)) nextBase := by
  obtain ⟨next, moved, reads⟩ := (step.toEquality sounds).transport baseAt
  obtain ⟨baseAtGoal, rfl, form⟩ := readingAt exactBase next reads
  obtain ⟨checked⟩ := replayGlueOperands boundary reads rfl
  have identical : host.lexical.conversions.query baseAtGoal.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base) := by
    rw [← form]
    exact identity
  exact .root (includes (.unglueIdentity checked moved partAt identical))

theorem unglueIdentity_inside_part {exactBase : SurfaceAt scope formed.base}
    (boundary : GluePremises host.lexical formed (.ofDecorated exactBase.term) localPart)
    (baseAt : Derives host base (.ofDecorated exactBase.term)) (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query exactBase.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) (step : ContextStep rule part nextPart) :
    ContextStep rule (.unglue (.glue formed base nextPart)) base := by
  obtain ⟨_, moved, reads⟩ := (step.toEquality sounds).transport partAt
  obtain ⟨checked⟩ := replayGlueOperands boundary rfl reads
  exact .root (includes (.unglueIdentity checked baseAt moved identity))

end Glue

section Kan

open CutBoundary (FullWall KanPremises fullWallTarget upperWallCut upperWallFrame)
open DependentPaths (endpointSite)

variable {arity : Nat} {guards : Fin arity → WrittenFace scope}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {cap capAfter : SurfaceReading scope}
variable {first next : ∀ i, SurfaceReading (.dimension (.face scope (guards i).interpret.face))}

/-- Recheck the cap and each whole wall at their actual formations.
The original lower and overlap equations apply to the identical
converted sections, with the written order fixed. -/
theorem replayKanOperands (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, first⟩)
    (capReads : cap.inferredMember = capAfter.inferredMember)
    (wallReads : ∀ i, (first i).inferredMember = (next i).inferredMember) :
    Nonempty (KanPremises host.lexical ambient capAfter ⟨arity, guards, next⟩) := by
  obtain ⟨lower, lowerSelected, capAgrees⟩ :=
    replayCoercion host.lexical.conversions (.pull ambient.expected.form (endpointSite context false))
      capReads boundary.capChecked
  have each (i : Fin arity) :
      ∃ wall : SurfaceAt (.dimension (.face scope (guards i).interpret.face))
          (.pull ambient.expected.form (guards i).interpret.includeInterval),
        (next i).coerce host.lexical.conversions (.pull ambient.expected.form (guards i).interpret.includeInterval) =
          some wall ∧ (boundary.walls i).member = wall.member :=
    replayCoercion host.lexical.conversions (.pull ambient.expected.form (guards i).interpret.includeInterval)
      (wallReads i) (boundary.wallsChecked i)
  let moved i := Classical.choose (each i)
  have wallsAgreed : (fun i => (boundary.walls i).member) = fun i => (moved i).member :=
    funext fun i => (Classical.choose_spec (each i)).2
  refine ⟨⟨lower, moved, lowerSelected, (fun i => (Classical.choose_spec (each i)).1), boundary.boundary,
    boundary.offered, ?_⟩⟩
  exact capAgrees ▸ wallsAgreed ▸ boundary.fits

variable (sounds : RootSound rule host) (includes : IncludesPrincipal rule host)
include sounds includes

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {capCode nextCapCode : CutSource scope decls}
variable {walls newWalls : ∀ i, WallSource (decls := decls) guards i}
variable {wallType : Expr .formation count (scope.dimensionCount + 1)}
variable {upperType : Expr .formation count scope.dimensionCount}

theorem kanFull_inside_cap
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (first i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, first⟩)
    (index : Fin arity) (full : FullWall (guards index)) {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host scope decls upperType
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (step : ContextStep rule capCode nextCapCode) :
    ContextStep rule (.compose family nextCapCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType) := by
  obtain ⟨_, moved, reads⟩ := (step.toEquality sounds).transport capAt
  obtain ⟨newBoundary⟩ := replayKanOperands (host := host) boundary reads (fun _ => rfl)
  exact .root (includes (.kanFull familyAt moved wallsAt newBoundary index full wallTypeAt upperTypeAt offered))

theorem kanFull_inside_wall
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (first i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, first⟩)
    (index : Fin arity) (full : FullWall (guards index)) {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host scope decls upperType
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (changed : Fin arity) (step : ContextStep rule (walls changed) (newWalls changed))
    (others : ∀ i, i ≠ changed → walls i = newWalls i) :
    ContextStep rule (.compose family capCode guards newWalls)
      (fullWallTarget (guards index) full (newWalls index) wallType upperType) ∧
      ContextSteps rule (fullWallTarget (guards index) full (walls index) wallType upperType)
        (fullWallTarget (guards index) full (newWalls index) wallType upperType) := by
  have available (i : Fin arity) : ∃ read, Derives host (newWalls i) read ∧
      (first i).inferredMember = read.inferredMember := by
    by_cases selected : i = changed
    · subst i
      exact (step.toEquality sounds).transport (wallsAt changed)
    · exact ⟨first i, others i selected ▸ wallsAt i, rfl⟩
  let moved i := Classical.choose (available i)
  have checks (i : Fin arity) : Derives host (newWalls i) (moved i) := (Classical.choose_spec (available i)).1
  obtain ⟨newBoundary⟩ := replayKanOperands (host := host) boundary rfl (fun i => (Classical.choose_spec (available i)).2)
  refine ⟨.root (includes (.kanFull familyAt capAt checks newBoundary index full wallTypeAt upperTypeAt offered)), ?_⟩
  by_cases retained : index = changed
  · subst index
    exact .single (.ascribeBuilt upperType (.cut _ (.ascribeBuilt wallType step)))
  · rw [others index retained]
    exact .refl _

end Kan

section Joined

open SimpleFunctions (ReductionJoin)

/-- The visible introduction shells used by the principal eliminations. -/
def PrincipalIntroSource : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .lambda _ _ | _, _, _, _, .pair _ _ _ _ | _, _, _, _, .glue _ _ _
  | _, _, _, _, .pathAbstract _ | _, _, _, _, .pathAt _ _ _ _ => True
  | _, _, _, _, _ => False

def ExcludesPrincipalIntro (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target : CutSource scope decls},
    rule.moves source target → PrincipalIntroSource source → False

/-- The introduction shells other than declared Path. A written
family annotation may change at the declared Path shell itself. -/
def PrincipalIntroWithoutDeclaredPath : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .lambda _ _ | _, _, _, _, .pair _ _ _ _ | _, _, _, _, .glue _ _ _
  | _, _, _, _, .pathAbstract _ => True
  | _, _, _, _, _ => False

def ExcludesPrincipalIntroWithoutDeclaredPath (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {source target : CutSource scope decls},
    rule.moves source target → PrincipalIntroWithoutDeclaredPath source → False

theorem withEndpointRepair_excludesIntro (host : Host) : ExcludesPrincipalIntro (withEndpointRepair host) := by
  intro _ _ _ _ source target root shell
  rcases root with (ordinary | fusion) | repair
  · cases ordinary <;> exact shell
  · cases fusion <;> exact shell
  · cases repair with
    | toEndpoint fork _ =>
      rw [fork.betaShape] at shell
      exact shell
    | toBeta fork _ =>
      obtain ⟨_, _, written⟩ := fork.endpointShape
      rw [written] at shell
      exact shell

theorem withEndpointRepair_includesPrincipal (host : Host) : IncludesPrincipal (withEndpointRepair host) host :=
  fun step => .inl (.inl step)

/-- Identify the non-Path principal redex heads. The remaining
principal rules are all Path applications. -/
def NonPathPrincipalSource : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .apply _ _ | _, _, _, _, .first _ | _, _, _, _, .second _
  | _, _, _, _, .unglue _ | _, _, _, _, .compose _ _ _ _ => True
  | _, _, _, _, _ => False

/-- For each ordinary or boundary principal rule, a competing proper
context step joins it in the actual directed relation with endpoint
repair. Only a competing step at the same root is passed on as a
root alternative. -/
theorem PrincipalRoot.nonPath_inner_join_withoutDeclaredPath {source left right : CutSource scope decls}
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host)
    (excludes : ExcludesPrincipalIntroWithoutDeclaredPath rule)
    (principal : PrincipalRoot host source left) (nonpath : NonPathPrincipalSource source)
    (competing : ContextStep rule source right) :
    rule.moves source right ∨ ReductionJoin (ContextStep rule) left right := by
  cases principal with
  | lambda body argument chosen written =>
    cases competing with
    | root other => exact .inl other
    | applyFn _ inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | lambda _ step =>
        obtain ⟨replayed, moves⟩ := lambda_inside_body sound includes body argument chosen written step
        exact .inr ⟨_, .single moves, .single replayed⟩
    | applyArg _ step =>
      exact .inr ⟨_, .refl _, .single (lambda_inside_argument sound includes body argument chosen written step)⟩
  | first pair formed =>
    cases competing with
    | root other => exact .inl other
    | first inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | pairLeft _ _ _ step =>
        obtain ⟨replayed, moves⟩ := pair.first_inside_left sound includes formed step
        exact .inr ⟨_, .single moves, .single replayed⟩
      | pairRight _ _ _ step =>
        exact .inr ⟨_, .refl _, .single (pair.first_inside_right sound includes formed step)⟩
  | second pair formed =>
    cases competing with
    | root other => exact .inl other
    | second inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | pairLeft _ _ _ step =>
        exact .inr ⟨_, .refl _, .single (pair.second_inside_left sound includes formed step)⟩
      | pairRight _ _ _ step =>
        obtain ⟨replayed, moves⟩ := pair.second_inside_right sound includes formed step
        exact .inr ⟨_, .single moves, .single replayed⟩
  | unglue boundary type base part =>
    cases competing with
    | root other => exact .inl other
    | unglue inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | glueBase _ _ step =>
        obtain ⟨replayed, moves⟩ := unglue_inside_base sound includes boundary type base part step
        exact .inr ⟨_, .single moves, .single replayed⟩
      | gluePart _ _ step =>
        exact .inr ⟨_, .refl _, .single (unglue_inside_part sound includes boundary type base part step)⟩
  | unglueIdentity boundary base part identity =>
    cases competing with
    | root other => exact .inl other
    | unglue inside =>
      cases inside with
      | root impossible => exact (excludes impossible True.intro).elim
      | glueBase _ _ step =>
        exact .inr ⟨_, .single step, .single (unglueIdentity_inside_base sound includes boundary base part identity step)⟩
      | gluePart _ _ step =>
        exact .inr ⟨_, .refl _, .single (unglueIdentity_inside_part sound includes boundary base part identity step)⟩
  | kanFull family cap walls boundary index full wallType upperType offered =>
    cases competing with
    | root other => exact .inl other
    | composeCap _ _ _ step =>
      exact .inr ⟨_, .refl _, .single (kanFull_inside_cap sound includes family cap walls boundary index full
        wallType upperType offered step)⟩
    | composeWall _ _ _ changed step others =>
      obtain ⟨replayed, moves⟩ :=
        kanFull_inside_wall sound includes family cap walls boundary index full wallType upperType offered changed step others
      exact .inr ⟨_, moves, .single replayed⟩
  | _ => cases nonpath

theorem PrincipalRoot.nonPath_inner_join_for {source left right : CutSource scope decls}
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host) (excludes : ExcludesPrincipalIntro rule)
    (principal : PrincipalRoot host source left) (nonpath : NonPathPrincipalSource source)
    (competing : ContextStep rule source right) :
    rule.moves source right ∨ ReductionJoin (ContextStep rule) left right :=
  principal.nonPath_inner_join_withoutDeclaredPath sound includes (by
    intro _ _ _ _ before after moved shell
    apply excludes moved
    cases before <;> first | exact shell | exact shell.elim) nonpath competing

theorem PrincipalRoot.nonPath_inner_join {source left right : CutSource scope decls}
    (principal : PrincipalRoot host source left) (nonpath : NonPathPrincipalSource source)
    (competing : ContextStep (withEndpointRepair host) source right) :
    (withEndpointRepair host).moves source right ∨ ReductionJoin (ContextStep (withEndpointRepair host)) left right :=
  principal.nonPath_inner_join_for (withEndpointRepair_sound host) (withEndpointRepair_includesPrincipal host)
    (withEndpointRepair_excludesIntro host) nonpath competing

theorem PrincipalRoot.nonPath_properInner_join {source left right : CutSource scope decls}
    (principal : PrincipalRoot host source left) (nonpath : NonPathPrincipalSource source)
    (competing : ContextStep (withEndpointRepair host) source right)
    (proper : ¬ (withEndpointRepair host).moves source right) :
    ReductionJoin (ContextStep (withEndpointRepair host)) left right :=
  (principal.nonPath_inner_join nonpath competing).resolve_left proper

end Joined

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
