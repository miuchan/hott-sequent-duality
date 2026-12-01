import CubicalLexicalDirectPrincipalSelection
import CubicalLexicalDirectMixedConversion
import CubicalLexicalDirectCheckedAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open SyntaxKey (Tree node exprTree termTree)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Freeze the written annotation that each projection may select.
Its actual formation is still checked separately at each root. -/
abbrev ProjectionAnnotations := {context : Presheaf.{0}} → {count : Nat} →
  (scope : Telescope context count) → Bool → Expr .formation count scope.dimensionCount

inductive FixedProjectionRoot (host : Host) (policy : ProjectionAnnotations) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop
  | first {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
      (chosen : PairPremises host head tail lhs rhs)
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
      (formed : Forms host scope decls (policy scope false) ⟨⟨domain, head⟩, metadata⟩) :
      FixedProjectionRoot host policy (.first (.pair head tail lhs rhs)) (.ascribeBuilt (policy scope false) lhs)
  | second {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
      (chosen : PairPremises host head tail lhs rhs)
      {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail chosen.left.member.member⟩)}
      (formed : Forms host scope decls (policy scope true)
        ⟨⟨_, .pull tail chosen.left.member.member⟩, metadata⟩) :
      FixedProjectionRoot host policy (.second (.pair head tail lhs rhs)) (.ascribeBuilt (policy scope true) rhs)

theorem FixedProjectionRoot.principal {policy : ProjectionAnnotations} {first next : CutSource scope decls}
    (move : FixedProjectionRoot host policy first next) : PrincipalRoot host first next := by
  cases move with
  | first chosen formed => exact .first chosen formed
  | second chosen formed => exact .second chosen formed

def fixedSigmaRules (host : Host) (policy : ProjectionAnnotations) : RootRelation :=
  ⟨fun first next => FixedProjectionRoot host policy first next ∨ PrimitiveCodeAnnotationRoot host first next⟩

theorem fixedSigmaRules_sound (host : Host) (policy : ProjectionAnnotations) : RootSound (fixedSigmaRules host policy) host :=
  fun move => move.elim (fun root => root.principal.toEquality) (primitiveCodeAnnotationRules_sound host)

theorem fixedSigmaRules_stronglyNormalizing (host : Host) (policy : ProjectionAnnotations) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (fixedSigmaRules host policy) first next) := by
  have core : RootLexDecreasing (principalRules host) := by
    intro _ _ _ _ _ _ move
    exact .inl (principalRules_decrease host move)
  apply Subrelation.wf _ (mixedSource_stronglyNormalizing core)
  intro next first move
  refine ContextStep.weakenRoots (firstRule := fixedSigmaRules host policy)
    (nextRule := mixedSourceRules (principalRules host)) ?_ move
  intro _ _ _ _ _ _ root
  exact root.elim (fun projection => .inl projection.principal) (fun annotation => .inr annotation.writtenStep)

private def erasePrimitiveRoundTrip (code : Expr .code count d) : Expr .code count d :=
  match code with
  | .quote (.decode (.name label)) => .name label
  | .quote (.decode (.observe term meaning)) => .observe term meaning
  | _ => code

private theorem erasePrimitiveRoundTrip_exact {code : Expr .code count d} (primitive : PrimitiveCode code) :
    erasePrimitiveRoundTrip (.quote (.decode code)) = erasePrimitiveRoundTrip code := by
  cases primitive <;> rfl

private def selectedPairKey (annotation : Tree) (right : Bool) (operand : Tree) : Tree :=
  match operand with
  | .fork (.atom 4) (.fork leftKey (.fork rightKey (.atom 0))) =>
    node 2 [annotation, if right then rightKey else leftKey]
  | _ => .atom 0

/-- The selected component and the policy annotation determine the
projection key. This observation is defined on the entire source
grammar so even zigzags through other shapes preserve it. -/
def fixedSigmaKey (policy : ProjectionAnnotations) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Tree
  | _, _, _, _, .name label => node 0 [.atom label]
  | _, _, _, _, .ascribeCode code body => node 1 [exprTree (erasePrimitiveRoundTrip code), termTree body]
  | _, _, _, _, .ascribeBuilt type child => node 2 [exprTree type, fixedSigmaKey policy child]
  | _, _, _, _, .ascribeBuiltCode code child => node 3 [exprTree (erasePrimitiveRoundTrip code), fixedSigmaKey policy child]
  | _, _, _, _, .pair _ _ left right => node 4 [fixedSigmaKey policy left, fixedSigmaKey policy right]
  | _, _, scope, _, .first child => selectedPairKey (exprTree (policy scope false)) false (fixedSigmaKey policy child)
  | _, _, scope, _, .second child => selectedPairKey (exprTree (policy scope true)) true (fixedSigmaKey policy child)
  | _, _, _, _, _ => .atom 0

theorem ContextStep.fixedSigmaKey_eq {policy : ProjectionAnnotations} {first next : CutSource scope decls}
    (step : ContextStep (fixedSigmaRules host policy) first next) :
    first.fixedSigmaKey policy = next.fixedSigmaKey policy := by
  induction step
  case root atRoot =>
    rcases atRoot with projection | annotation
    · cases projection <;> rfl
    · cases annotation <;> simp only [fixedSigmaKey, erasePrimitiveRoundTrip_exact ‹PrimitiveCode _›]
  all_goals first | rfl | simp_all only [fixedSigmaKey]

theorem SourceConversion.fixedSigmaKey_eq {policy : ProjectionAnnotations} {first next : CutSource scope decls}
    (path : SourceConversion (fixedSigmaRules host policy) first next) :
    first.fixedSigmaKey policy = next.fixedSigmaKey policy := by
  induction path with
  | refl => rfl
  | more edge _ ih =>
    exact (edge.elim ContextStep.fixedSigmaKey_eq (fun backward => backward.fixedSigmaKey_eq.symm)).trans ih

/-- A finite written operand uses a name or one primitive code, with
an optional written quotation/decoding round trip. -/
inductive ProjectionAtom (terms dims : Nat)
  | name (label : Nat)
  | codeName (label : Nat) (body : LexicalTerm terms dims) (roundTrip : Bool)
  | observedCode (carrier : LexicalTerm terms dims) (meaning : Nat)
      (body : LexicalTerm terms dims) (roundTrip : Bool)

namespace ProjectionAtom

private def maybeRoundTrip (code : Expr .code count d) (wrap : Bool) : Expr .code count d :=
  if wrap then .quote (.decode code) else code

def source (atom : ProjectionAtom count scope.dimensionCount) : CutSource scope decls :=
  match atom with
  | .name label => .name label
  | .codeName label body roundTrip => .ascribeCode (maybeRoundTrip (.name label) roundTrip) body
  | .observedCode carrier meaning body roundTrip => .ascribeCode (maybeRoundTrip (.observe carrier meaning) roundTrip) body

def normal : ProjectionAtom count d → ProjectionAtom count d
  | .name label => .name label
  | .codeName label body _ => .codeName label body false
  | .observedCode carrier meaning body _ => .observedCode carrier meaning body false

def key : ProjectionAtom count d → Tree
  | .name label => node 0 [.atom label]
  | .codeName label body _ => node 1 [exprTree (.name (kind := .code) (terms := count) (dimensions := d) label), termTree body]
  | .observedCode carrier meaning body _ => node 1 [exprTree (.observe carrier meaning), termTree body]

theorem key_source (atom : ProjectionAtom count scope.dimensionCount) (policy : ProjectionAnnotations) :
    (atom.source (decls := decls)).fixedSigmaKey policy = atom.key := by
  cases atom with
  | name => rfl
  | codeName _ _ wrapped => cases wrapped <;> rfl
  | observedCode _ _ _ wrapped => cases wrapped <;> rfl

theorem normal_eq_of_key {first next : ProjectionAtom count d} (same : first.key = next.key) :
    first.normal = next.normal := by
  cases first <;> cases next <;> simp_all [key, normal]

abbrev Steps (host : Host) (policy : ProjectionAnnotations) (first next : CutSource scope decls) :=
  ContextSteps (fixedSigmaRules host policy) first next

theorem normal_reaches (atom : ProjectionAtom count scope.dimensionCount) (policy : ProjectionAnnotations)
    {reading : SurfaceReading scope} (accepted : Derives host (atom.source (decls := decls)) reading) :
    Steps host policy (atom.source (decls := decls)) atom.normal.source := by
  cases atom with
  | name label => exact .refl _
  | codeName label body wrap =>
    cases wrap
    · exact .refl _
    · exact .single (.root (.inr (.lexical (.name label) accepted)))
  | observedCode term meaning body wrap =>
    cases wrap
    · exact .refl _
    · exact .single (.root (.inr (.lexical (.observe term meaning) accepted)))

theorem normal_terminal (atom : ProjectionAtom count scope.dimensionCount) (policy : ProjectionAnnotations)
    (next : CutSource scope decls) : ¬ ContextStep (fixedSigmaRules host policy) atom.normal.source next := by
  intro step
  cases atom <;> cases step with
  | root choice =>
    rcases choice with projection | annotation
    · cases projection
    · cases annotation

end ProjectionAtom

/-- A projection can contract at the frame node. The other input
form is an ordinary explicit ascription in the same actual scope. -/
inductive ProjectionProgram {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (decls : VariableDeclarations scope) : Type 1
  | ascription (code : Expr .formation count scope.dimensionCount) (operand : ProjectionAtom count scope.dimensionCount)
  | first {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      (left right : ProjectionAtom count scope.dimensionCount)
  | second {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      (left right : ProjectionAtom count scope.dimensionCount)

namespace ProjectionProgram

open ProjectionAtom (Steps)

def source : ProjectionProgram scope decls → CutSource scope decls
  | .ascription code atom => .ascribeBuilt code atom.source
  | .first head tail left right => .first (.pair head tail left.source right.source)
  | .second head tail left right => .second (.pair head tail left.source right.source)

def annotation (policy : ProjectionAnnotations) : ProjectionProgram scope decls → Expr .formation count scope.dimensionCount
  | .ascription code _ => code
  | .first _ _ _ _ => policy scope false
  | .second _ _ _ _ => policy scope true

def retained : ProjectionProgram scope decls → ProjectionAtom count scope.dimensionCount
  | .ascription _ atom => atom
  | .first _ _ left _ => left
  | .second _ _ _ right => right

def residual (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls) : CutSource scope decls :=
  .ascribeBuilt (program.annotation policy) program.retained.source

def normal (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls) : CutSource scope decls :=
  .ascribeBuilt (program.annotation policy) program.retained.normal.source

def key (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls) : Tree :=
  node 2 [exprTree (program.annotation policy), program.retained.key]

theorem key_source (program : ProjectionProgram scope decls) (policy : ProjectionAnnotations) :
    program.source.fixedSigmaKey policy = program.key policy := by
  cases program <;> simp only [source, fixedSigmaKey, key, annotation, retained, ProjectionAtom.key_source] <;>
    rfl

theorem normal_eq_of_key (policy : ProjectionAnnotations) {first next : ProjectionProgram scope decls}
    (same : first.key policy = next.key policy) : first.normal policy = next.normal policy := by
  have fields := List.cons.inj (SyntaxKey.node_eq.mp same).2
  have code := (SyntaxKey.exprTree_eq _ _).mp fields.1
  have operand := ProjectionAtom.normal_eq_of_key (List.cons.inj fields.2).1
  unfold normal
  rw [code, operand]

/-- Each projection must be licensed at the initial pair with the
chosen code. For the second projection the expected formation
contains the actual converted first section. -/
def Ready (host : Host) (policy : ProjectionAnnotations) : ProjectionProgram scope decls → Prop
  | .ascription code atom =>
    ∃ reading, Derives host (.ascribeBuilt code (atom.source (decls := decls))) reading
  | .first head tail left right =>
    ∃ _checked : PairPremises host head tail (left.source (decls := decls)) right.source,
      Nonempty (AnnotationAt host scope decls (policy scope false) ⟨_, head⟩)
  | .second head tail left right =>
    ∃ checked : PairPremises host head tail (left.source (decls := decls)) right.source,
      Nonempty (AnnotationAt host scope decls (policy scope true) ⟨_, .pull tail checked.left.member.member⟩)

def checkReady (host : Host) (policy : ProjectionAnnotations) (tests : KanRootTests host) (written : ProjectionProgram scope decls) :
    Bool :=
  match written with
  | .ascription _ _ => (eliminate host written.source).isSome
  | .first head tail left right =>
    match checkPairPremises host head tail (left.source (decls := decls)) right.source with
    | some _ => (tests.checkAnnotation scope decls (policy scope false) ⟨_, head⟩).isSome
    | none => false
  | .second head tail left right =>
    match checkPairPremises host head tail (left.source (decls := decls)) right.source with
    | some checked =>
      (tests.checkAnnotation scope decls (policy scope true) ⟨_, .pull tail checked.left.member.member⟩).isSome
    | none => false

theorem checkReady_iff (host : Host) (policy : ProjectionAnnotations) (tests : KanRootTests host)
    (written : ProjectionProgram scope decls) : written.checkReady host policy tests = true ↔ written.Ready host policy := by
  cases written with
  | ascription code atom =>
    rw [checkReady, Option.isSome_iff_exists]
    exact ⟨fun ⟨read, emitted⟩ => ⟨read, eliminate_reflects host _ _ emitted⟩,
      fun ⟨read, accepted⟩ => ⟨read, accepted.accepts⟩⟩
  | first head tail left right | second head tail left right =>
    simp only [checkReady, Ready]
    cases selected : checkPairPremises host head tail (left.source (decls := decls)) right.source with
    | some checked =>
      rw [Option.isSome_iff_exists]
      constructor
      · rintro ⟨result, _⟩
        exact ⟨checked, ⟨result⟩⟩
      · rintro ⟨other, ⟨typeAt⟩⟩
        have agrees := Option.some.inj ((checkPairPremises_complete other).symm.trans selected)
        cases agrees
        exact ⟨typeAt, tests.checkAnnotation_complete typeAt⟩
    | none =>
      refine ⟨Bool.noConfusion, ?_⟩
      rintro ⟨checked, _⟩
      rw [checkPairPremises_complete checked] at selected
      cases selected

private theorem ascription_operand {code : Expr .formation count scope.dimensionCount}
    {atom : ProjectionAtom count scope.dimensionCount} {reading : SurfaceReading scope}
    (atRoot : Derives host (.ascribeBuilt (decls := decls) code atom.source) reading) :
    ∃ read, Derives host (atom.source (decls := decls)) read := by
  have checked := atRoot.accepts
  simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
  obtain ⟨_, _, read, actual, _, _, _⟩ := checked
  exact ⟨read, eliminate_reflects host _ _ actual⟩

private theorem ready_root (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls)
    (ready : program.Ready host policy) :
    Steps host policy program.source (program.residual policy) ∧
      (∃ read, Derives host program.source read) ∧
      (∃ read, Derives host (program.retained.source (decls := decls)) read) := by
  cases program with
  | ascription _ _ =>
    obtain ⟨reading, accepted⟩ := ready
    exact ⟨.refl _, ⟨reading, accepted⟩, ascription_operand accepted⟩
  | first _ _ _ _ =>
    obtain ⟨checked, ⟨annotation⟩⟩ := ready
    exact ⟨.single (.root (.inl (.first checked annotation.accepts))),
      ⟨_, checked.derivesFirst⟩, ⟨_, checked.firstAccepted⟩⟩
  | second _ _ _ _ =>
    obtain ⟨checked, ⟨annotation⟩⟩ := ready
    exact ⟨.single (.root (.inl (.second checked annotation.accepts))),
      ⟨_, checked.derivesSecond⟩, ⟨_, checked.secondAccepted⟩⟩

/-- Perform the actual projection first, then use the exact code
cancellation on its retained operand. -/
theorem normal_reaches (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls)
    (ready : program.Ready host policy) : Steps host policy program.source (program.normal policy) := by
  obtain ⟨root, _, ⟨_, operand⟩⟩ := ready_root policy program ready
  exact root.trans ((program.retained.normal_reaches policy operand).lift (CutSource.ascribeBuilt (program.annotation policy))
    (fun move => .single (.ascribeBuilt _ move)))

theorem normal_terminal (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls)
    (next : CutSource scope decls) : ¬ ContextStep (fixedSigmaRules host policy) (program.normal policy) next := by
  intro step
  cases step with
  | root choice =>
    rcases choice with projection | annotation
    · cases projection
    · cases annotation
  | ascribeBuilt _ child => exact program.retained.normal_terminal policy _ child

theorem normal_accepted (policy : ProjectionAnnotations) (program : ProjectionProgram scope decls)
    (ready : program.Ready host policy) : ∃ reading, Derives host (program.normal policy) reading := by
  obtain ⟨_, ⟨_, source⟩, _⟩ := ready_root policy program ready
  obtain ⟨reading, exact, _⟩ :=
    (program.normal_reaches policy ready |>.toEquality (fixedSigmaRules_sound host policy)).transport source
  exact ⟨reading, exact⟩

/-- Compare only the retained written data. The checking interface
below verifies actual annotation formation before accepting a root. -/
def checkConversion (policy : ProjectionAnnotations) (first next : ProjectionProgram scope decls) : Bool :=
  decide ((first.key policy).number = (next.key policy).number)

theorem checkConversion_necessary (policy : ProjectionAnnotations) {first next : ProjectionProgram scope decls}
    (converted : SourceConversion (fixedSigmaRules host policy) first.source next.source) :
    checkConversion policy first next = true := by
  apply decide_eq_true
  rw [← first.key_source policy, ← next.key_source policy, converted.fixedSigmaKey_eq]

theorem checkConversion_join (policy : ProjectionAnnotations) {first next : ProjectionProgram scope decls}
    (firstReady : first.Ready host policy) (nextReady : next.Ready host policy)
    (same : checkConversion policy first next = true) :
    ReductionJoin (ContextStep (fixedSigmaRules host policy)) first.source next.source := by
  have shared := normal_eq_of_key policy (SyntaxKey.Tree.number_inj (of_decide_eq_true same))
  exact ⟨first.normal policy, first.normal_reaches policy firstReady,
    shared.symm ▸ next.normal_reaches policy nextReady⟩

/-- This criterion is exact for the finite conversion generated by
the actual rules. Even the reverse direction permits arbitrary
whole-source intermediate terms in the conversion. -/
theorem checkConversion_iff (policy : ProjectionAnnotations) {first next : ProjectionProgram scope decls}
    (firstReady : first.Ready host policy) (nextReady : next.Ready host policy) :
    checkConversion policy first next = true ↔
      SourceConversion (fixedSigmaRules host policy) first.source next.source := by
  refine ⟨fun same => ?_, checkConversion_necessary policy⟩
  obtain ⟨common, toCommon, fromNext⟩ := checkConversion_join policy firstReady nextReady same
  have fromFirst : SourceConversion (fixedSigmaRules host policy) first.source common :=
    toCommon.lift id (fun step => .single (.inl step))
  have fromSecond : SourceConversion (fixedSigmaRules host policy) next.source common :=
    fromNext.lift id (fun step => .single (.inl step))
  exact fromFirst.trans fromSecond.reverse

/-- An independently stated typed comparison of scope-admitted
programs. A common actual terminal term must have an ordinary
derivation with the reported exact reading. -/
def CheckedCommonResult (host : Host) (policy : ProjectionAnnotations)
    (first next : ProjectionProgram scope decls) (reading : InferredMember context) : Prop :=
  first.Ready host policy ∧ next.Ready host policy ∧
    ∃ common, Steps host policy first.source common ∧ Steps host policy next.source common ∧
      (∀ target, ¬ ContextStep (fixedSigmaRules host policy) common target) ∧
      ∃ actual, Derives host common actual ∧ actual.inferredMember = reading

def checkTypedConversion (host : Host) (policy : ProjectionAnnotations) (tests : KanRootTests host)
    (first next : ProjectionProgram scope decls) : Option (InferredMember context) :=
  if first.checkReady host policy tests && next.checkReady host policy tests && checkConversion policy first next then
    observe host (first.normal policy)
  else none

theorem checkTypedConversion_iff (host : Host) (policy : ProjectionAnnotations) (tests : KanRootTests host)
    (first next : ProjectionProgram scope decls) {reading : InferredMember context} :
    checkTypedConversion host policy tests first next = some reading ↔
      CheckedCommonResult host policy first next reading := by
  constructor
  · intro checked
    simp only [checkTypedConversion, Bool.and_eq_true] at checked
    split at checked
    · rename_i good
      rcases good with ⟨⟨firstAt, nextAt⟩, same⟩
      have firstReady := (checkReady_iff host policy tests first).mp firstAt
      have nextReady := (checkReady_iff host policy tests next).mp nextAt
      have shared := normal_eq_of_key policy (SyntaxKey.Tree.number_inj (of_decide_eq_true same))
      rw [← observe_exact] at checked
      obtain ⟨actual, accepted, exactRead⟩ := Option.map_eq_some_iff.mp checked
      exact ⟨firstReady, nextReady, first.normal policy, first.normal_reaches policy firstReady,
        shared.symm ▸ next.normal_reaches policy nextReady, first.normal_terminal policy,
        actual, eliminate_reflects host _ _ accepted, exactRead⟩
    · cases checked
  · rintro ⟨firstReady, nextReady, common, fromFirst, fromNext, terminal, actual, accepted, exactRead⟩
    have firstPath : SourceConversion (fixedSigmaRules host policy) first.source common :=
      fromFirst.lift id (fun step => .single (.inl step))
    have nextPath : SourceConversion (fixedSigmaRules host policy) next.source common :=
      fromNext.lift id (fun step => .single (.inl step))
    have same := checkConversion_necessary policy (firstPath.trans nextPath.reverse)
    have source := (fromFirst.toEquality (fixedSigmaRules_sound host policy)).observe_eq
    have target := ((first.normal_reaches policy firstReady).toEquality (fixedSigmaRules_sound host policy)).observe_eq
    simp only [checkTypedConversion, (checkReady_iff host policy tests first).mpr firstReady,
      (checkReady_iff host policy tests next).mpr nextReady, same, Bool.and_self, ite_true]
    rw [← target, source, ← observe_exact, accepted.accepts, Option.map_some, exactRead]

end ProjectionProgram

namespace FixedSigmaExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open PathConfluenceObstruction (eqIso registry convert_section_heq)
open ProjectionProgram (checkConversion checkTypedConversion)

private abbrev root := Telescope.empty terminal
private def declarations := VariableDeclarations.default root
private abbrev head : Derivation terminal fibrantNat := .given fibrantNat
private def index : Map fibrantNat.family.total naturals := ⟨fun value => value.2, fun _ _ => rfl⟩
private def tailType : Small fibrantNat.family.total := (discreteMotive (fun n => Fin (n + 1))).reindex index
private abbrev tail : Derivation fibrantNat.family.total tailType := .given tailType

private def seven : Section fibrantNat := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def namedLeft (scope : Telescope terminal count) : SurfaceReading scope :=
  .ofDecorated (.given head seven)
private def selectedLeft : SurfaceAt root head := ⟨_, .convert head (eqIso rfl) (namedLeft root).term, rfl⟩

private def selectedType : Small terminal := tailType.reindex selectedLeft.member.member
private abbrev selectedForm : Derivation terminal selectedType := .pull tail selectedLeft.member.member
private def six : Section selectedType :=
  ⟨⟨fun site => ⟨site, ⟨6, by change 6 < 8; decide⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def namedRight (scope : Telescope terminal count) : SurfaceReading scope :=
  .ofDecorated (.given selectedForm six)

private def fixtureCode := selectedType.classify
private def coded := Reading.fromCode fixtureCode
private theorem decodedType : coded.formed.expected.type = selectedType :=
  Russell.decodeFibrant_classify selectedType

private noncomputable def fixtureHost : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ label := by
      classical
      exact if equal : context = terminal then
        if label = 8 then some (equal.symm ▸ (⟨selectedType, selectedForm⟩ : ExpectedType terminal)) else none
      else none
    termName {context} {_} scope label := by
      classical
      by_cases same : context = terminal
      · subst context
        exact if label = 7 then some (namedLeft scope) else if label = 6 then some (namedRight scope) else none
      · exact none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name {context} {_} _ label := by
    classical
    exact if equal : context = terminal then
      if label = 5 then some (equal.symm ▸ fixtureCode) else none
    else none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def policy : ProjectionAnnotations := fun _ side => .name (if side then 8 else 0)
private def leftAtom : ProjectionAtom 0 root.dimensionCount := .name 7
private def rightAtom (wrap : Bool) : ProjectionAtom 0 root.dimensionCount := .codeName 5 (.name 6) wrap
private def projection (wrap : Bool) : ProjectionProgram root declarations := .second head tail leftAtom (rightAtom wrap)
private def ascription (wrap : Bool) : ProjectionProgram root declarations := .ascription (.name 8) (rightAtom wrap)

#guard checkConversion policy (projection true) (ascription false)
#guard !(checkConversion policy (projection true) (.ascription (.name 8) (.name 6)))
#guard !(checkConversion policy (projection true) (.ascription (.name 4) (rightAtom false)))

private theorem selects (reading : SurfaceReading scope) {type : Small context} (form : Derivation context type)
    (same : reading.type = type) :
    registry.query reading.formation form = some (eqIso same) := by
  classical
  change (if exactType : reading.type = type then some (eqIso exactType) else none) = _
  rw [dite_eq_left same]

private def codedRight : SurfaceAt root coded.formed.expected.form :=
  ⟨_, .convert coded.formed.expected.form (eqIso decodedType.symm) (namedRight root).term, rfl⟩
private def rightRead : SurfaceReading root := .ofDecorated (coded.atDecodedFormation codedRight).term
private def selectedRight : SurfaceAt root selectedForm :=
  ⟨_, .convert selectedForm (eqIso decodedType) rightRead.term, rfl⟩

private theorem plainChecked : Derives fixtureHost ((rightAtom false).source (decls := declarations)) rightRead := by
  have named : Lexical.Synthesizes fixtureHost.lexical root declarations (.name 6) (namedRight root) :=
    .name (by simp [fixtureHost])
  have checked : Lexical.Checks fixtureHost.lexical root declarations (.name 6) coded.formed codedRight :=
    .convert named (selects (namedRight root) coded.formed.expected.form decodedType.symm)
  exact .ascribeCode (.codeName (by simp [fixtureHost])) checked

private theorem wrappedChecked : Derives fixtureHost ((rightAtom true).source (decls := declarations)) rightRead := by
  have primitive : PrimitiveCode (Expr.name (kind := .code) (terms := 0) (dimensions := root.dimensionCount) 5) :=
    .name 5
  apply eliminate_reflects fixtureHost
  change checkDecoded fixtureHost root declarations (.quote (.decode (.name 5))) (.name 6) = some rightRead
  unfold checkDecoded
  rw [primitive_quoteDecode_infer fixtureHost declarations primitive]
  exact plainChecked.accepts

private def checkedPair (wrap : Bool) :
    PairPremises fixtureHost head tail (leftAtom.source (decls := declarations)) (rightAtom wrap).source where
  firstReading := namedLeft root
  secondReading := rightRead
  left := selectedLeft
  right := selectedRight
  firstAccepted := .name (by simp [fixtureHost])
  leftSelected := (SurfaceReading.coerce_exact _ registry head selectedLeft).mpr
    ⟨eqIso rfl, selects (namedLeft root) head rfl, rfl⟩
  secondAccepted := by cases wrap
                       · exact plainChecked
                       · exact wrappedChecked
  rightSelected := (SurfaceReading.coerce_exact _ registry selectedForm selectedRight).mpr
    ⟨eqIso decodedType, selects rightRead selectedForm decodedType, rfl⟩

private def atFibre : AnnotationAt fixtureHost root declarations (policy root true) ⟨selectedType, selectedForm⟩ :=
  ⟨none, .typeName (by simp [fixtureHost])⟩

private theorem readyProjection (wrap : Bool) : (projection wrap).Ready fixtureHost policy :=
  ⟨checkedPair wrap, ⟨atFibre⟩⟩

/-- The real second projection and the primitive annotation step
commute, with the new annotation checked at the actual Fin(8) fibre. -/
theorem second_projection_mixed_diamond :
    ContextStep (fixedSigmaRules fixtureHost policy) (projection true).source (ascription true).source ∧
    ContextStep (fixedSigmaRules fixtureHost policy) (projection true).source (projection false).source ∧
    ContextStep (fixedSigmaRules fixtureHost policy) (ascription true).source (ascription false).source ∧
    ContextStep (fixedSigmaRules fixtureHost policy) (projection false).source (ascription false).source := by
  have annotation : ContextStep (fixedSigmaRules fixtureHost policy)
      ((rightAtom true).source (decls := declarations)) (rightAtom false).source :=
    .root (.inr (.lexical (.name 5) wrappedChecked))
  exact ⟨.root (.inl (.second (checkedPair true) atFibre.accepts)),
    .second (.pairRight head tail leftAtom.source annotation), .ascribeBuilt (.name 8) annotation,
    .root (.inl (.second (checkedPair false) atFibre.accepts))⟩

private noncomputable def tests : KanRootTests fixtureHost where
  matchFormation _ _ := Classical.propDecidable _
  matchOffer _ _ _ := Classical.propDecidable _

/-- The exact checked comparison returns the selected finite fibre and
the concrete element six under either schedule. -/
theorem second_projection_mixed_checked :
    selectedType.family.fibre (d := 0) () = Fin 8 ∧
    ((selectedRight.member.member.apply (d := 0) ()).2).val = 6 ∧
    checkTypedConversion fixtureHost policy tests (projection true) (projection false) =
      some ⟨selectedType, selectedRight.member, selectedForm⟩ := by
  have values : HEq (selectedRight.member.member.apply (d := 0) ()) (six.member.apply (d := 0) ()) :=
    (convert_section_heq decodedType rightRead.member ()).trans (convert_section_heq decodedType.symm six ())
  refine ⟨rfl, congrArg (fun (point : selectedType.family.total.At 0) => point.2.val) (eq_of_heq values), ?_⟩
  obtain ⟨_, _, _, atProjection⟩ := second_projection_mixed_diamond
  have normalAt : Derives fixtureHost (ascription false).source (.ofDecorated selectedRight.term) :=
    .ascribeBuilt atFibre.accepts plainChecked (checkedPair false).rightSelected
  apply (ProjectionProgram.checkTypedConversion_iff fixtureHost policy tests _ _).mpr
  exact ⟨readyProjection true, readyProjection false, (ascription false).source,
    (projection true).normal_reaches policy (readyProjection true), .single atProjection,
    (projection true).normal_terminal policy, _, normalAt, rfl⟩

end FixedSigmaExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
