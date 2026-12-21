import CubicalNativeUnifiedNestedKanFull
import CubicalNativeUnifiedPathGlueRetag

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NatCutHeads

open ExtendedHeadDecision (RecursorHead)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open Scoped (Read NaturalOrigin asRead asRead_number)
open WrittenNat (Recognizer checkNat zeroReading succReading chosenMethods recReading)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- Decide the actual written head. A successor uses a recursively
checked arbitrary predecessor, and a variable remains syntactically
neutral. Opaque names are not guessed to be constructor heads. -/
inductive Head (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) :
    Source .synth n scope.dimensionCount → Type 1
  | zero : Head host recognizer decls .zero
  | successor {body : Source .synth n scope.dimensionCount}
      (reading : SurfaceReading scope) (predecessor : Read scope)
      (accepts : Derives host recognizer (_decls := decls) body .synth reading)
      (chosen : checkNat recognizer reading = some predecessor) :
      Head host recognizer decls (.succ body)
  | neutral (index : Fin n) (value : Read scope)
      (chosen : checkNat recognizer (decls.readVariable index) = some value) :
      Head host recognizer decls (.oldSynth (.variable index))

namespace Head

def reading {source : Source .synth n scope.dimensionCount} : Head host recognizer decls source → SurfaceReading scope
  | .zero => zeroReading scope
  | .successor _ predecessor _ _ => succReading predecessor
  | .neutral index _ _ => decls.readVariable index

def chosen {source : Source .synth n scope.dimensionCount} : Head host recognizer decls source → Read scope
  | .zero => Read.zero scope
  | .successor _ predecessor _ _ => predecessor.successor
  | .neutral _ checked _ => checked

theorem accepts {source : Source .synth n scope.dimensionCount} (head : Head host recognizer decls source) :
    Derives host recognizer (_decls := decls) source .synth head.reading := by
  cases head with
  | zero => exact .zero
  | successor reading predecessor bodyAt selected => exact .succ bodyAt selected
  | neutral index value selected => exact .oldSynth (.variable decls index)

theorem reads {source : Source .synth n scope.dimensionCount} (head : Head host recognizer decls source) :
    run host recognizer scope decls source .synth = some head.reading :=
  (run_iff host recognizer _ _ _).mpr head.accepts

noncomputable def detect (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) :
    (source : Source .synth n scope.dimensionCount) → Option (Head host recognizer decls source)
  | .zero => some .zero
  | .succ body => do
    let read ← (run host recognizer scope decls body .synth).attach
    let n ← (checkNat recognizer read.val).attach
    return .successor read.val n.val ((run_iff host recognizer _ _ _).mp read.property) n.property
  | .oldSynth (.variable index) =>
    ((checkNat recognizer (decls.readVariable index)).attach).map fun accepted =>
      .neutral index accepted.val accepted.property
  | _ => none

theorem detect_complete {source : Source .synth n scope.dimensionCount} (head : Head host recognizer decls source) :
    detect host recognizer decls source = some head := by
  cases head with
  | zero => rfl
  | successor reading predecessor bodyAt selected =>
    simp only [detect]
    rw [Option.attach_eq_some _ ⟨reading, (run_iff host recognizer _ _ _).mpr bodyAt⟩]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨predecessor, selected⟩]
    rfl
  | neutral index value selected =>
    simp only [detect]
    rw [Option.attach_eq_some _ ⟨value, selected⟩]
    rfl

end Head

private abbrev FormKey := (context : Presheaf.{0}) × ExpectedType context

private def formKey {context : Presheaf.{0}} {type : Small context}
    (form : FormationCompiler.Derivation context type) : FormKey := ⟨context, ⟨type, form⟩⟩

private abbrev MapKey := (new : Presheaf.{0}) × (old : Presheaf.{0}) × Map new old

private def mapKey {new old : Presheaf.{0}} (map : Map new old) : MapKey := ⟨new, old, map⟩

private def pullView : FormKey → Option (FormKey × MapKey)
  | ⟨_, ⟨_, .pull before change⟩⟩ => some (formKey before, mapKey change)
  | _ => none

private theorem formKey_inj {c d : Presheaf.{0}} {A : Small c} {B : Small d}
    {p : FormationCompiler.Derivation c A} {q : FormationCompiler.Derivation d B} (same : formKey p = formKey q) :
    c = d ∧ HEq A B ∧ HEq p q := by
  have parts := Sigma.mk.inj same
  change c = d ∧ _ at parts
  cases parts.1
  have fields := ExpectedType.mk.inj (eq_of_heq parts.2)
  exact ⟨rfl, heq_of_eq fields.1, fields.2⟩

private theorem mapKey_inj {new old new' old' : Presheaf.{0}} {map : Map new old} {other : Map new' old'}
    (same : mapKey map = mapKey other) : new = new' ∧ old = old' ∧ HEq map other := by
  have parts := Sigma.mk.inj same
  change new = new' ∧ _ at parts
  cases parts.1
  exact ⟨rfl, (Sigma.mk.inj (eq_of_heq parts.2)).1, (Sigma.mk.inj (eq_of_heq parts.2)).2⟩

private theorem given_not_origin {c next : Presheaf.{0}} {A : Small c} {B : Small next}
    {form : FormationCompiler.Derivation next B} (origin : NaturalOrigin form) :
    formKey (.given A) ≠ formKey form := by
  intro same
  have fields := congrArg pullView same
  cases origin <;> contradiction

private theorem origin_unique {c next : Presheaf.{0}} {A : Small c} {B : Small next}
    {form : FormationCompiler.Derivation c A} {other : FormationCompiler.Derivation next B}
    (known : NaturalOrigin form) (found : NaturalOrigin other) (same : formKey form = formKey other) :
    HEq known found := by
  induction known generalizing next with
  | atom map =>
    have fields := congrArg pullView same
    cases found with
    | atom map' =>
      obtain ⟨sites, _, maps⟩ := mapKey_inj (Prod.mk.inj (Option.some.inj fields)).2
      cases sites; cases maps
      rfl
    | pull prior change =>
      exact (given_not_origin prior (Prod.mk.inj (Option.some.inj fields)).1).elim
  | pull prior change ih =>
    have fields := congrArg pullView same
    cases found with
    | atom parameter =>
      exact (given_not_origin prior (Prod.mk.inj (Option.some.inj fields)).1.symm).elim
    | pull after change' =>
      have bodyEq := (Prod.mk.inj (Option.some.inj fields)).1
      have headEq := ih after bodyEq
      obtain ⟨oldSite, carrier, tree⟩ := formKey_inj bodyEq
      obtain ⟨newSite, _, maps⟩ := mapKey_inj (Prod.mk.inj (Option.some.inj fields)).2
      cases oldSite; cases newSite; cases carrier; cases tree; cases maps; cases headEq
      rfl

private theorem origin_canonical {c : Presheaf.{0}} (origin : NaturalOrigin (naturalForm c)) :
    origin = .atom (terminalMap c) :=
  eq_of_heq (origin_unique origin (.atom (terminalMap c)) rfl)

private theorem origin_canonical_pull {old new : Presheaf.{0}} (change : Map new old)
    (origin : NaturalOrigin (.pull (naturalForm old) change)) :
    origin = NaturalOrigin.canonicalPull change :=
  eq_of_heq (origin_unique origin (NaturalOrigin.canonicalPull change) rfl)

theorem value_ext (a b : Read scope) (same : ∀ {d} (site : c.At d), a.number site = b.number site) :
    a.value = b.value := by
  have observer := Scoped.Read.same_observation same
  rw [a.canonicalProof_reads, b.canonicalProof_reads] at observer
  exact eq_of_heq ((InferredMember.mk.injEq ..).mp observer).2.1

private theorem accepted_nat_section (recognizer : Recognizer) {reading : SurfaceReading scope}
    (formation : reading.type = natural c)
    (formed : HEq reading.formation (naturalForm c)) {checked : Read scope}
    (selected : checkNat recognizer reading = some checked) :
    HEq checked.value reading.member := by
  obtain ⟨type, member, term⟩ := reading
  change type = natural c at formation
  subst type
  obtain ⟨origin, rfl⟩ := WrittenNat.checkNat_origin recognizer ⟨_, member, term⟩ selected
  have formedEq : term.read.formation = naturalForm c := eq_of_heq formed
  have project : origin.project.map.value = (PresheafNat.fibrantNat.family.reindexFamilyMap (terminalMap c)).value := by
    have plain : origin.project.map.value =
        (formedEq ▸ origin : NaturalOrigin (naturalForm c)).project.map.value :=
      (NaturalOrigin.transport_project formedEq origin).symm
    exact plain.trans ((congrArg (fun (found : NaturalOrigin (naturalForm c)) => found.project.map.value)
      (origin_canonical (formedEq ▸ origin))).trans (NaturalOrigin.project_atom _))
  apply heq_of_eq
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let rebuilt := asRead (SurfaceReading.ofDecorated term) origin
  have number : rebuilt.number site = (member.member.apply site).2 :=
    (asRead_number (SurfaceReading.ofDecorated term) origin site).trans
      (congrArg (fun (map : Map (natural c).family.total PresheafNat.fibrantNat.family.total) =>
        (map.apply (member.member.apply site)).2) project)
  exact Sigma.ext ((rebuilt.value.indexed site).trans (member.indexed site).symm) (heq_of_eq number)

theorem Head.recognized_value {source : Source .synth n scope.dimensionCount}
    (head : Head host recognizer decls source) {checked : Read scope}
    (selected : checkNat recognizer head.reading = some checked) : checked.value = head.chosen.value := by
  cases head with
  | zero => exact eq_of_heq (accepted_nat_section recognizer rfl HEq.rfl selected)
  | successor reading predecessor bodyAt found =>
    exact eq_of_heq (accepted_nat_section recognizer rfl HEq.rfl selected)
  | neutral index value found => exact congrArg Read.value (Option.some.inj (selected.symm.trans found))

abbrev natScope (scope : Telescope c n) := scope.term (natural c)

abbrev natDecls (decls : VariableDeclarations scope) := decls.termExtension (naturalForm c)

/-- A generated open Nat index with any finite number of written
successor constructors on the actual newest ordinary variable. -/
def variableSpine (scope : Telescope c n) : Nat → Source .synth (n + 1) scope.dimensionCount
  | 0 => .oldSynth (.variable 0)
  | offset + 1 => .succ (variableSpine scope offset)

private def rawDepth : {mode : Judgement} → {n d : Nat} → Source mode n d → Option Nat
  | _, _, _, .oldSynth (.variable index) => if index.val = 0 then some 0 else none
  | _, _, _, .succ body => (rawDepth body).map Nat.succ
  | _, _, _, _ => none
termination_by structural _ _ _ source => source

private theorem rawDepth_complete (scope : Telescope c n) (offset : Nat) :
    rawDepth (variableSpine scope offset) = some offset := by
  induction offset with
  | zero => rfl
  | succ offset prior =>
    change (rawDepth (variableSpine scope offset)).map Nat.succ = some (offset + 1)
    rw [prior]
    rfl

private theorem rawDepth_sound (scope : Telescope c n) {source : Source .synth (n + 1) scope.dimensionCount}
    {offset : Nat} (found : rawDepth source = some offset) : source = variableSpine scope offset := by
  induction offset generalizing source with
  | zero =>
    cases source <;> try simp [rawDepth] at found
    case oldSynth term =>
      cases term <;> simp [rawDepth] at found
      case «variable» index =>
        have fixed : index = 0 := found
        cases fixed
        rfl
  | succ offset prior =>
    cases source <;> try simp [rawDepth] at found
    case oldSynth term => cases term <;> simp [rawDepth] at found
    case succ body =>
      have exact := prior found
      exact congrArg Source.succ exact

/-- Parse the exact written constructor prefix on the newest
ordinary variable. Success carries literal source equality. -/
def spineDepth (scope : Telescope c n) (source : Source .synth (n + 1) scope.dimensionCount) :
    Option {offset : Nat // source = variableSpine scope offset} :=
  match found : rawDepth source with
  | none => none
  | some offset => some ⟨offset, rawDepth_sound scope found⟩

theorem spineDepth_complete (scope : Telescope c n) (offset : Nat) :
    (spineDepth scope (variableSpine scope offset)).isSome = true := by
  unfold spineDepth
  split
  · rename_i absent
    rw [rawDepth_complete] at absent
    contradiction
  · rfl

structure RecursorSyntax (scope : Telescope c n) (source : Source .synth (n + 1) scope.dimensionCount) where
  motive : Source (.russell .formation) ((n + 1) + 1) scope.dimensionCount
  base : Source .check (n + 1) scope.dimensionCount
  step : Source .check ((n + 1) + 2) scope.dimensionCount
  offset : Nat
  writes : source = .recursor motive base step (variableSpine scope offset)

def parseRecursor (scope : Telescope c n) :
    (source : Source .synth (n + 1) scope.dimensionCount) → Option (RecursorSyntax scope source)
  | .recursor motive base step scrutinee =>
    (spineDepth scope scrutinee).map fun found =>
      ⟨motive, base, step, found.val, congrArg (Source.recursor motive base step) found.property⟩
  | _ => none

theorem parseRecursor_complete (scope : Telescope c n)
    (motive : Source (.russell .formation) ((n + 1) + 1) scope.dimensionCount)
    (base : Source .check (n + 1) scope.dimensionCount) (step : Source .check ((n + 1) + 2) scope.dimensionCount)
    (offset : Nat) :
    (parseRecursor scope (.recursor motive base step (variableSpine scope offset))).isSome = true := by
  unfold parseRecursor
  rw [Option.isSome_map]
  exact spineDepth_complete scope offset

private theorem last_number (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {checked : Read (natScope scope)} (selected : checkNat recognizer ((natDecls decls).readVariable 0) = some checked)
    (site : (natural c).family.total.At d) :
    checked.number site = (site.2 : Nat) := by
  let current := (natDecls decls).readVariable 0
  let drop := (natural c).family.projection
  obtain ⟨origin, rfl⟩ := WrittenNat.checkNat_origin recognizer current selected
  have same : origin = NaturalOrigin.canonicalPull drop := origin_canonical_pull drop origin
  let actual : ((natural c).reindex drop).family.total.At d := current.member.member.apply site
  have compared : (origin.project.map.value.apply actual).2 =
      ((NaturalOrigin.canonicalPull drop).project.map.value.apply actual).2 :=
    congrArg (fun found : NaturalOrigin current.formation => (found.project.map.value.apply actual).2) same
  have variableValue : current.member = variableSection (natScope scope) 0 := (natDecls decls).readVariable_member 0
  have atField : (actual.2 : Nat) = ((variableSection (natScope scope) 0).member.apply site).2 :=
    congrArg (fun (read : Section ((natural c).reindex drop)) => ((read.member.apply site).2 : Nat)) variableValue
  have read : (asRead current origin).number site = (origin.project.map.value.apply actual).2 :=
    asRead_number current origin site
  exact read.trans (compared.trans ((NaturalOrigin.canonicalPull_number drop actual).trans atField))

theorem variableSpine_number (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (offset : Nat) {reading : SurfaceReading (natScope scope)} {checked : Read (natScope scope)}
    (accepted : Derives host recognizer (_decls := natDecls decls) (variableSpine scope offset) .synth reading)
    (selected : checkNat recognizer reading = some checked) (site : (natural c).family.total.At d) :
    checked.number site = Nat.add site.2 offset := by
  induction offset generalizing reading checked with
  | zero =>
    have original : Derives host recognizer (_decls := natDecls decls) (variableSpine scope 0) .synth
        ((natDecls decls).readVariable 0) := .oldSynth (.variable (natDecls decls) 0)
    have equal := Option.some.inj (((run_iff host recognizer _ _ _).mpr accepted).symm.trans
        ((run_iff host recognizer _ _ _).mpr original))
    subst reading
    exact last_number recognizer decls selected site
  | succ offset ih =>
    change Derives host recognizer (_decls := natDecls decls) (.succ (variableSpine scope offset)) .synth reading at accepted
    cases accepted with
    | @succ _ _ _ _ _ prior predecessor bodyAt atNat =>
      have same := (Head.successor prior predecessor bodyAt atNat).recognized_value selected
      exact (congrArg (fun (value : Section (natural (natural c).family.total)) => (value.member.apply site).2) same).trans
        (congrArg Nat.succ (ih bodyAt atNat))

/-- The real mixed cut supplies the generated operand as the newest
ordinary declaration. The written spelling is retained but supplies
no semantic head information. -/
def assignment (decls : VariableDeclarations scope) (word : LexicalTerm n scope.dimensionCount)
    (argument : Read scope) : Lexical.SubstitutionContext :=
  Lexical.SubstitutionContext.singleTerm decls (naturalForm c) word argument.value

def assignmentThen (decls : VariableDeclarations scope) (word : LexicalTerm n scope.dimensionCount)
    (argument : Read scope) {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target written) : Lexical.SubstitutionContext :=
  (assignment decls word argument).thenDo target targetDecls geometry

def assignmentChain (decls : VariableDeclarations scope) (word : LexicalTerm n scope.dimensionCount)
    (argument : Read scope) {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target written) :
    NestedKanFull.Chain (assignmentThen decls word argument target targetDecls geometry) :=
  .append (.single (assignment decls word argument)) target targetDecls geometry

inductive Selection (scope : Telescope c n) where
  | zero
  | successor (predecessor : Read scope)
  | pending (operand : Read scope)

def Selection.active : Selection scope → Bool
  | .zero | .successor _ => true
  | .pending _ => false

def Selection.read : Selection scope → Read scope
  | .zero => Read.zero scope
  | .successor predecessor => predecessor.successor
  | .pending operand => operand

/-- Local head selection after a real generated replacement and
further arbitrary mixed substitution. A written successor in the
original prefix suffices even if the remaining operand is open. -/
def select {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) :
    (offset : Nat) → {source : Source .synth n scope.dimensionCount} → Head host recognizer decls source → Selection target
  | 0, _, .zero => .zero
  | 0, _, .successor _ predecessor _ _ => .successor (predecessor.pull target cut)
  | 0, _, .neutral _ checked _ => .pending (checked.pull target cut)
  | offset + 1, _, input => .successor ((input.chosen.pull target cut).offset offset)

theorem select_number {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) (offset : Nat) {source : Source .synth n scope.dimensionCount}
    (input : Head host recognizer decls source) (site : new.At d) :
    ((select target cut offset input).read).number site = input.chosen.number (change.apply site) + offset := by
  cases offset with
  | zero =>
    cases input with
    | zero => rfl
    | successor reading predecessor accepts chosen => exact congrArg Nat.succ (Read.pull_number target cut predecessor site)
    | neutral index checked chosen => exact Read.pull_number target cut checked site
  | succ offset =>
    exact congrArg Nat.succ (((input.chosen.pull target cut).offset_number site offset).trans
      (congrArg (fun value : Nat => value + offset) (Read.pull_number target cut input.chosen site)))

theorem movedSpine_value (decls : VariableDeclarations scope) (word : LexicalTerm n scope.dimensionCount)
    {argument : Source .synth n scope.dimensionCount} (input : Head host recognizer decls argument)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target)
    {written : LexicalSubstitution n scope.dimensionCount k target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry scope target written) (offset : Nat)
    {reading : SurfaceReading (natScope scope)} {oldRead : Read (natScope scope)}
    (accepted : Derives host recognizer (_decls := natDecls decls) (variableSpine scope offset) .synth reading)
    (selected : checkNat recognizer reading = some oldRead) :
    (oldRead.pull target (assignmentThen decls word input.chosen target targetDecls geometry).geometry.code).value =
      (select target geometry.code offset input).read.value := by
  let ctx := assignmentThen decls word input.chosen target targetDecls geometry
  apply value_ext
  intro d site
  exact (Read.pull_number target ctx.geometry.code oldRead site).trans
    ((variableSpine_number host recognizer decls offset accepted selected (ctx.geometry.map.apply site)).trans
      (select_number target geometry.code offset input site).symm)

private theorem emit_congr {M : Small (natural c).family.total} (form : FormationCompiler.Derivation _ M)
    (methods : Methods M) (first next : Read scope) (same : first.value = next.value) :
    (pack (eliminateProof form methods first.proof)).inferredMember =
      (pack (eliminateProof form methods next.proof)).inferredMember := by
  obtain ⟨a, pa⟩ := first
  obtain ⟨b, pb⟩ := next
  change a = b at same
  cases same
  rfl

private def alignProof (wanted actual : NativeCutProof scope)
    (same : wanted.inferredMember = actual.inferredMember) : NativeJudgement true scope wanted.member := by
  obtain ⟨A, a, wanted⟩ := wanted
  obtain ⟨B, b, proof⟩ := actual
  have fields := InferredMember.mk.inj same
  have sameType : A = B := fields.1
  subst B
  have sameMember : a = b := eq_of_heq fields.2.1
  subst b
  exact proof

private theorem alignProof_tree (wanted actual : NativeCutProof scope)
    (same : wanted.inferredMember = actual.inferredMember) :
    (alignProof wanted actual same).tree = actual.proof.tree := by
  obtain ⟨A, a, wanted⟩ := wanted
  obtain ⟨B, b, proof⟩ := actual
  have fields := InferredMember.mk.inj same
  have sameType : A = B := fields.1
  subst B
  have sameMember : a = b := eq_of_heq fields.2.1
  subst b
  rfl

/-- A checked dependent recursor in its original scope with the
    original literal chain of mixed cuts. A calculation of its final
    operand can choose the beta method without changing its syntax. -/
structure RecursorCut (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext) where
  chain : NestedKanFull.Chain ctx
  motive : Source (.russell .formation) (ctx.n + 1) ctx.source.dimensionCount
  base : Source .check ctx.n ctx.source.dimensionCount
  step : Source .check (ctx.n + 2) ctx.source.dimensionCount
  operand : Source .synth ctx.n ctx.source.dimensionCount
  recursor : RecursorHead host recognizer ctx.sourceDecls motive base step operand

namespace RecursorCut

open RecursiveSystemTerms.DependentNat.Substitution
open PathGlueRetag (inverse roundtrip_member)

variable {ctx : SubstitutionContext}

def written (plan : RecursorCut host recognizer ctx) : Written ctx.target ctx.targetDecls .synth :=
  plan.chain.applyWritten (.raw (.recursor plan.motive plan.base plan.step plan.operand))

def original (plan : RecursorCut host recognizer ctx) : NativeCutProof ctx.source :=
  NativeCutProof.ofReading plan.recursor.reading

def compiled (plan : RecursorCut host recognizer ctx) : NativeCutProof ctx.target :=
  plan.chain.applyNative plan.original

theorem compiles (plan : RecursorCut host recognizer ctx) :
    NativeTerms.compile host recognizer plan.written = some plan.compiled := by
  let body : Written ctx.source ctx.sourceDecls .synth :=
    .raw (.recursor plan.motive plan.base plan.step plan.operand)
  have accepted := (run_iff host recognizer _ _ _).mpr plan.recursor.accepts
  have bodyRead : NativeTerms.compile host recognizer body = some plan.original := by
    simp only [body, NativeTerms.compile, accepted, original]
    rfl
  exact (plan.chain.compiles host recognizer body).trans (congrArg (Option.map plan.chain.applyNative) bodyRead)

private abbrev form (plan : RecursorCut host recognizer ctx) := plan.recursor.family.expected.form

private abbrev methods (plan : RecursorCut host recognizer ctx) :=
  chosenMethods plan.form plan.recursor.atZero plan.recursor.atStep

private abbrev cut (_plan : RecursorCut host recognizer ctx) := ctx.geometry.code

private abbrev localMotive (plan : RecursorCut host recognizer ctx) :=
  (movedMotive plan.form ctx.geometry.map).tree

private abbrev localMethods (plan : RecursorCut host recognizer ctx) :=
  movedMethods plan.form ctx.geometry.map plan.methods

private abbrev decoded (plan : RecursorCut host recognizer ctx) := plan.recursor.natMember

abbrev moved (plan : RecursorCut host recognizer ctx) :=
  plan.decoded.pull ctx.target plan.cut

private def rebuilt (plan : RecursorCut host recognizer ctx) : NativeCutProof ctx.target :=
  rebuildElimination (target := ctx.target) plan.form plan.cut plan.methods plan.decoded

private def returned (plan : RecursorCut host recognizer ctx)
    (actual : NativeJudgement true ctx.target plan.rebuilt.member) : NativeCutProof ctx.target :=
  let iso := (resultFrame (target := ctx.target) plan.form plan.cut plan.decoded).identityIso
  let undo := NativeJudgement.convert (.pull plan.original.proof.formation ctx.geometry.map) (inverse iso) actual
  plan.chain.retag plan.original undo

private theorem returned_tree (plan : RecursorCut host recognizer ctx)
    (actual : NativeJudgement true ctx.target plan.rebuilt.member) : (plan.returned actual).proof.tree = actual.tree :=
  rfl

private theorem returned_aligned_tree (plan : RecursorCut host recognizer ctx)
    (actual : NativeCutProof ctx.target) (same : plan.rebuilt.inferredMember = actual.inferredMember) :
    (plan.returned (alignProof plan.rebuilt actual same)).proof.tree = actual.proof.tree :=
  (plan.returned_tree _).trans (alignProof_tree _ _ same)

private theorem returned_reads (plan : RecursorCut host recognizer ctx)
    (actual : NativeJudgement true ctx.target plan.rebuilt.member) :
    (plan.returned actual).inferredMember = plan.compiled.inferredMember := by
  let movedCut := cutElimination (target := ctx.target) plan.form plan.cut plan.methods plan.decoded
  have build := elimination_reads (target := ctx.target) plan.form plan.cut plan.methods plan.decoded
  have member : movedCut.member = plan.rebuilt.member := eq_of_heq (InferredMember.mk.inj build).2.1
  let iso := (resultFrame (target := ctx.target) plan.form plan.cut plan.decoded).identityIso
  have original :
      convert (inverse iso) plan.rebuilt.member = plan.original.member.pull ctx.geometry.map :=
    (congrArg (convert (inverse iso)) member.symm).trans (roundtrip_member iso _)
  have literal := (congrArg (convert (plan.chain.restoreFrame plan.original).identityIso) original).trans
    (plan.chain.restore_member plan.original)
  exact congrArg (InferredMember.mk _ · plan.compiled.proof.formation) literal

/-- The head decision retains the actual whole zero or successor
method proof under the generated mixed cut. The returned judgement
uses the original literal nested result formation. -/
private def betaWith (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value)
    (atZero : NativeJudgement true ctx.source plan.methods.atZero)
    (atStep : NativeJudgement true (stepScope ctx.source plan.recursor.family.expected.type) plan.methods.atStep) :
    Option {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} :=
  match selection with
  | .pending _ => none
  | .zero =>
    let zeroProof := moveZero (target := ctx.target) plan.form plan.cut plan.methods
      atZero
    let reduct := zeroReduct plan.localMotive zeroProof
    have same : plan.moved.value = (Read.zero ctx.target).value := reads
    have beta := (emit_congr plan.localMotive plan.localMethods plan.moved (Read.zero ctx.target) same).trans
      (zeroBeta_exact plan.localMotive plan.localMethods zeroProof)
    let actual := alignProof plan.rebuilt reduct beta
    some ⟨plan.returned actual, plan.returned_reads actual⟩
  | .successor predecessor =>
    let stepProof := moveStep (target := ctx.target) plan.form plan.cut plan.methods
      atStep
    let reduct := successorReduct plan.localMotive plan.localMethods predecessor.value stepProof
    have same : plan.moved.value = predecessor.successor.value := reads
    have beta := (emit_congr plan.localMotive plan.localMethods plan.moved predecessor.successor same).trans
      (successorBeta_exact plan.localMotive plan.localMethods stepProof)
    let actual := alignProof plan.rebuilt reduct beta
    some ⟨plan.returned actual, plan.returned_reads actual⟩

def beta (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    Option {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} :=
  plan.betaWith selection reads plan.recursor.atZero.term.read.allowCuts plan.recursor.atStep.term.read.allowCuts

/-- For a decreasing head step use a supplied leaf at the exact
checked formation and member of the selected original method. The
actual mixed cut is still emitted below the chosen dependent frame. -/
def leafBeta (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    Option {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} :=
  plan.betaWith selection reads (.supplied (.pull plan.form zero.member) plan.methods.atZero)
    (.supplied (.pull plan.form (stepIndex plan.recursor.family.expected.type)) plan.methods.atStep)

theorem beta_available (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    (plan.beta selection reads).isSome = selection.active := by
  cases selection <;> rfl

theorem leafBeta_available (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    (plan.leafBeta selection reads).isSome = selection.active := by
  cases selection <;> rfl

theorem beta_replays (plan : RecursorCut host recognizer ctx)
    {selection : Selection ctx.target} {reads : plan.moved.value = selection.read.value}
    (reduct : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember})
    (_selected : plan.beta selection reads = some reduct) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization plan.compiled reduct.val :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital reduct.property.symm)

theorem leafBeta_tree (plan : RecursorCut host recognizer ctx)
    {selection : Selection ctx.target} {reads : plan.moved.value = selection.read.value}
    {red : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember}}
    (selected : plan.leafBeta selection reads = some red) : red.val.proof.tree = .node .leaf [] := by
  unfold leafBeta betaWith at selected
  split at selected
  · contradiction
  · have trees := congrArg (fun certificate : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} =>
        certificate.val.proof.tree) (Option.some.inj selected)
    exact trees.symm.trans ((plan.returned_aligned_tree _ _).trans rfl)
  · have trees := congrArg (fun certificate : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember} =>
        certificate.val.proof.tree) (Option.some.inj selected)
    exact trees.symm.trans ((plan.returned_aligned_tree _ _).trans rfl)

theorem compiled_tree (plan : RecursorCut host recognizer ctx) :
    plan.compiled.proof.tree =
      .node .apply [.node .lambda [.node .leaf []], plan.decoded.proof.tree] := by
  refine (plan.chain.tree plan.original).trans ?_
  let proof := pack (eliminateProof plan.form plan.methods plan.decoded.proof)
  change (NativeCutProof.ofReading proof.normalReading).proof.tree = _
  rw [NativeCutProof.ofReading_normalReading proof]
  change proof.proof.normalizeCuts.allowCuts.tree = _
  rw [← proof.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate, NativeJudgement.normalizeCuts_tree]
  rfl

theorem leafBeta_decreases (plan : RecursorCut host recognizer ctx)
    {selection : Selection ctx.target} {reads : plan.moved.value = selection.read.value}
    {red : {next : NativeCutProof ctx.target // next.inferredMember = plan.compiled.inferredMember}}
    (selected : plan.leafBeta selection reads = some red) :
    sizeOf red.val.proof.tree < sizeOf plan.compiled.proof.tree := by
  rw [plan.leafBeta_tree selected, plan.compiled_tree]
  simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

end RecursorCut

/-- The actual generated open recursor and its typed lexical cut
assignment. Subsequent geometry moves any dimensions/faces and all
remaining ordinary declarations of the context. -/
structure Program (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (targetDecls : VariableDeclarations target) where
  argument : Source .synth n scope.dimensionCount
  index : Head host recognizer decls argument
  word : LexicalTerm n scope.dimensionCount
  nextWritten : LexicalSubstitution n scope.dimensionCount k target.dimensionCount
  geometry : LexicalSubstitution.Geometry scope target nextWritten
  offset : Nat
  motive : Source (.russell .formation) ((n + 1) + 1) scope.dimensionCount
  base : Source .check (n + 1) scope.dimensionCount
  step : Source .check ((n + 1) + 2) scope.dimensionCount
  recursor : RecursorHead host recognizer (natDecls decls) motive base step (variableSpine scope offset)

namespace Program

open RecursiveSystemTerms.DependentNat.Substitution
open PathGlueRetag (inverse roundtrip_member)

variable {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} {targetDecls : VariableDeclarations target}

def context (program : Program host recognizer decls target targetDecls) : Lexical.SubstitutionContext :=
  assignmentThen decls program.word program.index.chosen target targetDecls program.geometry

def chain (program : Program host recognizer decls target targetDecls) : NestedKanFull.Chain program.context :=
  assignmentChain decls program.word program.index.chosen target targetDecls program.geometry

def asCut (program : Program host recognizer decls target targetDecls) :
    RecursorCut host recognizer program.context :=
  ⟨program.chain, program.motive, program.base, program.step, variableSpine scope program.offset, program.recursor⟩

def written (program : Program host recognizer decls target targetDecls) : Written target targetDecls .synth :=
  program.asCut.written

def original (program : Program host recognizer decls target targetDecls) : NativeCutProof (natScope scope) :=
  program.asCut.original

def compiled (program : Program host recognizer decls target targetDecls) : NativeCutProof target :=
  program.asCut.compiled

theorem compiles (program : Program host recognizer decls target targetDecls) :
    NativeTerms.compile host recognizer program.written = some program.compiled :=
  program.asCut.compiles

def selection (program : Program host recognizer decls target targetDecls) : Selection target :=
  select target program.geometry.code program.offset program.index

theorem selection_exact (program : Program host recognizer decls target targetDecls) :
    (program.recursor.natMember.pull target program.context.geometry.code).value = program.selection.read.value :=
  movedSpine_value decls program.word program.index target targetDecls program.geometry program.offset
    program.recursor.inputAt program.recursor.recognized

def beta (program : Program host recognizer decls target targetDecls) :
    Option {next : NativeCutProof target // next.inferredMember = program.compiled.inferredMember} :=
  program.asCut.beta program.selection program.selection_exact

def leafBeta (program : Program host recognizer decls target targetDecls) :
    Option {next : NativeCutProof target // next.inferredMember = program.compiled.inferredMember} :=
  program.asCut.leafBeta program.selection program.selection_exact

theorem beta_available (program : Program host recognizer decls target targetDecls) :
    program.beta.isSome = program.selection.active :=
  program.asCut.beta_available program.selection program.selection_exact

theorem beta_replays (program : Program host recognizer decls target targetDecls)
    (reduct : {next : NativeCutProof target // next.inferredMember = program.compiled.inferredMember})
    (selected : program.beta = some reduct) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization program.compiled reduct.val :=
  program.asCut.beta_replays reduct selected

theorem leafBeta_tree (program : Program host recognizer decls target targetDecls)
    {red : {next : NativeCutProof target // next.inferredMember = program.compiled.inferredMember}}
    (selected : program.leafBeta = some red) : red.val.proof.tree = .node .leaf [] :=
  program.asCut.leafBeta_tree selected

theorem compiled_tree (program : Program host recognizer decls target targetDecls) :
    program.compiled.proof.tree =
      .node .apply [.node .lambda [.node .leaf []], program.recursor.natMember.proof.tree] :=
  program.asCut.compiled_tree

theorem leafBeta_decreases (program : Program host recognizer decls target targetDecls)
    {red : {next : NativeCutProof target // next.inferredMember = program.compiled.inferredMember}}
    (selected : program.leafBeta = some red) :
    sizeOf red.val.proof.tree < sizeOf program.compiled.proof.tree :=
  program.asCut.leafBeta_decreases selected

end Program

/-- A decreasing root exists only when the generated written
substitution exposes one of the two constructor cases. The resulting
leaf retains the actual method's section, formation and typed cut. -/
inductive Root : {new : Presheaf.{0}} → {k : Nat} → {target : Telescope new k} →
    NativeCutProof target → NativeCutProof target → Prop where
  | generated {c new : Presheaf.{0}} {n k : Nat} {scope : Telescope c n} {target : Telescope new k}
      {host : Host} {recognizer : Recognizer} {decls : VariableDeclarations scope}
      {targetDecls : VariableDeclarations target} (program : Program host recognizer decls target targetDecls)
      {next : {proof : NativeCutProof target // proof.inferredMember = program.compiled.inferredMember}}
      (selected : program.leafBeta = some next) : Root program.compiled next.val
  | observed {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} (plan : RecursorCut host recognizer ctx)
      (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value)
      {next : {proof : NativeCutProof ctx.target // proof.inferredMember = plan.compiled.inferredMember}}
      (selected : plan.leafBeta selection reads = some next) : Root plan.compiled next.val

theorem Root.reads {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} {first next : NativeCutProof target}
    (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | @generated _ _ _ _ _ _ _ _ _ _ program next selected => exact next.property.symm
  | @observed _ _ _ plan selection reads next selected => exact next.property.symm

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro c n scope first next move
  change Root first next at move
  cases move with
  | generated program selected => exact program.leafBeta_decreases selected
  | observed plan selection reads selected => exact plan.leafBeta_decreases selected

theorem Root.replays {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} {first next : NativeCutProof target}
    (move : Root first next) : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

def Program.rankedReduct {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} {targetDecls : VariableDeclarations target}
    (program : Program host recognizer decls target targetDecls) :
    Option {next : NativeCutProof target // Root program.compiled next} :=
  match selected : program.leafBeta with
  | none => none
  | some red => some ⟨red.val, .generated program selected⟩

def RecursorCut.rankedReduct {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    Option {next : NativeCutProof ctx.target // Root plan.compiled next} :=
  match selected : plan.leafBeta selection reads with
  | none => none
  | some red => some ⟨red.val, .observed plan selection reads selected⟩

theorem RecursorCut.rankedReduct_available {ctx : SubstitutionContext} (plan : RecursorCut host recognizer ctx)
    (selection : Selection ctx.target) (reads : plan.moved.value = selection.read.value) :
    (plan.rankedReduct selection reads).isSome = selection.active := by
  have available := plan.leafBeta_available selection reads
  unfold RecursorCut.rankedReduct
  split
  · rename_i selected
    rw [selected] at available
    exact available
  · rename_i next selected
    rw [selected] at available
    exact available

def mixedNatHead {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} (proof : NativeCutProof target) : Bool :=
  match proof.proof.tree with
  | .node .apply [.node .lambda [.node .leaf []], _] => true
  | _ => false

theorem Root.mixedNatHead {new : Presheaf.{0}} {k : Nat} {target : Telescope new k} {first next : NativeCutProof target}
    (move : Root first next) : mixedNatHead first = true := by
  cases move with
  | generated program selected =>
    change (match program.compiled.proof.tree with
      | .node .apply [.node .lambda [.node .leaf []], _] => true
      | _ => false) = true
    rw [program.compiled_tree]
  | observed plan selection reads selected =>
    change (match plan.compiled.proof.tree with
      | .node .apply [.node .lambda [.node .leaf []], _] => true
      | _ => false) = true
    rw [plan.compiled_tree]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NatCutHeads
