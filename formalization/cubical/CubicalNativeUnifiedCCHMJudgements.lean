import CubicalNativeUnifiedCCHMSyntax

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches endpointSite pathType formPath)
open Lexical (TypeReading IntroductionSite choosePi chooseSigma choosePath chooseGlue)
open ExpectedType (lambdaResult pairResult introducePath introduceGlue)
open WrittenNat (Recognizer checkNat zeroReading succReading recReading)
open Scoped (Read)
open MixedNat (rowScope rowForm SystemEvidence systemReading checkSystem checkSystem_exact)

set_option maxHeartbeats 3200000
noncomputable section

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

/-- Independent formation and term judgments share the written source.
    All premises are checked before the original native operation is used. -/
inductive Derives (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      {mode : Judgement} → Source mode n scope.dimensionCount → (goal : Goal c mode) → Output scope goal → Prop
  | oldSynth {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : LexicalTerm n scope.dimensionCount} {result : SurfaceReading scope}
      (accepted : Lexical.Synthesizes host.lexical scope decls term result) :
      Derives host recognizer (_decls := decls) (.oldSynth term) .synth result
  | oldCheck {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : LexicalTerm n scope.dimensionCount} {goal : TypeReading c} {result : SurfaceAt scope goal.expected.form}
      (accepted : Lexical.Checks host.lexical scope decls term goal result) :
      Derives host recognizer (_decls := decls) (.oldCheck term) (.check goal) result
  | ascribe {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount} {term : Source .check n scope.dimensionCount}
      {goal : TypeReading c} {result : SurfaceAt scope goal.expected.form}
      (formed : Derives host recognizer (_decls := decls) type (.russell .formation) goal)
      (checked : Derives host recognizer (_decls := decls) term (.check goal) result) :
      Derives host recognizer (_decls := decls) (.ascribe type term) .synth (.ofDecorated result.term)
  | ascribeCode {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {code : Source (.russell .code) n scope.dimensionCount} {term : Source .check n scope.dimensionCount}
      {reading : Reading c} {result : SurfaceAt scope reading.formed.expected.form}
      (formed : Derives host recognizer (_decls := decls) code (.russell .code) reading)
      (checked : Derives host recognizer (_decls := decls) term (.check reading.formed) result) :
      Derives host recognizer (_decls := decls) (.ascribeCode code term) .synth
        (.ofDecorated (reading.atDecodedFormation result).term)
  | convert {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : Source .synth n scope.dimensionCount} {goal : TypeReading c}
      {reading : SurfaceReading scope} {result : SurfaceAt scope goal.expected.form}
      (inferred : Derives host recognizer (_decls := decls) term .synth reading)
      (converted : reading.coerce host.lexical.conversions goal.expected.form = some result) :
      Derives host recognizer (_decls := decls) (.convert term) (.check goal) result
  | lambda {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .check (n + 1) scope.dimensionCount} {goal : TypeReading c}
      {domain : Small c} {range : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation _ range}
      {site : IntroductionSite goal.expected ⟨domain.pi range, .pi head tail⟩}
      {inside : SurfaceAt (scope.term domain) tail}
      (chosen : choosePi goal.expected = some ⟨_, site, .formed head tail⟩)
      (bodyAt : Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside) :
      Derives host recognizer (_decls := decls) (.lambda body) (.check goal) (site.finish (lambdaResult head inside))
  | apply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {fn : Source .synth n scope.dimensionCount} {arg : Source .check n scope.dimensionCount}
      {function : SurfaceReading scope} {head : SurfaceReading.ProductHead scope} {operand : SurfaceAt scope head.head}
      (fnAt : Derives host recognizer (_decls := decls) fn .synth function)
      (selected : function.productHead = some head)
      (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head.head⟩, none⟩) operand) :
      Derives host recognizer (_decls := decls) (.apply fn arg) .synth (head.applyExact operand.term)
  | pair {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {lhs rhs : Source .check n scope.dimensionCount} {goal : TypeReading c}
      {domain : Small c} {range : Small domain.family.total}
      {head : Derivation c domain} {tail : Derivation _ range}
      {site : IntroductionSite goal.expected ⟨domain.sigma range, .sigma head tail⟩}
      {first : SurfaceAt scope head} {next : SurfaceAt scope (.pull tail first.member.member)}
      (chosen : chooseSigma goal.expected = some ⟨_, site, .formed head tail⟩)
      (left : Derives host recognizer (_decls := decls) lhs (.check ⟨⟨_, head⟩, none⟩) first)
      (right : Derives host recognizer (_decls := decls) rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) next) :
      Derives host recognizer (_decls := decls) (.pair lhs rhs) (.check goal) (site.finish (pairResult tail first next))
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.first = some result) :
      Derives host recognizer (_decls := decls) (.first body) .synth result
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.second = some result) :
      Derives host recognizer (_decls := decls) (.second body) .synth result
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .check n (scope.dimensionCount + 1)} {goal : TypeReading c}
      {ambient : Ambient c} {form : Derivation _ ambient} {ends : Endpoints ambient}
      {site : IntroductionSite goal.expected ⟨pathType ends, formPath form ends⟩}
      {inside : SurfaceAt scope.dimension form} {boundary : DependentPaths.BoundaryCheck ambient}
      (chosen : choosePath host.lexical goal = some ⟨_, site, .formed form ends⟩)
      (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
      (offered : host.lexical.pathBoundary ambient = some boundary) (fits : BoundaryMatches inside.member ends) :
      Derives host recognizer (_decls := decls) (.path body) (.check goal) (site.finish (introducePath form ends inside fits))
  | pathApply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {position : Dimension scope.dimensionCount}
      {entry result : SurfaceReading scope} (bodyAt : Derives host recognizer (_decls := decls) body .synth entry)
      (selected : entry.pathApplyScoped position = some result) :
      Derives host recognizer (_decls := decls) (.pathApply body position) .synth result
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {base part : Source .check n scope.dimensionCount} {goal : TypeReading c}
      {formed : DependentGlue.Formation c} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
      {whole : SurfaceAt scope formed.base} {localPart : SurfaceAt (scope.face formed.input.face) formed.part}
      {boundary : DependentGlue.BoundaryCheck formed.input}
      (chosen : chooseGlue goal.expected = some ⟨_, site, .formed formed⟩)
      (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
      (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
        part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
      (offered : host.lexical.glueBoundary formed.input = some boundary)
      (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
      Derives host recognizer (_decls := decls) (.glue base part) (.check goal) (site.finish (introduceGlue formed whole localPart fits))
  | unglue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry result : SurfaceReading scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (selected : entry.unglue = some result) :
      Derives host recognizer (_decls := decls) (.unglue body) .synth result
  | compose {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)} {cap : Source .synth n scope.dimensionCount}
      {guards : Fin width → Dimension scope.dimensionCount} {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      {ambient : TypeReading (Russell.UATransport.intervalProduct c)} {lower : SurfaceReading scope}
      {sides : (i : Fin width) → SurfaceReading (.dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))}
      (familyAt : Derives host recognizer (_decls := decls.dimensionExtension) family (.russell .formation) ambient)
      (capAt : Derives host recognizer (_decls := decls) cap .synth lower)
      (wallsAt : ∀ i, Derives host recognizer (_decls := (decls.faceExtension
        (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension) (walls i) .synth (sides i))
      (boundary : CutBoundary.KanPremises host.lexical ambient lower ⟨width, fun i => WrittenFace.ofScoped scope (guards i), sides⟩) :
      Derives host recognizer (_decls := decls) (.compose family cap guards walls) .synth boundary.result
  | system {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {rows : Fin width → Source .check n scope.dimensionCount} {formed : TypeReading c}
      {checked : ∀ i, SurfaceAt (rowScope scope (guards i)) (rowForm formed.expected.form scope (guards i))}
      (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) formed)
      (rowsAt : ∀ i, Derives host recognizer (_decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
        (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (checked i))
      (evidence : SystemEvidence formed.expected.form guards checked) :
      Derives host recognizer (_decls := decls) (.system type guards rows) .synth (systemReading formed.expected.form guards checked evidence)
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
      Derives host recognizer (_decls := decls) .zero .synth (zeroReading scope)
  | succ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {body : Source .synth n scope.dimensionCount} {entry : SurfaceReading scope} {value : Read scope}
      (bodyAt : Derives host recognizer (_decls := decls) body .synth entry) (isNat : checkNat recognizer entry = some value) :
      Derives host recognizer (_decls := decls) (.succ body) .synth (succReading value)
  | recursor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {motive : Source (.russell .formation) (n + 1) scope.dimensionCount} {base : Source .check n scope.dimensionCount}
      {step : Source .check (n + 2) scope.dimensionCount} {input : Source .synth n scope.dimensionCount}
      {family : TypeReading (natural c).family.total}
      {first : SurfaceAt scope (.pull family.expected.form zero.member)}
      {next : SurfaceAt (stepScope scope family.expected.type) (.pull family.expected.form (stepIndex family.expected.type))}
      {entry : SurfaceReading scope} {value : Read scope}
      (formed : Derives host recognizer (_decls := decls.termExtension (naturalForm c)) motive (.russell .formation) family)
      (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) first)
      (stepAt : Derives host recognizer (_decls := stepDecls decls family.expected.form)
        step (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) next)
      (argAt : Derives host recognizer (_decls := decls) input .synth entry)
      (isNat : checkNat recognizer entry = some value) :
      Derives host recognizer (_decls := decls) (.recursor motive base step input) .synth
        (recReading family.expected.form first next value)


  | oldFormation {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {written : Expr kind n scope.dimensionCount} {result : kind.Result c}
      (accepted : LexicalRussell.Direct.Forms host scope decls written result) :
      Derives host recognizer (_decls := decls) (.oldFormation written) (.russell kind) result
  | pi {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Source (.russell kind) n scope.dimensionCount} {codomain : Source (.russell kind) (n + 1) scope.dimensionCount}
      {head : kind.Result c} {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Derives host recognizer (_decls := decls) domain (.russell kind) head)
      (next : Derives host recognizer (_decls := decls.termExtension (kind.formed head).expected.form) codomain (.russell kind) tail) :
      Derives host recognizer (_decls := decls) (.pi domain codomain) (.russell kind) (kind.pi head tail)
  | sigma {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Source (.russell kind) n scope.dimensionCount} {codomain : Source (.russell kind) (n + 1) scope.dimensionCount}
      {head : kind.Result c} {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Derives host recognizer (_decls := decls) domain (.russell kind) head)
      (next : Derives host recognizer (_decls := decls.termExtension (kind.formed head).expected.form) codomain (.russell kind) tail) :
      Derives host recognizer (_decls := decls) (.sigma domain codomain) (.russell kind) (kind.sigma head tail)
  | pathType {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Source (.russell kind) n (scope.dimensionCount + 1)} {lower upper : Source .check n scope.dimensionCount}
      {opened : kind.Result (Russell.UATransport.intervalProduct c)}
      {low : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite c false))}
      {high : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite c true))}
      (line : Derives host recognizer (_decls := decls.dimensionExtension) family (.russell kind) opened)
      (lowerAt : Derives host recognizer (_decls := decls) lower
        (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c false)⟩, none⟩) low)
      (upperAt : Derives host recognizer (_decls := decls) upper
        (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c true)⟩, none⟩) high) :
      Derives host recognizer (_decls := decls) (.pathType family lower upper) (.russell kind) (kind.path opened low high)
  | observe {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : Source .synth n scope.dimensionCount} {meaning : Nat} {reading : SurfaceReading scope}
      {interpretation : Map reading.type.family.total russellUniverse.{0}}
      (checked : Derives host recognizer (_decls := decls) term .synth reading)
      (offered : host.meaning scope reading.type meaning = some interpretation) :
      Derives host recognizer (_decls := decls) (.observe term meaning) (.russell .code) (Reading.fromCarrier reading.member interpretation)
  | quote {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Source (.russell .formation) n scope.dimensionCount} {reading : Lexical.TypeReading c}
      (formed : Derives host recognizer (_decls := decls) type (.russell .formation) reading) :
      Derives host recognizer (_decls := decls) (.quote type) (.russell .code) (Reading.fromFormation reading)
  | decode {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {code : Source (.russell .code) n scope.dimensionCount} {reading : Reading c}
      (formed : Derives host recognizer (_decls := decls) code (.russell .code) reading) :
      Derives host recognizer (_decls := decls) (.decode code) (.russell .formation) (decoded reading)
  | glueType {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {guard : Dimension scope.dimensionCount} {base part : Source (.russell .formation) n scope.dimensionCount}
      {forward : Source .check n scope.dimensionCount}
      {label : Nat} {reading : LexicalGlueSource.Reading scope guard}
      (formedBase : Derives host recognizer (_decls := decls) base (.russell .formation) reading.base)
      (formedPart : Derives host recognizer (_decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face)
        part (.russell .formation) reading.part)
      (checked : Derives host recognizer (_decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face)
        forward (.check (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior scope guard) reading.base.expected
          reading.part.expected)) reading.forward)
      (offered : host.extension (scope.face (LexicalGlueSource.exterior scope guard).face)
        (LexicalGlueSource.forwardMap reading.forward.member) label = some reading.extension) :
      Derives host recognizer (_decls := decls) (.glueType guard base part forward label) (.russell .formation) reading.asType

theorem soundFuel (host : Host) (recognizer : Recognizer) (fuel : Nat) :
    ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {mode : Judgement} (term : Source mode n scope.dimensionCount) (goal : Goal c mode) {result : Output scope goal},
      runFuel host recognizer fuel scope decls term goal = some result →
        Derives host recognizer (_decls := decls) term goal result := by
  induction fuel with
  | zero =>
    intro c n scope decls mode term goal result accepted
    cases accepted
  | succ fuel ih =>
    intro c n scope decls mode term goal result accepted
    cases term with
    | oldSynth term =>
      cases goal
      exact .oldSynth ((Lexical.synthesize_iff host.lexical scope decls term result).mp accepted)
    | oldCheck term =>
      cases goal with
      | check expected => exact .oldCheck ((Lexical.check_iff host.lexical scope decls term expected result).mp accepted)
    | ascribe type body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨goal, formed, localRead, reads, rfl⟩ := accepted
      exact .ascribe (ih type (.russell .formation) formed)
        (ih body (.check goal) reads)
    | ascribeCode code body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨reading, formed, localRead, reads, rfl⟩ := accepted
      exact .ascribeCode (ih code (.russell .code) formed) (ih body (.check reading.formed) reads)
    | convert body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
        obtain ⟨entry, inferred, converted⟩ := accepted
        exact .convert (ih body .synth inferred) converted
    | lambda body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨⟨_, _⟩, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed head tail =>
          obtain ⟨bodyRead, readBody, rfl⟩ := (ExpectedType.checkLambdaAt_exact head tail _ localRead).mp reads
          exact .lambda chosen (ih (scope := scope.term _) (decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) readBody)
    | apply fn arg =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨function, fnRead, head, selected, operand, argRead, rfl⟩ := accepted
      exact .apply (ih fn .synth fnRead) selected (ih arg (.check ⟨⟨_, head.head⟩, none⟩) argRead)
    | pair lhs rhs =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨⟨_, _⟩, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed head tail =>
          obtain ⟨first, readFirst, next, readNext, rfl⟩ := (ExpectedType.checkPairAt_exact head tail _ _ localRead).mp reads
          exact .pair chosen (ih lhs (.check ⟨⟨_, head⟩, none⟩) readFirst)
            (ih rhs (.check ⟨⟨_, .pull tail first.member.member⟩, none⟩) readNext)
    | first body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .first (ih body .synth reads) selected
    | second body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .second (ih body .synth reads) selected
    | path body =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨_, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed form ends =>
          obtain ⟨inside, boundary, readBody, offered, fits, rfl⟩ :=
            (ExpectedType.StandardPathHead.checkOptional_formed_exact form ends _ _ localRead).mp reads
          exact .path chosen (ih (scope := scope.dimension) (decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) readBody) offered fits
    | pathApply body position =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .pathApply (ih body .synth reads) selected
    | glue base part =>
      cases goal with
      | check goal =>
        simp only [runFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
        obtain ⟨⟨_, site, view⟩, chosen, localRead, reads, rfl⟩ := accepted
        cases view with
        | formed formed =>
          obtain ⟨whole, localPart, boundary, readBase, readPart, offered, fits, rfl⟩ :=
            (ExpectedType.GlueHead.checkOptional_formed_exact formed _ _ _ localRead).mp reads
          exact .glue chosen (ih base (.check ⟨⟨_, formed.base⟩, none⟩) readBase)
            (ih (scope := scope.face formed.input.face) (decls := decls.faceExtension formed.input.face)
              part (.check ⟨⟨_, formed.part⟩, none⟩) readPart) offered fits
    | unglue body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨entry, reads, selected⟩ := accepted
      exact .unglue (ih body .synth reads) selected
    | compose family cap guards walls =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨ambient, familyAt, lower, lowerAt, sides, sidesAt, checked⟩ := accepted
      obtain ⟨boundary, rfl⟩ := (CutBoundary.compose_exact _ _ _ _ _).mp checked
      exact .compose (ih (scope := scope.dimension) (decls := decls.dimensionExtension) family (.russell .formation) familyAt) (ih cap .synth lowerAt)
        (fun i => ih (scope := .dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))
          (decls := (decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension)
          (walls i) .synth (allTable_get sidesAt i)) boundary
    | system type guards rows =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨formed, typeAt, checked, rowsAt, result⟩ := accepted
      obtain ⟨evidence, rfl⟩ := (checkSystem_exact _ _ _ _).mp result
      exact .system (ih type (.russell .formation) typeAt)
        (fun i => ih (scope := rowScope scope (guards i))
          (decls := decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face)
          (rows i) (.check ⟨⟨_, rowForm formed.expected.form scope (guards i)⟩, none⟩) (allTable_get rowsAt i)) evidence
    | zero =>
      cases goal
      have same : zeroReading scope = result := Option.some.inj accepted
      exact same ▸ .zero
    | succ body =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨entry, reads, value, isNat, rfl⟩ := accepted
      exact .succ (ih body .synth reads) isNat
    | recursor motive base step input =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨family, formed, first, readsBase, next, readsStep, entry, readsArg, value, isNat, rfl⟩ := accepted
      exact .recursor (ih (scope := scope.term (natural c)) (decls := decls.termExtension (naturalForm c)) motive
        (.russell .formation) formed)
        (ih base (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) readsBase)
        (ih (scope := stepScope scope family.expected.type) (decls := stepDecls decls family.expected.form) step
          (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) readsStep)
        (ih input .synth readsArg) isNat
    | oldFormation written =>
      cases goal
      exact .oldFormation ((LexicalRussell.Direct.infer_iff host scope decls written result).mp accepted)
    | @pi kind _ _ head tail =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨first, headReads, next, tailReads, rfl⟩ := accepted
      exact .pi (ih head (.russell kind) headReads)
        (ih (scope := scope.term (kind.formed first).expected.type)
          (decls := decls.termExtension (kind.formed first).expected.form) tail (.russell kind) tailReads)
    | @sigma kind _ _ head tail =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨first, headReads, next, tailReads, rfl⟩ := accepted
      exact .sigma (ih head (.russell kind) headReads)
        (ih (scope := scope.term (kind.formed first).expected.type)
          (decls := decls.termExtension (kind.formed first).expected.form) tail (.russell kind) tailReads)
    | @pathType kind _ _ family lower upper =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨opened, familyReads, low, lowerReads, high, upperReads, rfl⟩ := accepted
      exact .pathType (ih (scope := scope.dimension) (decls := decls.dimensionExtension) family (.russell kind) familyReads)
        (ih lower (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c false)⟩, none⟩) lowerReads)
        (ih upper (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c true)⟩, none⟩) upperReads)
    | observe term meaning =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨reading, checked, interpretation, offered, rfl⟩ := accepted
      exact .observe (ih term .synth checked) offered
    | quote type =>
      cases goal
      obtain ⟨reading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .quote (ih type (.russell .formation) checked)
    | decode code =>
      cases goal
      obtain ⟨reading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .decode (ih code (.russell .code) checked)
    | glueType guard base part forward label =>
      cases goal
      simp only [runFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
      obtain ⟨formedBase, baseReads, formedPart, partReads, readForward, forwardReads, extension, offered, rfl⟩ := accepted
      exact .glueType (reading := ⟨formedBase, formedPart, readForward, extension⟩)
        (ih base (.russell .formation) baseReads)
        (ih (scope := scope.face (LexicalGlueSource.exterior scope guard).face)
          (decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face)
            part (.russell .formation) partReads)
        (ih (scope := scope.face (LexicalGlueSource.exterior scope guard).face)
          (decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face) forward
            (.check (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior scope guard) formedBase.expected
              formedPart.expected)) forwardReads) offered

private theorem le_sum_of_node {value : Nat} {nodes : List Nat} (found : value ∈ nodes) : value ≤ nodes.sum := by
  induction nodes with
  | nil => cases found
  | cons head tail smaller =>
    rw [List.mem_cons] at found
    rw [List.sum_cons]
    rcases found with rfl | found
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (smaller found) (Nat.le_add_left _ _)

private theorem Source.compose_wall_nodes (family : Source (.russell .formation) n (d + 1)) (cap : Source .synth n d)
    (guards : Fin width → Dimension d) (walls : Fin width → Source .synth n (d + 1)) (i : Fin width) :
    (walls i).nodes < (Source.compose family cap guards walls).nodes := by
  have included : (walls i).nodes ∈ List.ofFn (fun j => (walls j).nodes) := List.mem_ofFn.mpr ⟨i, rfl⟩
  have limit := le_sum_of_node included
  simp only [Source.nodes]
  omega

private theorem Source.system_row_nodes (type : Source (.russell .formation) n d)
    (guards : Fin width → Dimension d) (rows : Fin width → Source .check n d) (i : Fin width) :
    (rows i).nodes < (Source.system type guards rows).nodes := by
  have included : (rows i).nodes ∈ List.ofFn (fun j => (rows j).nodes) := List.mem_ofFn.mpr ⟨i, rfl⟩
  simp only [Source.nodes]
  have maximum := le_sum_of_node included
  omega

private theorem Source.lambda_nodes (body : Source .check (n + 1) d) :
    body.nodes < (Source.lambda body).nodes := Nat.lt_succ_self _

private theorem Source.path_nodes (body : Source .check n (d + 1)) :
    body.nodes < (Source.path body).nodes := Nat.lt_succ_self _

private theorem Source.part_nodes (base part : Source .check n d) :
    part.nodes < (Source.glue base part).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.step_nodes (motive : Source (.russell .formation) (n + 1) d)
    (base : Source .check n d) (step : Source .check (n + 2) d) (input : Source .synth n d) :
    step.nodes < (Source.recursor motive base step input).nodes := by
  simp only [Source.nodes]
  omega


private theorem Source.compose_family_nodes (family : Source (.russell .formation) n (d + 1))
    (cap : Source .synth n d) (guards : Fin width → Dimension d) (walls : Fin width → Source .synth n (d + 1)) :
    family.nodes < (Source.compose family cap guards walls).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.motive_nodes (motive : Source (.russell .formation) (n + 1) d)
    (base : Source .check n d) (step : Source .check (n + 2) d) (input : Source .synth n d) :
    motive.nodes < (Source.recursor motive base step input).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.pi_tail_nodes (head : Source (.russell kind) n d) (tail : Source (.russell kind) (n + 1) d) :
    tail.nodes < (Source.pi head tail).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.sigma_tail_nodes (head : Source (.russell kind) n d) (tail : Source (.russell kind) (n + 1) d) :
    tail.nodes < (Source.sigma head tail).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.pathType_family_nodes (family : Source (.russell kind) n (d + 1)) (lower upper : Source .check n d) :
    family.nodes < (Source.pathType family lower upper).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.glueType_part_nodes (guard : Dimension d)
    (base part : Source (.russell .formation) n d) (forward : Source .check n d) (extension : Nat) :
    part.nodes < (Source.glueType guard base part forward extension).nodes := by
  simp only [Source.nodes]
  omega

private theorem Source.glueType_forward_nodes (guard : Dimension d)
    (base part : Source (.russell .formation) n d) (forward : Source .check n d) (extension : Nat) :
    forward.nodes < (Source.glueType guard base part forward extension).nodes := by
  simp only [Source.nodes]
  omega

theorem completeFuel (host : Host) (recognizer : Recognizer) {fuel : Nat}
    {term : Source mode n scope.dimensionCount} {goal : Goal c mode} {result : Output scope goal}
    (accepted : Derives host recognizer (_decls := decls) term goal result) (enough : term.nodes ≤ fuel) :
    runFuel host recognizer fuel scope decls term goal = some result := by
  induction accepted generalizing fuel <;> cases fuel
  all_goals try solve | simp [Source.nodes] at enough
  case oldSynth.succ accepted fuel => exact (Lexical.synthesize_iff host.lexical _ _ _ _).mpr accepted
  case oldCheck.succ accepted fuel => exact (Lexical.check_iff host.lexical _ _ _ _ _).mpr accepted
  case ascribe.succ formed checked ihForm ihBody fuel =>
    simp only [runFuel,
      ihForm (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihBody (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case ascribeCode.succ formed checked ihForm ihBody fuel =>
    simp only [runFuel,
      ihForm (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihBody (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case convert.succ inferred converted ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, converted]
  case lambda.succ chosen bodyAt ih fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.checkLambdaAt_exact _ _ _ _).mpr
      ⟨_, ih (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.lambda_nodes _) enough)), rfl⟩]
    rfl
  case apply.succ fnAt selected argAt ihFn ihArg fuel =>
    simp only [runFuel, ihFn (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      selected, ihArg (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case pair.succ chosen left right ihLeft ihRight fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.checkPairAt_exact _ _ _ _ _).mpr
      ⟨_, ihLeft (fuel := fuel) (by simp only [Source.nodes] at enough; omega), _,
        ihRight (fuel := fuel) (by simp only [Source.nodes] at enough; omega), rfl⟩]
    rfl
  case first.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case second.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case path.succ chosen bodyAt offered fits ih fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.StandardPathHead.checkOptional_formed_exact _ _ _ _ _).mpr
      ⟨_, _, ih (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.path_nodes _) enough)), offered, fits, rfl⟩]
    rfl
  case pathApply.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case glue.succ chosen baseAt partAt offered fits ihBase ihPart fuel =>
    simp only [runFuel, chosen, Option.bind_some]
    rw [(ExpectedType.GlueHead.checkOptional_formed_exact _ _ _ _ _).mpr
      ⟨_, _, _, ihBase (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
        ihPart (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.part_nodes _ _) enough)), offered, fits, rfl⟩]
    rfl
  case unglue.succ bodyAt selected ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, selected]
  case compose.succ familyAt capAt wallsAt boundary ihFamily ihCap ihWalls fuel =>
    have capRead := ihCap (fuel := fuel) (by simp only [Source.nodes] at enough; omega)
    have wallsRead := allTable_complete _ _ (fun i =>
      ihWalls i (fuel := fuel) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.compose_wall_nodes _ _ _ _ i) enough)))
    simp only [runFuel,
      ihFamily (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.compose_family_nodes _ _ _ _) enough)),
      capRead, wallsRead, Option.bind_eq_bind, Option.bind_some]
    exact (CutBoundary.compose_exact _ _ _ _ _).mpr ⟨boundary, rfl⟩
  case system.succ typeAt rowsAt evidence ihType ihRows fuel =>
    have rowsRead := allTable_complete _ _ (fun i =>
      ihRows i (fuel := fuel) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.system_row_nodes _ _ _ i) enough)))
    simp only [runFuel, ihType (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      rowsRead, Option.bind_eq_bind, Option.bind_some]
    exact (checkSystem_exact _ _ _ _).mpr ⟨evidence, rfl⟩
  case zero.succ => rfl
  case succ.succ bodyAt isNat ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case recursor.succ formed baseAt stepAt argAt isNat ihMotive ihBase ihStep ihArg fuel =>
    have stepBound := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.step_nodes _ _ _ _) enough)
    simp only [runFuel, ihMotive (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.motive_nodes _ _ _ _) enough)), ihBase (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihStep stepBound, ihArg (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

  case oldFormation.succ accepted fuel => exact accepted.accepts
  case pi.succ first next ihFirst ihNext fuel =>
    simp only [runFuel, ihFirst (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihNext (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.pi_tail_nodes _ _) enough)),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case sigma.succ first next ihFirst ihNext fuel =>
    simp only [runFuel, ihFirst (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihNext (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.sigma_tail_nodes _ _) enough)),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case pathType.succ line lowerAt upperAt ihLine ihLower ihUpper fuel =>
    simp only [runFuel, ihLine (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.pathType_family_nodes _ _ _) enough)),
      ihLower (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihUpper (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case observe.succ checked offered ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega), offered,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case quote.succ formed ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega), Option.map_some]
  case decode.succ formed ih fuel =>
    simp only [runFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega), Option.map_some]
  case glueType.succ formedBase formedPart checked offered ihBase ihPart ihForward fuel =>
    simp only [runFuel, ihBase (fuel := fuel) (by simp only [Source.nodes] at enough; omega),
      ihPart (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.glueType_part_nodes _ _ _ _ _) enough)),
      ihForward (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.glueType_forward_nodes _ _ _ _ _) enough)),
      offered, Option.bind_eq_bind, Option.bind_some, Option.map_some]

/-- Soundness and completeness hold for both source modes at the exact
    inferred reading or specified check result. -/
theorem run_iff (host : Host) (recognizer : Recognizer)
    (term : Source mode n scope.dimensionCount) (goal : Goal c mode) (result : Output scope goal) :
    run host recognizer scope decls term goal = some result ↔ Derives host recognizer (_decls := decls) term goal result :=
  ⟨soundFuel host recognizer term.nodes term goal, fun accepted => completeFuel host recognizer accepted (Nat.le_refl _)⟩

/-- Pull the expected formation of a checked term along the actual
    interpreted mixed substitution. Inference retains its own mode. -/
def pullGoal {new : Presheaf.{0}} (change : Map new c) : Goal c mode → Goal new mode
  | .synth => .synth
  | .check expected => .check ⟨⟨_, .pull expected.expected.form change⟩, none⟩
  | .russell kind => .russell kind

/-- Every output of the unified grammar has a literal native pullback,
    including the selected checked formation and the entire Russell code. -/
def pullOutput {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (change : Map new c) :
    (goal : Goal c mode) → Output scope goal → Output target (pullGoal change goal)
  | .synth, output => output.pull target change
  | .check _, output =>
    ⟨output.member.pull change, output.term.pull target change,
      (ParameterDecorated.pull_formation output.term target change).trans
        (congrArg (fun form => Derivation.pull form change) output.formation)⟩
  | .russell kind, output => MixedRussell.pullResult change kind output

/-- Embed unchanged typed cut sources and allow their original mixed
    cuts around all four judgments of the unified raw checker. -/
inductive Written : {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) →
    VariableDeclarations scope → {mode : Judgement} → Goal c mode → Type 1
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {goal : Goal c mode} (term : Source mode n scope.dimensionCount) : Written scope decls goal
  | original {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : CutSource scope decls) : Written scope decls .synth
  | cut (ctx : Lexical.SubstitutionContext) {goal : Goal ctx.old mode}
      (body : Written ctx.source ctx.sourceDecls goal) : Written ctx.target ctx.targetDecls (pullGoal ctx.geometry.map goal)

namespace Written

def read (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Option (Output scope goal)
  | _, _, scope, decls, _, goal, .raw term => run host recognizer scope decls term goal
  | _, _, _, _, _, _, .original term => CutSource.eliminate host term
  | _, _, _, _, _, _, @Written.cut _ ctx goal body =>
    (read host recognizer body).map (pullOutput ctx.target ctx.geometry.map goal)
termination_by structural _ _ _ _ _ _ term => term

inductive Checks (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      {mode : Judgement} → {goal : Goal c mode} → Written scope _decls goal → Output scope goal → Prop
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {goal : Goal c mode} {term : Source mode n scope.dimensionCount} {result : Output scope goal}
      (accepted : Derives host recognizer (_decls := decls) term goal result) :
      Checks host recognizer (.raw term : Written scope decls goal) result
  | original {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : CutSource scope decls} {reading : SurfaceReading scope}
      (accepted : CutSource.Derives host term reading) : Checks host recognizer (.original term) reading
  | cut {ctx : Lexical.SubstitutionContext} {goal : Goal ctx.old mode}
      {body : Written ctx.source ctx.sourceDecls goal} {entry : Output ctx.source goal}
      (accepted : Checks host recognizer body entry) :
      Checks host recognizer (.cut ctx body) (pullOutput ctx.target ctx.geometry.map goal entry)

theorem sound (host : Host) (recognizer : Recognizer) {goal : Goal c mode} (written : Written scope decls goal)
    {entry : Output scope goal} :
    read host recognizer written = some entry → Checks host recognizer written entry := by
  induction written with
  | raw term => exact fun seen => .raw ((run_iff host recognizer term _ _).mp seen)
  | original term => exact fun seen => .original ((CutSource.eliminate_iff host term _).mp seen)
  | cut ctx body ih =>
    intro selected
    obtain ⟨old, reads, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact .cut (ih reads)

theorem complete (host : Host) (recognizer : Recognizer) {goal : Goal c mode}
    {written : Written scope decls goal} {entry : Output scope goal}
    (accepted : Checks host recognizer written entry) : read host recognizer written = some entry := by
  induction accepted with
  | raw accepted => exact (run_iff host recognizer _ _ _).mpr accepted
  | original accepted => exact accepted.accepts
  | @cut mode ctx goal body entry accepted ih =>
    exact congrArg (Option.map (pullOutput ctx.target ctx.geometry.map goal)) ih

theorem read_iff (host : Host) (recognizer : Recognizer) {goal : Goal c mode}
    (written : Written scope decls goal) (entry : Output scope goal) :
    read host recognizer written = some entry ↔ Checks host recognizer written entry :=
  ⟨sound host recognizer written, complete host recognizer⟩

theorem cut_reads (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {goal : Goal ctx.old mode} {body : Written ctx.source ctx.sourceDecls goal}
    {entry : Output ctx.source goal} (accepted : Checks host recognizer body entry) :
    read host recognizer (.cut ctx body) = some (pullOutput ctx.target ctx.geometry.map goal entry) :=
  complete host recognizer (.cut accepted)

theorem cut_synthesis (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls .synth} {entry : SurfaceReading ctx.source}
    (accepted : Checks host recognizer body entry) :
    (read host recognizer (.cut ctx body)).map SurfaceReading.inferredMember =
      some ((NativeCutProof.ofReading entry).underSubstitution ctx.target ctx.geometry.code).inferredMember :=
  (congrArg (Option.map SurfaceReading.inferredMember) (cut_reads host recognizer ctx accepted)).trans
    (congrArg some (WrittenNat.Written.native_cut_reads ctx entry))

theorem cut_code (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls (.russell .code)} {entry : Reading ctx.old}
    (accepted : Checks host recognizer body entry) :
    (read host recognizer (.cut ctx body)).map Reading.code = some (ctx.geometry.map.thenMap entry.code) :=
  congrArg (Option.map Reading.code) (cut_reads host recognizer ctx accepted)

theorem cut_formation (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls (.russell .formation)} {entry : TypeReading ctx.old}
    (accepted : Checks host recognizer body entry) :
    (read host recognizer (.cut ctx body)).map Lexical.TypeReading.expected =
      some ⟨_, .pull entry.expected.form ctx.geometry.map⟩ :=
  congrArg (Option.map Lexical.TypeReading.expected) (cut_reads host recognizer ctx accepted)

end Written


end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified
