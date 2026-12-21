import CubicalNativeCheckedFormedSystemBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedFormedSystems

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open UniverseComposition (CodeTerm Codes)

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n}
  {decls : VariableDeclarations scope} {host : Host}

theorem reading_canonical {guards : Fin width → WrittenFace scope} (system : System host scope decls guards) :
    canonicalReading (reading system).expected.type = reading system :=
  congrArg (fun value => decoded (Reading.fromCode value)) (Russell.classify_decodeFibrant _)

section Mask

open CheckedTermSystems (coverTest masked scopedGuards covered_of_test)

variable {mask : Dimension scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
  {declared : VariableDeclarations (masked scope mask)}

/-- The existing finite syntactic cover check also admits an ambient
formed system over an original written partial mask. -/
def fromMasked (checked : coverTest scope mask guards = true)
    (branches : ∀ i, Formation host
      (.face (masked scope mask) (CheckedTermSystems.face (scopedGuards scope mask guards) i))
      (declared.faceExtension _))
    (equations : ∀ i j, Conversion host
      (leftCut (scopedGuards scope mask guards) (i := i) (j := j) (branches i))
      (rightCut (scopedGuards scope mask guards) (i := i) (j := j) (branches j))) :
    System host (masked scope mask) declared (scopedGuards scope mask guards) :=
  ⟨branches, covered_of_test scope mask guards checked, equations⟩

end Mask

/-- A native code judgement retains a written recursive code check
or all original checked clauses of a small Russell system. -/
inductive CodeInput (host : Host) (scope : Telescope c n) where
  | written (program : CodeTerm scope) (value : Map c Codes)
      (checked : UniverseComposition.Elaborates host.lexical.conversions program value) :
      CodeInput host scope
  | system {width : Nat} {guards : Fin width → WrittenFace scope} :
      UniverseComposition.CheckedRussellSystems.System host.lexical.conversions scope guards →
        CodeInput host scope

def CodeInput.emit : CodeInput host scope → CodeTerm scope
  | .written program _ _ => program
  | .system checked => UniverseComposition.CheckedRussellSystems.emit checked

def CodeInput.value : CodeInput host scope → Map c Codes
  | .written _ value _ => value
  | .system checked => UniverseComposition.CheckedRussellSystems.assemble checked

theorem CodeInput.checks (input : CodeInput host scope) :
    UniverseComposition.Elaborates host.lexical.conversions input.emit input.value := by
  cases input with
  | written _ _ checked => exact checked
  | system checked => exact UniverseComposition.CheckedRussellSystems.emit_checks checked

theorem CodeInput.recheck (input : CodeInput host scope) :
    input.emit.infer host.lexical.conversions = some input.value :=
  (CodeTerm.infer_iff _ _ _).mpr input.checks

/-- A checked formed type retains an existing formation derivation,
an independently checked finite type system, or type-use of an
original checked code. -/
inductive TypeInput (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope) where
  | formed : Formation host scope decls → TypeInput host scope decls
  | system {width : Nat} {guards : Fin width → WrittenFace scope} :
      System host scope decls guards → TypeInput host scope decls
  | code : CodeInput host scope → TypeInput host scope decls

def TypeInput.lower : TypeInput host scope decls → Lexical.TypeReading c
  | .formed checked => checked.reading
  | .system checked => reading checked
  | .code checked => decoded (Reading.fromCode checked.value)

theorem TypeInput.lower_lexical {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c}
    (checked : Forms host scope decls written read) :
    (TypeInput.formed (Formation.fromWritten checked)).lower = read :=
  rfl

/-- The two independent term rules use the same actual lowered
formation as their common expected type. -/
inductive TermInput (input : TypeInput host scope decls) where
  | written (program : CutSource scope decls) (value : SurfaceAt scope input.lower.expected.form)
      (checked : Derives host program (.ofDecorated value.term)) : TermInput input
  | system {width : Nat} {guards : Fin width → WrittenFace scope} :
      CheckedTermSystems.System host scope decls input.lower.expected.form guards → TermInput input

def TermInput.lower {input : TypeInput host scope decls} :
    TermInput input → SurfaceAt scope input.lower.expected.form
  | .written _ value _ => value
  | .system checked =>
    ⟨CheckedTermSystems.assemble checked, (CheckedTermSystems.proof checked).quoteDecorated, by
      rw [NativeJudgement.quoteDecorated_read]
      rfl⟩

/-- One checked source entry represents formation or a term at its
checked formation, with both literal and system presentations. -/
inductive Judgement (host : Host) (scope : Telescope c n) (decls : VariableDeclarations scope)
  | formation : TypeInput host scope decls → Judgement host scope decls
  | term (type : TypeInput host scope decls) : TermInput type → Judgement host scope decls
  | code : CodeInput host scope → Judgement host scope decls

def Judgement.Result : Judgement host scope decls → Type 1
  | .formation _ => Lexical.TypeReading c
  | .term type _ => SurfaceAt scope type.lower.expected.form
  | .code input => {value : Map c Codes // UniverseComposition.Elaborates host.lexical.conversions input.emit value}

def Judgement.lower (input : Judgement host scope decls) : input.Result :=
  match input with
  | .formation type => type.lower
  | .term _ value => value.lower
  | .code input => ⟨input.value, input.checks⟩

theorem Judgement.term_reads {type : TypeInput host scope decls} (value : TermInput type) :
    ((Judgement.term type value).lower.term.read).formation = type.lower.expected.form :=
  value.lower.formation

theorem Judgement.code_reads (input : CodeInput host scope) :
    input.emit.infer host.lexical.conversions = some ((Judgement.code (decls := decls) input).lower.val) :=
  input.recheck

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CheckedFormedSystems
