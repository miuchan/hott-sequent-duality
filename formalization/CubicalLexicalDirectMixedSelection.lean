import CubicalLexicalDirectMixedConversion
import CubicalLexicalDirectDerivedParameters

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.UniverseReduction

private theorem orElse_none {A : Type u} (first : Option A) (next : Unit → Option A) :
    first.orElse next = none ↔ first = none ∧ next () = none := by
  cases first <;> simp [Option.orElse]

private def contractRoot :
    {kind : Kind} → {n d : Nat} → (term : Expr kind n d) → Option {next : Expr kind n d // Step term next}
  | _, _, _, .decode (.quote body) => some ⟨body, .decodeQuote body⟩
  | _, _, _, .quote (.decode code) => some ⟨code, .quoteDecode code⟩
  | _, _, _, _ => none

/-- Select an actual annotation contraction. The recursive search
checks the constructor before its immediate children. -/
def selectStep :
    {kind : Kind} → {n d : Nat} → (term : Expr kind n d) → Option {next : Expr kind n d // Step term next}
  | _, _, _, term => (contractRoot term).orElse fun _ =>
    match term with
    | .name _ | .observe _ _ => none
    | .pi first next =>
      ((selectStep first).map fun found => ⟨.pi found.val next, .piDomain next found.property⟩).orElse fun _ =>
        (selectStep next).map fun found => ⟨.pi first found.val, .piCodomain first found.property⟩
    | .sigma first next =>
      ((selectStep first).map fun found => ⟨.sigma found.val next, .sigmaDomain next found.property⟩).orElse fun _ =>
        (selectStep next).map fun found => ⟨.sigma first found.val, .sigmaCodomain first found.property⟩
    | .path family lower upper =>
      (selectStep family).map fun found => ⟨.path found.val lower upper, .pathFamily lower upper found.property⟩
    | .quote type =>
      (selectStep type).map fun found => ⟨.quote found.val, .underQuote found.property⟩
    | .decode code =>
      (selectStep code).map fun found => ⟨.decode found.val, .underDecode found.property⟩
    | .glue guard base part forward extension =>
      ((selectStep base).map fun found => ⟨.glue guard found.val part forward extension,
        .glueBase guard part forward extension found.property⟩).orElse fun _ =>
          (selectStep part).map fun found => ⟨.glue guard base found.val forward extension,
            .gluePart guard base forward extension found.property⟩

private theorem selectStep_detects {first next : Expr kind n d} (edge : Step first next) :
    selectStep first = none → False := by
  induction edge
  all_goals intro failure
  all_goals rw [selectStep.eq_def] at failure
  all_goals simp only [orElse_none, Option.map_eq_none_iff] at failure
  case decodeQuote type => exact Option.some_ne_none _ failure.1
  case quoteDecode code => exact Option.some_ne_none _ failure.1
  case piDomain next _ ih => exact ih failure.2.1
  case piCodomain first _ ih => exact ih failure.2.2
  case sigmaDomain next _ ih => exact ih failure.2.1
  case sigmaCodomain first _ ih => exact ih failure.2.2
  case pathFamily lower upper _ ih => exact ih failure.2
  case underQuote _ ih => exact ih failure.2
  case underDecode _ ih => exact ih failure.2
  case glueBase guard part forward extension _ ih => exact ih failure.2.1
  case gluePart guard base forward extension _ ih => exact ih failure.2.2

theorem selectStep_none_iff (term : Expr kind n d) : selectStep term = none ↔ Normal term := by
  constructor
  · intro stopped output move
    exact selectStep_detects move stopped
  · intro terminal
    cases result : selectStep term with
    | none => rfl
    | some found => exact (terminal found.val found.property).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.UniverseReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open UniverseReduction (selectStep selectStep_none_iff)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

def selectAnnotationRoot (term : CutSource scope decls) :
    Option {next : CutSource scope decls // AnnotationRoot term next} :=
  match term with
  | .ascribe type body => (selectStep type).map fun found => ⟨.ascribe found.val body, .ascribe body found.property⟩
  | .ascribeCode code body => (selectStep code).map fun found => ⟨.ascribeCode found.val body, .ascribeCode body found.property⟩
  | .ascribeBuilt type body =>
    (selectStep type).map fun found => ⟨.ascribeBuilt found.val body, .ascribeBuilt body found.property⟩
  | .ascribeBuiltCode code body =>
    (selectStep code).map fun found => ⟨.ascribeBuiltCode found.val body, .ascribeBuiltCode body found.property⟩
  | .pathAt family lower upper body =>
    (selectStep family).map fun found => ⟨.pathAt found.val lower upper body, .pathAt lower upper body found.property⟩
  | .compose family cap guards walls =>
    (selectStep family).map fun found => ⟨.compose found.val cap guards walls, .compose cap guards walls found.property⟩
  | _ => none

private theorem selectAnnotationRoot_complete {first next : CutSource scope decls}
    (move : AnnotationRoot first next) : selectAnnotationRoot first = none → False := by
  cases move
  all_goals intro failed
  all_goals simp only [selectAnnotationRoot, Option.map_eq_none_iff, selectStep_none_iff] at failed
  all_goals apply failed _ <;> assumption

def annotationSelector : RootSelector annotationRules where
  next := selectAnnotationRoot
  exhausted := fun _ stopped _ move => selectAnnotationRoot_complete move stopped

/-- Give annotations priority, using the independently supplied
principal selector if no annotation step is enabled at the root. -/
def RootSelector.withAnnotations {core : RootRelation} (principal : RootSelector core) :
    RootSelector (mixedSourceRules core) where
  next term := match selectAnnotationRoot term with
    | some found => some ⟨found.val, .inr found.property⟩
    | none => (principal.next term).map fun found => ⟨found.val, .inl found.property⟩
  exhausted := by
    intro _ _ _ _ term failed target move
    cases selected : selectAnnotationRoot term with
    | some found => simp [selected] at failed
    | none =>
      simp only [selected, Option.map_eq_none_iff] at failed
      exact move.elim (principal.exhausted term failed target) (fun raw => selectAnnotationRoot_complete raw selected)

/-- The executable selector visits actual dependent operands. Each
successful iteration strictly reduces the combined three-part rank. -/
def normalizeMixed {core : RootRelation} (principal : RootSelector core) (decreases : RootLexDecreasing core)
    (term : CutSource scope decls) : FinishedReduction (mixedSourceRules core) term :=
  let both := principal.withAnnotations
  match selected : both.locate term with
  | none => ⟨term, .refl _, (both.locate_none_iff term).mp selected⟩
  | some found =>
    let rest := normalizeMixed principal decreases found.val
    ⟨rest.normal, .more found.property rest.path, rest.terminal⟩
termination_by term.mixedSourceRank
decreasing_by exact found.property.mixedSource_decreases decreases

/-- In a host validating both families, the exact executable schedule
preserves the original compiler's successes, failures and full readback. -/
theorem normalizeMixed_compiler {core : RootRelation} {host : Host} (principal : RootSelector core)
    (decreases : RootLexDecreasing core) (principalSound : RootSound core host) (annotationSound : RootSound annotationRules host)
    (term : CutSource scope decls) (receiver : Conversions) :
    (compile host term).bind (ParameterSurface.infer receiver) =
      (compile host (normalizeMixed principal decreases term).normal).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact ((normalizeMixed principal decreases term).path.toEquality (mixedSource_sound principalSound annotationSound)).observe_eq

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
