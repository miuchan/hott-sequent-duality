import CubicalUnitalWrittenObservation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open DependentPaths (computedEndpoints formPath)
open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- Compile the checked sequent, presenting each premise in the requested
formation before the next rule uses it. -/
def eliminateWith (host : Host)
    (present : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}, SurfaceReading s → SurfaceReading s)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    (written : CutSource scope decls) : Option (SurfaceReading scope) :=
  ((match written with
  | .ascribe type term => checkAscription host decls type term
  | .ascribeCode code term => checkDecoded host scope decls code term
  | .ascribeBuilt type term => do
    let formed ← infer host scope decls type
    let child ← eliminateWith host present term
    let checked ← child.coerce host.lexical.conversions formed.expected.form
    return .ofDecorated checked.term
  | .ascribeBuiltCode code term => do
    let formed ← infer host scope decls code
    let child ← eliminateWith host present term
    let checked ← child.coerce host.lexical.conversions formed.formed.expected.form
    return .ofDecorated (formed.atDecodedFormation checked).term
  | .name label => host.lexical.termName scope label
  | .variable index => some (decls.readVariable index)
  | .cut ctx term =>
    (eliminateWith host present term).map (fun reading => reading.pull ctx.target ctx.geometry.map)
  | .lambda head body =>
    (eliminateWith host present body).map (fun reading => .ofDecorated (.lambda head reading.term))
  | .apply fn arg => do
    let function ← eliminateWith host present fn
    let argument ← eliminateWith host present arg
    function.apply host.lexical.conversions argument
  | .pair head tail lhs rhs => do
    let first ← eliminateWith host present lhs
    let left ← first.coerce host.lexical.conversions head
    let next ← eliminateWith host present rhs
    let right ← next.coerce host.lexical.conversions (.pull tail left.member.member)
    return .ofDecorated (.pair tail left.term right.term)
  | .first term => (eliminateWith host present term).bind SurfaceReading.first
  | .second term => (eliminateWith host present term).bind SurfaceReading.second
  | .pathAbstract body =>
    (eliminateWith host present body).map (fun reading => .ofDecorated (.pathAbstract reading.term))
  | .pathAt family lower upper body => do
    let formed ← infer host scope.dimension decls.dimensionExtension family
    let low ← eliminateWith host present lower
    let high ← eliminateWith host present upper
    let line ← eliminateWith host present body
    CutBoundary.path host.lexical formed.expected.form low high line
  | .pathApply term position =>
    (eliminateWith host present term).bind (fun reading => reading.pathApplyScoped position)
  | .glue formed base part => do
    let whole ← eliminateWith host present base
    let localPart ← eliminateWith host present part
    CutBoundary.glue host.lexical formed whole localPart
  | .unglue term => (eliminateWith host present term).bind SurfaceReading.unglue
  | .compose family cap guards walls => do
    let ambient ← infer host scope.dimension decls.dimensionExtension family
    let lower ← eliminateWith host present cap
    let sides ← allTable (fun i => eliminateWith host present (walls i))
    CutBoundary.compose host.lexical ambient lower ⟨_, guards, sides⟩) : Option (SurfaceReading scope)).map present

private def decodeRead {context : Presheaf.{0}} (reading : Reading context)
    (value : Section reading.formed.expected.type) : InferredMember context :=
  ⟨_, cast (congrArg Section reading.decodes.symm) value, reading.asType.form⟩

private theorem decoded_read_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (reading : Reading context) (body : SurfaceAt scope reading.formed.expected.form) :
    (reading.atDecodedFormation body).term.inferredMember = decodeRead reading body.member := by
  change InferredMember.mk _ (reading.atDecodedFormation body).member
    (reading.atDecodedFormation body).term.read.formation = _
  rw [(reading.atDecodedFormation body).formation, reading.atDecodedFormation_member body]
  rfl

private theorem observe_bind {A : Type u} {B : Type v} {P : Type w} {Q : Type x}
    (source : Option A) (run : A → Option B) (observeA : A → P) (observeB : B → Q)
    (runObserved : P → Option Q)
    (factor : ∀ value, (run value).map observeB = runObserved (observeA value)) :
    (source.bind run).map observeB = (source.map observeA).bind runObserved := by
  cases source with
  | none => rfl
  | some value => exact factor value

theorem observeWith_exact (host : Host) (present : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}, SurfaceReading s → SurfaceReading s)
    (normalized : ∀ {c : Presheaf.{0}}, InferredMember c → InferredMember c)
    (agree : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} (reading : SurfaceReading s),
      (present reading).inferredMember = normalized reading.inferredMember) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) :
    (eliminateWith host present written).map SurfaceReading.inferredMember = observeWith host normalized written := by
  have mapPresent {localContext : Presheaf.{0}} {k : Nat} {here : Telescope localContext k}
      (readings : Option (SurfaceReading here)) :
      (readings.map present).map SurfaceReading.inferredMember =
        (readings.map SurfaceReading.inferredMember).map normalized := by
    cases readings with
    | none => rfl
    | some reading => exact congrArg some (agree reading)
  induction written with
  | ascribe type term => exact mapPresent _
  | ascribeCode code term => exact mapPresent _
  | name label => exact mapPresent _
  | «variable» index => exact mapPresent _
  | ascribeBuilt type term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    cases infer host _ _ type with
    | none => rfl
    | some formed =>
      cases eliminateWith host present term with
      | none => rfl
      | some reading =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.coerce_observation host.lexical.conversions formed.expected.form reading]
        cases reading.coerce host.lexical.conversions formed.expected.form <;> rfl
  | ascribeBuiltCode code term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    cases infer host _ _ code with
    | none => rfl
    | some formed =>
      cases eliminateWith host present term with
      | none => rfl
      | some reading =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.coerce_section_observation host.lexical.conversions formed.formed.expected.form reading]
        cases reading.coerce host.lexical.conversions formed.formed.expected.form with
        | none => rfl
        | some operand => exact congrArg some (decoded_read_exact formed operand)
  | cut ctx term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present term with
    | none => rfl
    | some reading => exact congrArg some (reading.pull_reading ctx.target ctx.geometry.map)
  | lambda head term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present term <;> rfl
  | apply fn arg fnIH argIH =>
    rw [eliminateWith, observeWith, ← fnIH, ← argIH, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present fn with
    | none => rfl
    | some first =>
      cases eliminateWith host present arg with
      | none => rfl
      | some second => exact Observation.apply_exact host.lexical.conversions first second
  | pair head tail lhs rhs firstIH nextIH =>
    rw [eliminateWith, observeWith, ← firstIH, ← nextIH, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present lhs with
    | none => rfl
    | some first =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rw [← CutBoundary.coerce_section_observation host.lexical.conversions head first]
      cases first.coerce host.lexical.conversions head with
      | none => rfl
      | some left =>
        cases eliminateWith host present rhs with
        | none => rfl
        | some next =>
          simp only [Option.bind_some, Option.map_some]
          rw [← CutBoundary.coerce_section_observation host.lexical.conversions (.pull tail left.member.member) next]
          cases next.coerce host.lexical.conversions (.pull tail left.member.member) with
          | none => rfl
          | some right =>
            change some (InferredMember.mk _ (pairTerm left.member right.member)
              (.sigma left.term.read.formation tail)) = _
            rw [left.formation]
            rfl
  | first term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    exact observe_bind (eliminateWith host present term) _ _ _ _ Observation.first_exact
  | second term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    exact observe_bind (eliminateWith host present term) _ _ _ _ Observation.second_exact
  | pathAbstract term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present term <;> rfl
  | pathAt family lower upper body lowIH highIH bodyIH =>
    rename_i localContext localCount localScope localDecls
    rw [eliminateWith, observeWith, ← lowIH, ← highIH, ← bodyIH, mapPresent]
    apply congrArg (Option.map normalized)
    cases infer host localScope.dimension localDecls.dimensionExtension family with
    | none => rfl
    | some formed =>
      cases eliminateWith host present lower with
      | none => rfl
      | some low =>
        cases eliminateWith host present upper with
        | none => rfl
        | some high =>
          cases eliminateWith host present body with
          | none => rfl
          | some line => exact CutBoundary.path_observation _ _ low high line
  | pathApply term position ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    exact observe_bind (eliminateWith host present term) _ _ _ _
      (fun reading => Observation.pathApply_exact reading position)
  | glue formed base part baseIH partIH =>
    rw [eliminateWith, observeWith, ← baseIH, ← partIH, mapPresent]
    apply congrArg (Option.map normalized)
    cases eliminateWith host present base with
    | none => rfl
    | some whole =>
      cases eliminateWith host present part with
      | none => rfl
      | some localPart => exact CutBoundary.glue_observation _ _ whole localPart
  | unglue term ih =>
    rw [eliminateWith, observeWith, ← ih, mapPresent]
    apply congrArg (Option.map normalized)
    exact observe_bind (eliminateWith host present term) _ _ _ _ Observation.unglue_exact
  | compose family cap guards walls capIH wallsIH =>
    rename_i localContext localCount arity localScope localDecls
    rw [eliminateWith, observeWith, ← capIH, ← funext wallsIH, mapPresent]
    apply congrArg (Option.map normalized)
    cases infer host localScope.dimension localDecls.dimensionExtension family with
    | none => rfl
    | some ambient =>
      cases eliminateWith host present cap with
      | none => rfl
      | some lower =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.allTable_observation (fun i => eliminateWith host present (walls i))
          (fun _ reading => reading.inferredMember)]
        cases allTable (fun i => eliminateWith host present (walls i)) with
        | none => rfl
        | some selected => exact CutBoundary.compose_observation _ _ lower ⟨_, guards, selected⟩


/-- Present the normalized formation through the typed identity
conversion, retaining the proof and its kernel section. -/
noncomputable def unitalReading (reading : SurfaceReading s) : SurfaceReading s :=
  .ofDecorated (.convert reading.formation.unital (FibrantIso.identity reading.type) reading.term)

theorem unitalReading_inferred (reading : SurfaceReading s) :
    (unitalReading reading).inferredMember = reading.inferredMember.unital := by
  have sameMember : convert (FibrantIso.identity reading.type) reading.member = reading.member :=
    section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
  exact congrArg (fun member => InferredMember.mk reading.type member reading.formation.unital) sameMember

/-- Check written terms against their unital premise formations and
return a typed proof with no explicit cuts. -/
noncomputable def eliminateUnital (host : Host) (written : CutSource s decls) : Option (SurfaceReading s) :=
  eliminateWith host unitalReading written

theorem eliminateUnital_exact (host : Host) (written : CutSource s decls) :
    (eliminateUnital host written).map SurfaceReading.inferredMember = observeUnital host written :=
  observeWith_exact host unitalReading InferredMember.unital unitalReading_inferred written

noncomputable def compileUnitalWritten (host : Host) (written : CutSource s decls) : Option (ParameterSurface s) :=
  (eliminateUnital host written).map fun reading => .decorated reading.term

/-- All receiving registries read the same literal normalized type,
section, and formation, including failure. -/
theorem compileUnitalWritten_exact (host : Host) (written : CutSource s decls) (receiver : Conversions) :
    (compileUnitalWritten host written).bind (ParameterSurface.infer receiver) = observeUnital host written := by
  rw [← eliminateUnital_exact]
  unfold compileUnitalWritten
  cases eliminateUnital host written <;> rfl

theorem compileUnitalWritten_emits_cutFree {host : Host} {written : CutSource s decls} {output : ParameterSurface s}
    (accepted : compileUnitalWritten host written = some output) : output.CutFreeSyntax := by
  obtain ⟨reading,_,rfl⟩ := Option.map_eq_some_iff.mp accepted
  trivial

theorem compileUnitalWritten_rejects_iff (host : Host) (written : CutSource s decls) :
    compileUnitalWritten host written = none ↔ observeUnital host written = none := by
  rw [← eliminateUnital_exact]
  unfold compileUnitalWritten
  cases eliminateUnital host written <;> simp

/-- Compiling representatives of the same unital class gives the
same checked observation in every receiving registry. -/
theorem compileUnitalWritten_class_eq (host : Host) {first next : CutSource s decls}
    (same : unitalScriptClass first = unitalScriptClass next) (receiver : Conversions) :
    (compileUnitalWritten host first).bind (ParameterSurface.infer receiver) =
      (compileUnitalWritten host next).bind (ParameterSurface.infer receiver) := by
  rw [compileUnitalWritten_exact, compileUnitalWritten_exact]
  exact congrArg (UnitalScriptClass.observation host) same

theorem compileUnitalWritten_normal {host : Host} {written : CutSource s decls} {output : ParameterSurface s}
    {receiver : Conversions} {result : InferredMember c} (accepted : compileUnitalWritten host written = some output)
    (found : output.infer receiver = some result) : ∀ next, ¬ UnitalPullStep result.formation next := by
  have observed : observeUnital host written = some result := by
    rw [← compileUnitalWritten_exact host written receiver, accepted]
    exact found
  have normalized := observeUnital_fixed host written
  rw [observed] at normalized
  have fixed : result.unital = result := Option.some.inj normalized
  have sameForm : result.formation.unital = result.formation := by
    cases result with
    | mk type member formation =>
      exact eq_of_heq (InferredMember.mk.inj fixed).2.2
  rw [← sameForm]
  exact UnitalPullStep.unital_terminal result.formation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
