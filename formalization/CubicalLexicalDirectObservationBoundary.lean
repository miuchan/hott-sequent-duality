import CubicalLexicalDirectCutBoundary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Russell.UATransport (intervalProduct)
open DependentPaths (Ambient Endpoints abstractAt endpointSite formPath)
open Lexical (TypeReading checkedEndpoints checkKanBoundary)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

/-- Read the actual converted section at an exact formation using only
its complete input observation and the selected registry answer. -/
def observeSection {type : Small context} (registry : Conversions) (goal : Derivation context type)
    (source : InferredMember context) : Option (Section type) :=
  (registry.query source.formation goal).map (fun iso => convert iso source.member)

def observeCoercion {type : Small context} (registry : Conversions) (goal : Derivation context type)
    (source : InferredMember context) : Option (InferredMember context) :=
  (observeSection registry goal source).map (fun member => ⟨type, member, goal⟩)

theorem coerce_section_observation {type : Small context} (registry : Conversions) (goal : Derivation context type)
    (term : SurfaceReading scope) :
    (term.coerce registry goal).map (fun result => result.member) = observeSection registry goal term.inferredMember := by
  unfold SurfaceReading.coerce observeSection
  dsimp only [SurfaceReading.inferredMember]
  cases registry.query term.formation goal <;> rfl

theorem coerce_observation {type : Small context} (registry : Conversions) (goal : Derivation context type)
    (term : SurfaceReading scope) :
    (term.coerce registry goal).map (fun result => result.term.inferredMember) = observeCoercion registry goal term.inferredMember := by
  unfold SurfaceReading.coerce observeCoercion observeSection
  dsimp only [SurfaceReading.inferredMember]
  cases registry.query term.formation goal <;> rfl

/-- A receiving registry reads the certificate's actual observation,
including the presence or absence of a compiled result. -/
theorem receiver_observation (terms : Option (SurfaceReading scope)) (receiver : Conversions) :
    (terms.map (fun result => ParameterSurface.decorated result.term)).bind (ParameterSurface.infer receiver) =
      terms.map SurfaceReading.inferredMember := by
  cases terms <;> rfl

private def observedEndpoints {ambient : Ambient context}
    (low : Section (ambient.reindex (endpointSite context false)))
    (high : Section (ambient.reindex (endpointSite context true))) : Endpoints ambient
  | false => low
  | true => high

/-- The observable Path rule uses the selected endpoint conversions,
the actual body conversion, and the same offered boundary test. -/
def observePath (host : LexicalHost) {ambient : Ambient context} (form : Derivation _ ambient)
    (lower upper : InferredMember context) (body : InferredMember (intervalProduct context)) : Option (InferredMember context) :=
  (observeSection host.conversions (.pull form (endpointSite context false)) lower).bind fun low =>
  (observeSection host.conversions (.pull form (endpointSite context true)) upper).bind fun high =>
  (observeSection host.conversions form body).bind fun line =>
    let ends := observedEndpoints low high
    match host.pathBoundary ambient with
    | none => none
    | some boundary =>
      if fits : boundary.test line ends = true then
        some ⟨_, abstractAt line ends ((boundary.exact _ _).mp fits), formPath form ends⟩
      else none

/-- The exact Path compiler factors through its three full observations,
including failure at any conversion or boundary check. -/
theorem path_observation (host : LexicalHost) {ambient : Ambient context} (form : Derivation _ ambient)
    (lower upper : SurfaceReading scope) (body : SurfaceReading (.dimension scope)) :
    (path host form lower upper body).map SurfaceReading.inferredMember =
      observePath host form lower.inferredMember upper.inferredMember body.inferredMember := by
  simp only [path, observePath, Option.bind_eq_bind, Option.map_bind,
    ← coerce_section_observation host.conversions (.pull form (endpointSite context false)) lower,
    ← coerce_section_observation host.conversions (.pull form (endpointSite context true)) upper,
    ← coerce_section_observation host.conversions form body, Option.bind_map, Function.comp_def]
  apply Option.bind_congr
  intro low _
  apply Option.bind_congr
  intro high _
  apply Option.bind_congr
  intro line _
  cases host.pathBoundary ambient with
  | none => rfl
  | some boundary =>
    change (if accepted : boundary.test line.member (checkedEndpoints form low high) = true then
      some (pathResult form low high line ((boundary.exact _ _).mp accepted)) else none).map SurfaceReading.inferredMember =
      (if accepted : boundary.test line.member (checkedEndpoints form low high) = true then
        some ⟨_, abstractAt line.member (checkedEndpoints form low high) ((boundary.exact _ _).mp accepted),
          formPath form (checkedEndpoints form low high)⟩ else none)
    by_cases fits : boundary.test line.member (checkedEndpoints form low high) = true
    · simp only [dite_eq_left fits, Option.map_some, pathResult_reading]
    · simp only [dite_eq_right fits, Option.map_none]

/-- The observable Glue rule converts the whole term and the actual
face-local term before running the offered compatibility test. -/
def observeGlue (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : InferredMember context) (part : InferredMember formed.input.face.context) : Option (InferredMember context) :=
  (observeSection host.conversions formed.base base).bind fun whole =>
  (observeSection host.conversions formed.part part).bind fun localPart =>
    match host.glueBoundary formed.input with
    | none => none
    | some boundary =>
      if fits : boundary.test whole localPart = true then
        some ⟨_, DependentGlue.introduce formed.input formed.extension whole localPart ((boundary.exact _ _).mp fits), formed.tree⟩
      else none

theorem glue_observation (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : SurfaceReading scope) (part : SurfaceReading (.face scope formed.input.face)) :
    (glue host formed base part).map SurfaceReading.inferredMember =
      observeGlue host formed base.inferredMember part.inferredMember := by
  simp only [glue, observeGlue, Option.bind_eq_bind, Option.map_bind,
    ← coerce_section_observation host.conversions formed.base base,
    ← coerce_section_observation host.conversions formed.part part, Option.bind_map, Function.comp_def]
  apply Option.bind_congr
  intro whole _
  apply Option.bind_congr
  intro localPart _
  cases host.glueBoundary formed.input with
  | none => rfl
  | some boundary =>
    by_cases fits : boundary.test whole.member localPart.member = true
    · simp only [ExpectedType.checkGlueBoundary, dite_eq_left fits, Option.map_some]
      rfl
    · simp only [ExpectedType.checkGlueBoundary, dite_eq_right fits, Option.map_none]

/-- Forget information row by row after converting the whole dependent
finite table. A failed row remains a failed table, and every index
keeps its own row type throughout. -/
theorem allTable_observation {arity : Nat} {Source : Fin arity → Type u} {Result : Fin arity → Type v}
    (check : ∀ i, Option (Source i)) (read : ∀ i, Source i → Result i) :
    (allTable check).map (fun table i => read i (table i)) = allTable (fun i => (check i).map (read i)) := by
  induction arity with
  | zero =>
    apply congrArg some
    funext i
    exact i.elim0
  | succ arity ih =>
    simp only [allTable, Option.bind_eq_bind, Option.map_bind, Option.bind_map, Function.comp_def]
    apply Option.bind_congr
    intro first _
    rw [← ih (fun i => check i.succ) (fun i => read i.succ)]
    simp only [Option.bind_map, Function.comp_def]
    apply Option.bind_congr
    intro tail _
    apply congrArg some
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The observed wall table keeps the written guard at every index and
reads its whole line in that guard's actual restricted interval. -/
structure ObservedWalls (scope : Telescope context count) where
  arity : Nat
  guards : Fin arity → WrittenFace scope
  reads : (i : Fin arity) → InferredMember (intervalProduct (guards i).interpret.face.context)

abbrev KanOperands.observed (operands : KanOperands scope) : ObservedWalls scope :=
  ⟨operands.arity, operands.guards, fun i => (operands.terms i).inferredMember⟩

/-- Pointwise equality at a fixed ordered guard table gives equality
of the entire dependent observed table. -/
theorem KanOperands.observed_congr {arity : Nat} (guards : Fin arity → WrittenFace scope)
    {first next : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
    (same : ∀ i, (first i).inferredMember = (next i).inferredMember) :
    (⟨arity, guards, first⟩ : KanOperands scope).observed = (⟨arity, guards, next⟩ : KanOperands scope).observed :=
  congrArg (ObservedWalls.mk arity guards) (funext same)

namespace ObservedWalls

variable (walls : ObservedWalls scope)

abbrev faces : Fin walls.arity → DependentKan.Exterior context := fun i => (walls.guards i).interpret

def checkAt (conversions : Conversions) {ambient : Ambient context} (form : Derivation _ ambient)
    (i : Fin walls.arity) : Option (Section (ambient.reindex (walls.faces i).includeInterval)) :=
  observeSection conversions (.pull form (walls.faces i).includeInterval) (walls.reads i)

end ObservedWalls

private def observeKanBoundary {arity : Nat} (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (faces : Fin arity → DependentKan.Exterior context)
    (lower : Section (ambient.expected.type.reindex (endpointSite context false)))
    (walls : DependentKan.Sides faces ambient.expected.type) : Option (InferredMember context) :=
  match host.kanBoundary faces ambient.expected.type with
  | none => none
  | some boundary =>
    if accepted : boundary.test lower walls = true then
      some ⟨_, DependentKan.compose ((boundary.exact _ _).mp accepted), .pull ambient.expected.form (endpointSite context true)⟩
    else none

private theorem kan_boundary_observation (host : LexicalHost) {ambient : TypeReading (intervalProduct context)}
    (lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false)))
    (walls : Lexical.WallReadings scope ambient.expected.form) :
    (checkKanBoundary host (ambient := ambient) lower walls).map SurfaceReading.inferredMember =
      observeKanBoundary host ambient (fun i => (walls.guards i).interpret) lower.member (fun i => (walls.checked i).member) := by
  unfold checkKanBoundary observeKanBoundary
  dsimp only
  cases host.kanBoundary (fun i => (walls.guards i).interpret) ambient.expected.type with
  | none => rfl
  | some boundary =>
    by_cases accepted : boundary.test lower.member (fun i => (walls.checked i).member) = true
    · simp only [dite_eq_left accepted, Option.map_some]
      rfl
    · simp only [dite_eq_right accepted, Option.map_none]

/-- An observed composition uses the actual lower formation and the
ordered checked whole lines before running the original boundary test. -/
def observeCompose (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (cap : InferredMember context) (walls : ObservedWalls scope) : Option (InferredMember context) :=
  (observeSection host.conversions (.pull ambient.expected.form (endpointSite context false)) cap).bind fun lower =>
  (allTable (walls.checkAt host.conversions ambient.expected.form)).bind fun sides =>
    observeKanBoundary host ambient walls.faces lower sides

/-- Complete readback, including failure, depends only on the cap and
ordered wall observations at the actual face-restricted inputs. -/
theorem compose_observation (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (walls : KanOperands scope) :
    (compose host ambient cap walls).map SurfaceReading.inferredMember =
      observeCompose host ambient cap.inferredMember walls.observed := by
  have rows : (allTable (walls.checkAt host.conversions ambient.expected.form)).map (fun table i => (table i).member) =
      allTable (walls.observed.checkAt host.conversions ambient.expected.form) := by
    rw [allTable_observation]
    congr 1
    funext i
    exact coerce_section_observation host.conversions (.pull ambient.expected.form (walls.faces i).includeInterval) (walls.terms i)
  simp only [compose, observeCompose, Option.bind_eq_bind, Option.map_bind,
    ← coerce_section_observation host.conversions (.pull ambient.expected.form (endpointSite context false)) cap,
    ← rows, Option.bind_map, Function.comp_def]
  apply Option.bind_congr
  intro lower _
  apply Option.bind_congr
  intro sides _
  exact kan_boundary_observation host lower (walls.checkedTable ambient.expected.form sides)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary
