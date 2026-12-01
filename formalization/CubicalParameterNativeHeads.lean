import CubicalParameterRaw

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeReading

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- Keep the chosen isomorphism as data, along with its actual query.
This lets the certificate-producing compiler use the same selection
as the ordinary checker without extracting an existential proof. -/
structure Conversion {input : Typed scope} (registry : Conversions) {target : Small context}
    (form : Derivation context target) : Type 1 where
  iso : FibrantIso input.type target
  query : registry.query input.checked.derivation.formation form = some iso

namespace Conversion

variable {input : Typed scope} {target : Small context} {form : Derivation context target} {registry : Conversions}

def typed (selection : Conversion (input := input) registry form) : TypedAt scope target :=
  ⟨convert selection.iso input.checked.member, .convert form selection.iso input.checked.derivation⟩

def native (selection : Conversion (input := input) registry form) (before : NativeReading input) :
    NativeReading (⟨target, selection.typed⟩ : Typed scope) :=
  ⟨.convert form selection.iso before.proof, rfl⟩

theorem native_tree (selection : Conversion (input := input) registry form) (before : NativeReading input) :
    (selection.native before).proof.tree = before.proof.tree :=
  rfl

theorem checked (selection : Conversion (input := input) registry form) :
    input.coerceTo registry form = some selection.typed := by
  simp only [Typed.coerceTo, selection.query, Option.map_some]
  rfl

def select (input : Typed scope) (registry : Conversions) {target : Small context} (form : Derivation context target) :
    Option (Conversion (input := input) registry form) :=
  match query : registry.query input.checked.derivation.formation form with
  | none => none
  | some iso => some ⟨iso, query⟩

theorem select_read {input : Typed scope} {target : Small context} (form : Derivation context target)
    (registry : Conversions) :
    (select input registry form).map typed = input.coerceTo registry form := by
  unfold select Typed.coerceTo
  split <;> simp_all only [Option.map_none, Option.map_some, typed]

theorem select_complete {input : Typed scope} {target : Small context} (form : Derivation context target)
    (registry : Conversions) {actual : TypedAt scope target}
    (chosen : input.coerceTo registry form = some actual) :
    ∃ selection, select input registry form = some selection ∧ selection.typed = actual :=
  Option.map_eq_some_iff.mp ((select_read form registry).trans chosen)

end Conversion

/-- An eliminator reading with computational access to its native
proof and a certificate of the exact ordinary read. -/
structure Head {expected : Option (Typed scope)} (tree : RuleTree) where
  typed : Typed scope
  native : NativeReading typed
  checked : expected = some typed
  shape : native.proof.tree = tree

private def prefer {A : Type u} (first alternative : Option A) : Option A :=
  match first with
  | some seen => some seen
  | none => alternative

private theorem immediate {A : Type u} {first alternative : Option A} {value : A} (found : first = some value) :
    prefer first alternative = some value := by
  rw [found, prefer]

private theorem fallback {A : Type u} {first alternative : Option A} (missing : first = none) :
    prefer first alternative = alternative := by
  rw [missing, prefer]

private def pathAt {context : Presheaf.{0}} (scope : Telescope context count)
    (position : Map context DependentPaths.Interval) :
    {type : Small context} → (form : Derivation context type) → (member : Section type) →
    (prior : NativeJudgement true scope member) →
    Option (Head (expected := Typed.readPathAt scope position form member) (.node .pathApply [prior.tree]))
  | _, .path family line, path, prior =>
    some ⟨.given (.pull family (DependentPaths.evaluationSite line position)) (DependentPaths.applyHead line path position),
      ⟨.pathApply family line prior position, rfl⟩, rfl, rfl⟩
  | _, _, _, _ => none

private theorem pathAt_read {context : Presheaf.{0}} (scope : Telescope context count)
    (position : Map context DependentPaths.Interval) {type : Small context} (form : Derivation context type)
    (member : Section type) (prior : NativeJudgement true scope member) :
    (pathAt scope position form member prior).map Head.typed = Typed.readPathAt scope position form member := by
  cases form <;> rfl

private theorem path_prefer (input : Typed scope) (position : WrittenPosition scope) :
    let form := input.checked.derivation.formation
    let member := input.checked.member
    let change := Map.identityMap context
    input.pathApplyWritten position = prefer (Typed.readPathAt scope position.interpret form member)
      (Typed.readPathAt scope position.interpret (form.rebuild change).tree (member.rebuilt form change)) := by
  unfold Typed.pathApplyWritten prefer
  dsimp only
  cases Typed.readPathAt scope position.interpret input.checked.derivation.formation input.checked.member <;> rfl

def selectPathApply {input : Typed scope} (before : NativeReading input) (position : WrittenPosition scope) :
    Option (Head (expected := input.pathApplyWritten position) (.node .pathApply [before.proof.tree])) :=
  let form := input.checked.derivation.formation
  let member := input.checked.member
  match visible : pathAt scope position.interpret form member before.proof with
  | some result =>
    some ⟨result.typed, result.native, (path_prefer input position).trans (immediate result.checked), result.shape⟩
  | none =>
    let exposed := before.expose
    have hidden : Typed.readPathAt scope position.interpret form member = none :=
      (pathAt_read scope position.interpret form member before.proof).symm.trans
        (congrArg (Option.map Head.typed) visible)
    (pathAt scope position.interpret (form.rebuild (Map.identityMap context)).tree
      (member.rebuilt form (Map.identityMap context)) exposed.proof).map fun result =>
      ⟨result.typed, result.native, (path_prefer input position).trans ((fallback hidden).trans result.checked),
        result.shape.trans (congrArg (fun tree => RuleTree.node .pathApply [tree]) before.expose_tree)⟩

theorem selectPathApply_read {input : Typed scope} (before : NativeReading input) (position : WrittenPosition scope) :
    (before.selectPathApply position).map Head.typed = input.pathApplyWritten position := by
  unfold selectPathApply
  dsimp only
  split
  · rename_i result _
    exact ((path_prefer input position).trans (immediate result.checked)).symm
  · rename_i hidden
    have noneSeen := (pathAt_read scope position.interpret input.checked.derivation.formation
      input.checked.member before.proof).symm.trans (congrArg (Option.map Head.typed) hidden)
    rw [Option.map_map]
    exact (pathAt_read scope position.interpret _ _ before.expose.proof).trans
      ((path_prefer input position).trans (fallback noneSeen)).symm

private def glueAt {context : Presheaf.{0}} (scope : Telescope context count) :
    {type : Small context} → (form : Derivation context type) → (member : Section type) →
    (prior : NativeJudgement true scope member) →
    Option (Head (expected := Typed.readGlueHead scope form member) (.node .unglue [prior.tree]))
  | _, .glue (input := data) base part extent, term, prior =>
    some ⟨.given base (DependentGlue.unglue data term), ⟨.unglue ⟨_, base, part, extent⟩ prior, rfl⟩, rfl, rfl⟩
  | _, _, _, _ => none

private theorem glueAt_read {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type)
    (prior : NativeJudgement true scope member) :
    (glueAt scope form member prior).map Head.typed = Typed.readGlueHead scope form member := by
  cases form <;> rfl

private theorem glue_prefer (input : Typed scope) :
    let form := input.checked.derivation.formation
    let member := input.checked.member
    let change := Map.identityMap context
    input.unglueValue = prefer (Typed.readGlueHead scope form member)
      (Typed.readGlueHead scope (form.rebuild change).tree (member.rebuilt form change)) := by
  unfold Typed.unglueValue prefer
  dsimp only
  cases Typed.readGlueHead scope input.checked.derivation.formation input.checked.member <;> rfl

def selectUnglue {input : Typed scope} (before : NativeReading input) :
    Option (Head (expected := input.unglueValue) (.node .unglue [before.proof.tree])) :=
  let form := input.checked.derivation.formation
  let member := input.checked.member
  match visible : glueAt scope form member before.proof with
  | some result =>
    some ⟨result.typed, result.native, (glue_prefer input).trans (immediate result.checked), result.shape⟩
  | none =>
    let exposed := before.expose
    have hidden : Typed.readGlueHead scope form member = none :=
      (glueAt_read scope form member before.proof).symm.trans (congrArg (Option.map Head.typed) visible)
    (glueAt scope (form.rebuild (Map.identityMap context)).tree
      (member.rebuilt form (Map.identityMap context)) exposed.proof).map fun result =>
      ⟨result.typed, result.native, (glue_prefer input).trans ((fallback hidden).trans result.checked),
        result.shape.trans (congrArg (fun tree => RuleTree.node .unglue [tree]) before.expose_tree)⟩

theorem selectUnglue_read {input : Typed scope} (before : NativeReading input) :
    before.selectUnglue.map Head.typed = input.unglueValue := by
  unfold selectUnglue
  dsimp only
  split
  · rename_i result _
    exact ((glue_prefer input).trans (immediate result.checked)).symm
  · rename_i hidden
    have noneSeen := (glueAt_read scope input.checked.derivation.formation input.checked.member before.proof).symm.trans
      (congrArg (Option.map Head.typed) hidden)
    rw [Option.map_map]
    exact (glueAt_read scope _ _ before.expose.proof).trans ((glue_prefer input).trans (fallback noneSeen)).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeReading
