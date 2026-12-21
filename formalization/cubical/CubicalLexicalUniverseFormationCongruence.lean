import CubicalLexicalUniverseTypedReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

section Glue

/-- The formed forward function is an actual section at the checked
partial domain, with codomain the base restricted to the same face. -/
abbrev GlueFunction (outer : DependentKan.Exterior context) (base : Small context)
    (part : Small outer.face.context) :=
  Section (part.pi ((base.reindex (forgetFace outer.face)).reindex part.family.projection))

abbrev GlueExtension (outer : DependentKan.Exterior context) (base : Small context)
    (part : Small outer.face.context) (forward : GlueFunction outer base part) :=
  Data.FibreExtension (data := Data.fullFibreData (LexicalGlueSource.forwardMap forward)) (cof := Cofibrations.original)

/-- Equality of the actual base and part types and of the actual
function section determines transport of the extension evidence. -/
def retargetGlueExtension (outer : DependentKan.Exterior context)
    {base nextBase : Small context} {part nextPart : Small outer.face.context}
    {first : GlueFunction outer base part} {next : GlueFunction outer nextBase nextPart}
    (baseEq : base = nextBase) (partEq : part = nextPart) (forwardEq : HEq first next)
    (extension : GlueExtension outer base part first) : GlueExtension outer nextBase nextPart next := by
  subst nextBase
  subst nextPart
  have same := eq_of_heq forwardEq
  subst next
  exact extension

private def nativeGlueType (outer : DependentKan.Exterior context) (base : Small context) (part : Small outer.face.context)
    (forward : GlueFunction outer base part) (extension : GlueExtension outer base part forward) : Small context :=
  (⟨outer, ⟨base, .given base⟩, ⟨part, .given part⟩, ⟨LexicalGlueSource.forwardMap forward, extension⟩⟩ :
    LexicalGlueType context).formation.type

private theorem nativeGlueType_retarget (outer : DependentKan.Exterior context)
    {base nextBase : Small context} {part nextPart : Small outer.face.context}
    {first : GlueFunction outer base part} {next : GlueFunction outer nextBase nextPart}
    (baseEq : base = nextBase) (partEq : part = nextPart) (forwardEq : HEq first next)
    (extension : GlueExtension outer base part first) :
    nativeGlueType outer base part first extension =
      nativeGlueType outer nextBase nextPart next (retargetGlueExtension outer baseEq partEq forwardEq extension) := by
  subst nextBase
  subst nextPart
  have same := eq_of_heq forwardEq
  subst next
  rfl

/-- Literal equality of the selected child types carries the whole
forward checking type, including its chosen Kan operation. -/
theorem glueForward_type_eq (outer : DependentKan.Exterior context) {base nextBase : ExpectedType context}
    {part nextPart : ExpectedType outer.face.context} (baseEq : base.type = nextBase.type)
    (partEq : part.type = nextPart.type) :
    (LexicalGlueSource.forwardGoal outer base part).expected.type =
      (LexicalGlueSource.forwardGoal outer nextBase nextPart).expected.type := by
  change part.type.pi ((base.type.reindex (forgetFace outer.face)).reindex part.type.family.projection) =
    nextPart.type.pi ((nextBase.type.reindex (forgetFace outer.face)).reindex nextPart.type.family.projection)
  rw [baseEq, partEq]

end Glue

namespace ConvertedEndpoint

variable {host : LexicalHost} {decls : VariableDeclarations scope} {term : LexicalTerm count scope.dimensionCount}
variable {goal next : Lexical.TypeReading context}

/-- Retarget a previously checked conversion to a different literal
formation of the same actual type. -/
def retarget (first : ConvertedEndpoint host scope decls term goal) (same : goal.expected.type = next.expected.type) :
    SurfaceAt scope next.expected.form :=
  ⟨convert (same ▸ first.iso : FibrantIso first.reading.type next.expected.type) first.reading.member,
    .convert next.expected.form (same ▸ first.iso) first.reading.term, rfl⟩

private theorem convertedSection_heq {source before after : Small context} (same : before = after)
    (iso : FibrantIso source before) (member : Section source) :
    HEq (convert iso member) (convert (same ▸ iso : FibrantIso source after) member) := by
  subst after
  rfl

theorem retarget_member (first : ConvertedEndpoint host scope decls term goal) (same : goal.expected.type = next.expected.type) :
    HEq first.checked.member (first.retarget (next := next) same).member :=
  convertedSection_heq same first.iso first.reading.member

theorem retarget_checks (first : ConvertedEndpoint host scope decls term goal)
    (same : goal.expected.type = next.expected.type)
    (chosen : host.conversions.query first.reading.formation next.expected.form = some (same ▸ first.iso)) :
    Lexical.Checks host scope decls term next (first.retarget (next := next) same) :=
  .convert first.synth chosen

end ConvertedEndpoint

namespace GlueFormation

variable {guard : Dimension scope.dimensionCount}

abbrev localFace (scope : Telescope context count) (guard : Dimension scope.dimensionCount) :=
  LexicalGlueSource.exterior scope guard

variable {first : LexicalGlueSource.Reading scope guard} {base : Lexical.TypeReading context}
variable {part : Lexical.TypeReading (localFace scope guard).face.context}

/-- The rebuilt Glue reading uses the independent actual type and
function readings, transporting only its chosen extension certificate. -/
def retarget (first : LexicalGlueSource.Reading scope guard) (base : Lexical.TypeReading context)
    (part : Lexical.TypeReading (localFace scope guard).face.context)
    (forward : SurfaceAt (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardGoal (localFace scope guard) base.expected part.expected).expected.form)
    (baseEq : first.base.expected.type = base.expected.type) (partEq : first.part.expected.type = part.expected.type)
    (forwardEq : HEq first.forward.member forward.member) : LexicalGlueSource.Reading scope guard :=
  ⟨base, part, forward, retargetGlueExtension (localFace scope guard) baseEq partEq forwardEq first.extension⟩

/-- Assembling Glue after such retargeting preserves the whole native
fibrant type while retaining the newly checked child derivations. -/
theorem retarget_type (first : LexicalGlueSource.Reading scope guard) (base : Lexical.TypeReading context)
    (part : Lexical.TypeReading (localFace scope guard).face.context)
    (forward : SurfaceAt (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardGoal (localFace scope guard) base.expected part.expected).expected.form)
    (baseEq : first.base.expected.type = base.expected.type) (partEq : first.part.expected.type = part.expected.type)
    (forwardEq : HEq first.forward.member forward.member) :
    first.asType.expected.type = (retarget first base part forward baseEq partEq forwardEq).asType.expected.type :=
  nativeGlueType_retarget (localFace scope guard) baseEq partEq forwardEq first.extension

/-- Reassemble the actual Glue rule when its written child expressions
change at equal native types, and the checked face function and chosen
extension are transported to the new checking formation. -/
theorem reassemble {host : Host} {decls : VariableDeclarations scope}
    {oldBase newBase oldPart newPart : Expr .formation count scope.dimensionCount}
    {written : LexicalTerm count scope.dimensionCount} {label : Nat}
    (baseAt : Forms host scope decls newBase base)
    (partAt : Forms host (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) newPart part)
    {forward : SurfaceAt (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardGoal (localFace scope guard) base.expected part.expected).expected.form}
    (baseEq : first.base.expected.type = base.expected.type) (partEq : first.part.expected.type = part.expected.type)
    (forwardEq : HEq first.forward.member forward.member)
    (checked : Lexical.Checks host.lexical (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) written
      (LexicalGlueSource.forwardGoal (localFace scope guard) base.expected part.expected) forward)
    (offered : host.extension (.face scope (localFace scope guard).face) (LexicalGlueSource.forwardMap forward.member) label =
      some (retarget first base part forward baseEq partEq forwardEq).extension)
    (source : Forms host scope decls (.glue guard oldBase oldPart written label) first.asType) :
    let next := retarget first base part forward baseEq partEq forwardEq
    Forms host scope decls (.glue guard oldBase oldPart written label) first.asType ∧
      Forms host scope decls (.glue guard newBase newPart written label) next.asType ∧
      first.asType.expected.type = next.asType.expected.type :=
  ⟨source, .glue baseAt partAt checked offered, retarget_type first base part forward baseEq partEq forwardEq⟩

abbrev ForwardGoalAt (scope : Telescope context count) (guard : Dimension scope.dimensionCount)
    (base : Lexical.TypeReading context) (part : Lexical.TypeReading (localFace scope guard).face.context) :=
  LexicalGlueSource.forwardGoal (localFace scope guard) base.expected part.expected

abbrev ForwardOccurrence (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (guard : Dimension scope.dimensionCount) (base : Lexical.TypeReading context)
    (part : Lexical.TypeReading (localFace scope guard).face.context) (term : LexicalTerm count scope.dimensionCount) :=
  ConvertedEndpoint host.lexical (.face scope (localFace scope guard).face) (decls.faceExtension (localFace scope guard).face)
    term (ForwardGoalAt scope guard base part)

/-- The Glue context can replay an actual converted forward occurrence
when its target query offers the equality-transported conversion and
its exact forward map receives the transported extension certificate. -/
theorem rewrite_with_queries {host : Host} {decls : VariableDeclarations scope}
    {oldBase newBase oldPart newPart : Expr .formation count scope.dimensionCount}
    {beforeBase afterBase : Lexical.TypeReading context}
    {beforePart afterPart : Lexical.TypeReading (localFace scope guard).face.context}
    {written : LexicalTerm count scope.dimensionCount} {label : Nat}
    (beforeBaseAt : Forms host scope decls oldBase beforeBase)
    (afterBaseAt : Forms host scope decls newBase afterBase)
    (beforePartAt : Forms host (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) oldPart beforePart)
    (afterPartAt : Forms host (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) newPart afterPart)
    (baseEq : beforeBase.expected.type = afterBase.expected.type) (partEq : beforePart.expected.type = afterPart.expected.type)
    (forward : ForwardOccurrence host scope decls guard beforeBase beforePart written)
    {extension : GlueExtension (localFace scope guard) beforeBase.expected.type beforePart.expected.type forward.checked.member}
    (beforeOffered : host.extension (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardMap forward.checked.member) label = some extension)
    (selected : let same := glueForward_type_eq (localFace scope guard) baseEq partEq
      host.lexical.conversions.query forward.reading.formation (ForwardGoalAt scope guard afterBase afterPart).expected.form =
        some (same ▸ forward.iso))
    (afterOffered : let same := glueForward_type_eq (localFace scope guard) baseEq partEq
      let moved := forward.retarget (next := ForwardGoalAt scope guard afterBase afterPart) same
      let sameMember := forward.retarget_member (next := ForwardGoalAt scope guard afterBase afterPart) same
      host.extension (.face scope (localFace scope guard).face) (LexicalGlueSource.forwardMap moved.member) label =
        some (retargetGlueExtension (localFace scope guard) baseEq partEq sameMember extension)) :
    let first : LexicalGlueSource.Reading scope guard := ⟨beforeBase, beforePart, forward.checked, extension⟩
    ∃ next : LexicalGlueSource.Reading scope guard,
      Forms host scope decls (.glue guard oldBase oldPart written label) first.asType ∧
      Forms host scope decls (.glue guard newBase newPart written label) next.asType ∧
      first.asType.expected.type = next.asType.expected.type := by
  let first : LexicalGlueSource.Reading scope guard := ⟨beforeBase, beforePart, forward.checked, extension⟩
  let same := glueForward_type_eq (localFace scope guard) baseEq partEq
  let moved := forward.retarget (next := ForwardGoalAt scope guard afterBase afterPart) same
  let sameMember := forward.retarget_member (next := ForwardGoalAt scope guard afterBase afterPart) same
  have source : Forms host scope decls (.glue guard oldBase oldPart written label) first.asType :=
    .glue beforeBaseAt beforePartAt forward.checks beforeOffered
  have target := forward.retarget_checks (next := ForwardGoalAt scope guard afterBase afterPart) same selected
  exact ⟨retarget first afterBase afterPart moved baseEq partEq sameMember,
    reassemble afterBaseAt afterPartAt baseEq partEq sameMember target afterOffered source⟩

/-- Local Glue premises after a change of child formation. The offered
extension is indexed by the function selected by the actual check. -/
structure RecheckedForward (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (guard : Dimension scope.dimensionCount) (first : LexicalGlueSource.Reading scope guard)
    (base : Lexical.TypeReading context) (part : Lexical.TypeReading (localFace scope guard).face.context)
    (baseEq : first.base.expected.type = base.expected.type) (partEq : first.part.expected.type = part.expected.type)
    (term : LexicalTerm count scope.dimensionCount) (label : Nat) where
  forward : SurfaceAt (.face scope (localFace scope guard).face) (ForwardGoalAt scope guard base part).expected.form
  same : HEq first.forward.member forward.member
  checked : Lexical.Checks host.lexical (.face scope (localFace scope guard).face)
    (decls.faceExtension (localFace scope guard).face) term (ForwardGoalAt scope guard base part) forward
  offered : host.extension (.face scope (localFace scope guard).face) (LexicalGlueSource.forwardMap forward.member) label =
    some (retarget first base part forward baseEq partEq same).extension

/-- A typed decode/quote contraction under the base of a written Glue
reuses its actual face. Contract the base by the native root theorem,
keep the checked partial type, then rebuild the exact whole formation
using the locally rechecked forward function and extension. -/
theorem contractBase_decodeQuote {host : Host} {decls : VariableDeclarations scope}
    {written partCode : Expr .formation count scope.dimensionCount}
    {term : LexicalTerm count scope.dimensionCount} {label : Nat}
    (baseAt : Forms host scope decls (.decode (.quote written)) first.base)
    (partAt : Forms host (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) partCode first.part)
    (checked : Lexical.Checks host.lexical (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) term (ForwardGoalAt scope guard first.base first.part) first.forward)
    (offered : host.extension (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardMap first.forward.member) label = some first.extension)
    (recheckForward : ∀ base, Forms host scope decls written base →
      ∀ (same : first.base.expected.type = base.expected.type),
        Nonempty (RecheckedForward host scope decls guard first base first.part same rfl term label)) :
    UniverseReduction.Step (.glue guard (.decode (.quote written)) partCode term label)
        (.glue guard written partCode term label) ∧
      ∃ next : LexicalGlueSource.Reading scope guard,
        Forms host scope decls (.glue guard (.decode (.quote written)) partCode term label) first.asType ∧
        Forms host scope decls (.glue guard written partCode term label) next.asType ∧
        first.asType.expected.type = next.asType.expected.type := by
  obtain ⟨nextBase, baseChecked, sameBase⟩ := baseAt.contract_decodeQuote
  obtain ⟨moved⟩ := recheckForward nextBase baseChecked sameBase
  let next := retarget first nextBase first.part moved.forward sameBase rfl moved.same
  exact ⟨.glueBase guard partCode term label (.decodeQuote written), next,
    reassemble baseChecked partAt sameBase rfl moved.same moved.checked moved.offered (.glue baseAt partAt checked offered)⟩

/-- The partial type contracts in the checked face scope. Its new
formation controls the domain of the rechecked forward function. -/
theorem contractPart_decodeQuote {host : Host} {decls : VariableDeclarations scope}
    {baseCode written : Expr .formation count scope.dimensionCount}
    {term : LexicalTerm count scope.dimensionCount} {label : Nat}
    (baseAt : Forms host scope decls baseCode first.base)
    (partAt : Forms host (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) (.decode (.quote written)) first.part)
    (checked : Lexical.Checks host.lexical (.face scope (localFace scope guard).face)
      (decls.faceExtension (localFace scope guard).face) term (ForwardGoalAt scope guard first.base first.part) first.forward)
    (offered : host.extension (.face scope (localFace scope guard).face)
      (LexicalGlueSource.forwardMap first.forward.member) label = some first.extension)
    (recheckForward : ∀ part, Forms host (.face scope (localFace scope guard).face)
        (decls.faceExtension (localFace scope guard).face) written part →
      ∀ (same : first.part.expected.type = part.expected.type),
        Nonempty (RecheckedForward host scope decls guard first first.base part rfl same term label)) :
    UniverseReduction.Step (.glue guard baseCode (.decode (.quote written)) term label)
        (.glue guard baseCode written term label) ∧
      ∃ next : LexicalGlueSource.Reading scope guard,
        Forms host scope decls (.glue guard baseCode (.decode (.quote written)) term label) first.asType ∧
        Forms host scope decls (.glue guard baseCode written term label) next.asType ∧
        first.asType.expected.type = next.asType.expected.type := by
  obtain ⟨nextPart, partChecked, samePart⟩ := partAt.contract_decodeQuote
  obtain ⟨moved⟩ := recheckForward nextPart partChecked samePart
  let next := retarget first first.base nextPart moved.forward rfl samePart moved.same
  exact ⟨.gluePart guard baseCode term label (.decodeQuote written), next,
    reassemble baseAt partChecked rfl samePart moved.same moved.checked moved.offered (.glue baseAt partAt checked offered)⟩

end GlueFormation

namespace Forms

/-- Contract the round trip in the codomain of an actual checked
product. The original domain derivation fixes the binder scope for
both codomain checks. -/
theorem contractPiCodomain_decodeQuote {host : Host} {decls : VariableDeclarations scope}
    {head : Expr .formation count scope.dimensionCount} {body : Expr .formation (count + 1) scope.dimensionCount}
    {first : Lexical.TypeReading context}
    (accepted : Forms host scope decls (.pi head (.decode (.quote body))) first) :
    UniverseReduction.Step (.pi head (.decode (.quote body))) (.pi head body) ∧
      ∃ next, Forms host scope decls (.pi head body) next ∧ first.expected.type = next.expected.type := by
  refine ⟨.piCodomain head (.decodeQuote body), ?_⟩
  cases accepted with
  | pi headAt tailAt =>
    obtain ⟨next, checked, same⟩ := tailAt.contract_decodeQuote
    refine ⟨_, .pi headAt checked, ?_⟩
    exact congrArg (fun type => (Kind.formation.formed _).expected.type.pi type) same

/-- The code analogue contracts a quotation of a decoding under the
actual first projection family of a checked dependent sum code. -/
theorem contractSigmaCodomain_quoteDecode {host : Host} {decls : VariableDeclarations scope}
    {head : Expr .code count scope.dimensionCount} {body : Expr .code (count + 1) scope.dimensionCount}
    {first : Reading context}
    (accepted : Forms host scope decls (.sigma head (.quote (.decode body))) first) :
    UniverseReduction.Step (.sigma head (.quote (.decode body))) (.sigma head body) ∧
      ∃ next, Forms host scope decls (.sigma head body) next ∧ first.code = next.code := by
  refine ⟨.sigmaCodomain head (.quoteDecode body), ?_⟩
  cases accepted with
  | sigma headAt tailAt =>
    obtain ⟨next, checked, same⟩ := tailAt.contract_quoteDecode
    have sameType := Kind.type_eq_of_observe_eq .code same
    refine ⟨_, .sigma headAt checked, ?_⟩
    exact congrArg (fun type => ((Kind.code.formed _).expected.type.sigma type).classify) sameType

end Forms

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
