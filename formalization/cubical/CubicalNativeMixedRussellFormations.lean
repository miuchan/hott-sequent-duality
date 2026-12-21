import CubicalNativeMixedNatJudgements
import CubicalLexicalDirectUniverseReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedRussell

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)
open DependentPaths (endpointSite)
open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext)
open WrittenNat (Recognizer checkNat recReading)

noncomputable section
set_option maxHeartbeats 3000000

/-- The ordinary formation and code constructors now take mixed
    recursive terms at every term premise of the original Russell rules. -/
inductive Formation : Kind → Nat → Nat → Type where
  | original (written : Expr kind n d) : Formation kind n d
  | pi (domain : Formation kind n d) (codomain : Formation kind (n + 1) d) : Formation kind n d
  | sigma (domain : Formation kind n d) (codomain : Formation kind (n + 1) d) : Formation kind n d
  | path (family : Formation kind n (d + 1)) (lower upper : MixedNat.Source .check n d) : Formation kind n d
  | observe (carrier : MixedNat.Source .synth n d) (meaning : Nat) : Formation .code n d
  | quote (type : Formation .formation n d) : Formation .code n d
  | decode (code : Formation .code n d) : Formation .formation n d
  | glue (guard : Dimension d) (base part : Formation .formation n d)
      (forward : MixedNat.Source .check n d) (extension : Nat) : Formation .formation n d

def Formation.nodes : Formation kind n d → Nat
  | .original _ | .observe _ _ => 1
  | .pi head tail | .sigma head tail | .glue _ head tail _ _ => head.nodes + tail.nodes + 1
  | .path family _ _ | .quote family | .decode family => family.nodes + 1

private theorem Formation.pi_tail_nodes (head : Formation kind n d) (tail : Formation kind (n + 1) d) :
    tail.nodes < (Formation.pi head tail).nodes := by
  simp only [Formation.nodes]
  omega

private theorem Formation.sigma_tail_nodes (head : Formation kind n d) (tail : Formation kind (n + 1) d) :
    tail.nodes < (Formation.sigma head tail).nodes := by
  simp only [Formation.nodes]
  omega

private theorem Formation.glue_part_nodes (guard : Dimension d) (base part : Formation .formation n d)
    (forward : MixedNat.Source .check n d) (extension : Nat) :
    part.nodes < (Formation.glue guard base part forward extension).nodes := by
  simp only [Formation.nodes]
  omega

private theorem Formation.path_nodes (family : Formation kind n (d + 1)) (lower upper : MixedNat.Source .check n d) :
    family.nodes < (Formation.path family lower upper).nodes := Nat.lt_succ_self _

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

def inferFuel (host : Host) (recognizer : Recognizer) :
    Nat → {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope →
      {kind : Kind} → Formation kind n scope.dimensionCount → Option (kind.Result c)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, scope, decls, _, .original written => LexicalRussell.Direct.infer host scope decls written
  | fuel + 1, _, _, scope, decls, kind, .pi head tail => do
    let first ← inferFuel host recognizer fuel scope decls head
    let domain := (kind.formed first).expected
    let next ← inferFuel host recognizer fuel (scope.term domain.type) (decls.termExtension domain.form) tail
    return kind.pi first next
  | fuel + 1, _, _, scope, decls, kind, .sigma head tail => do
    let first ← inferFuel host recognizer fuel scope decls head
    let domain := (kind.formed first).expected
    let next ← inferFuel host recognizer fuel (scope.term domain.type) (decls.termExtension domain.form) tail
    return kind.sigma first next
  | fuel + 1, c, _, scope, decls, kind, .path family lower upper => do
    let opened ← inferFuel host recognizer fuel scope.dimension decls.dimensionExtension family
    let form := (kind.formed opened).expected.form
    let low ← MixedNat.run host recognizer scope decls lower (.check ⟨⟨_, .pull form (endpointSite c false)⟩, none⟩)
    let high ← MixedNat.run host recognizer scope decls upper (.check ⟨⟨_, .pull form (endpointSite c true)⟩, none⟩)
    return kind.path opened low high
  | _ + 1, _, _, scope, decls, _, .observe term meaning => do
    let reading ← MixedNat.run host recognizer scope decls term .synth
    let interpretation ← host.meaning scope reading.type meaning
    return Reading.fromCarrier reading.member interpretation
  | fuel + 1, _, _, scope, decls, _, .quote type =>
    (inferFuel host recognizer fuel scope decls type).map Reading.fromFormation
  | fuel + 1, _, _, scope, decls, _, .decode code =>
    (inferFuel host recognizer fuel scope decls code).map decoded
  | fuel + 1, _, _, scope, decls, _, .glue guard base part forward label => do
    let formedBase ← inferFuel host recognizer fuel scope decls base
    let exterior := LexicalGlueSource.exterior scope guard
    let localScope := scope.face exterior.face
    let localDecls := decls.faceExtension exterior.face
    let formedPart ← inferFuel host recognizer fuel localScope localDecls part
    let goal := LexicalGlueSource.forwardGoal exterior formedBase.expected formedPart.expected
    let checked ← MixedNat.run host recognizer localScope localDecls forward (.check goal)
    (host.extension localScope (LexicalGlueSource.forwardMap checked.member) label).map fun extension =>
      (⟨formedBase, formedPart, checked, extension⟩ : LexicalGlueSource.Reading scope guard).asType

def infer (host : Host) (recognizer : Recognizer) (scope : Telescope c n)
    (decls : VariableDeclarations scope) (written : Formation kind n scope.dimensionCount) : Option (kind.Result c) :=
  inferFuel host recognizer written.nodes scope decls written

/-- Formation judgments record the original binder choices, code
    interpretations and the genuine mixed checks of term premises. -/
inductive Forms (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      {kind : Kind} → Formation kind n scope.dimensionCount → kind.Result c → Prop
  | original {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {written : Expr kind n scope.dimensionCount} {result : kind.Result c}
      (accepted : LexicalRussell.Direct.Forms host scope decls written result) :
      Forms host recognizer (_decls := decls) (.original written) result
  | pi {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Formation kind n scope.dimensionCount} {codomain : Formation kind (n + 1) scope.dimensionCount}
      {head : kind.Result c} {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Forms host recognizer (_decls := decls) domain head)
      (next : Forms host recognizer (_decls := decls.termExtension (kind.formed head).expected.form) codomain tail) :
      Forms host recognizer (_decls := decls) (.pi domain codomain) (kind.pi head tail)
  | sigma {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Formation kind n scope.dimensionCount} {codomain : Formation kind (n + 1) scope.dimensionCount}
      {head : kind.Result c} {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Forms host recognizer (_decls := decls) domain head)
      (next : Forms host recognizer (_decls := decls.termExtension (kind.formed head).expected.form) codomain tail) :
      Forms host recognizer (_decls := decls) (.sigma domain codomain) (kind.sigma head tail)
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {family : Formation kind n (scope.dimensionCount + 1)} {lower upper : MixedNat.Source .check n scope.dimensionCount}
      {opened : kind.Result (Russell.UATransport.intervalProduct c)}
      {low : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite c false))}
      {high : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite c true))}
      (line : Forms host recognizer (_decls := decls.dimensionExtension) family opened)
      (lowerAt : MixedNat.Derives host recognizer (_decls := decls) lower
        (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c false)⟩, none⟩) low)
      (upperAt : MixedNat.Derives host recognizer (_decls := decls) upper
        (.check ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite c true)⟩, none⟩) high) :
      Forms host recognizer (_decls := decls) (.path family lower upper) (kind.path opened low high)
  | observe {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : MixedNat.Source .synth n scope.dimensionCount} {meaning : Nat} {reading : SurfaceReading scope}
      {interpretation : Map reading.type.family.total russellUniverse.{0}}
      (checked : MixedNat.Derives host recognizer (_decls := decls) term .synth reading)
      (offered : host.meaning scope reading.type meaning = some interpretation) :
      Forms host recognizer (_decls := decls) (.observe term meaning) (Reading.fromCarrier reading.member interpretation)
  | quote {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Formation .formation n scope.dimensionCount} {reading : Lexical.TypeReading c}
      (formed : Forms host recognizer (_decls := decls) type reading) :
      Forms host recognizer (_decls := decls) (.quote type) (Reading.fromFormation reading)
  | decode {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {code : Formation .code n scope.dimensionCount} {reading : Reading c}
      (formed : Forms host recognizer (_decls := decls) code reading) :
      Forms host recognizer (_decls := decls) (.decode code) (decoded reading)
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {guard : Dimension scope.dimensionCount} {base part : Formation .formation n scope.dimensionCount}
      {forward : MixedNat.Source .check n scope.dimensionCount}
      {label : Nat} {reading : LexicalGlueSource.Reading scope guard}
      (formedBase : Forms host recognizer (_decls := decls) base reading.base)
      (formedPart : Forms host recognizer (_decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face)
        part reading.part)
      (checked : MixedNat.Derives host recognizer (_decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face)
        forward (.check (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior scope guard) reading.base.expected
          reading.part.expected)) reading.forward)
      (offered : host.extension (scope.face (LexicalGlueSource.exterior scope guard).face)
        (LexicalGlueSource.forwardMap reading.forward.member) label = some reading.extension) :
      Forms host recognizer (_decls := decls) (.glue guard base part forward label) reading.asType

theorem soundFuel (host : Host) (recognizer : Recognizer) (fuel : Nat) :
    ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {kind : Kind} (written : Formation kind n scope.dimensionCount) {result : kind.Result c},
      inferFuel host recognizer fuel scope decls written = some result →
        Forms host recognizer (_decls := decls) written result := by
  induction fuel with
  | zero =>
    intro c n scope decls kind written result accepted
    cases accepted
  | succ fuel ih =>
    intro c n scope decls kind written result accepted
    cases written with
    | original written =>
      exact .original ((LexicalRussell.Direct.infer_iff host scope decls written result).mp accepted)
    | pi head tail =>
      simp only [inferFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨first, headReads, next, tailReads, rfl⟩ := accepted
      exact .pi (ih head headReads)
        (ih (scope := scope.term (kind.formed first).expected.type)
          (decls := decls.termExtension (kind.formed first).expected.form) tail tailReads)
    | sigma head tail =>
      simp only [inferFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨first, headReads, next, tailReads, rfl⟩ := accepted
      exact .sigma (ih head headReads)
        (ih (scope := scope.term (kind.formed first).expected.type)
          (decls := decls.termExtension (kind.formed first).expected.form) tail tailReads)
    | path family lower upper =>
      simp only [inferFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨opened, familyReads, low, lowerReads, high, upperReads, rfl⟩ := accepted
      exact .path (ih (scope := scope.dimension) (decls := decls.dimensionExtension) family familyReads)
        ((MixedNat.run_iff host recognizer lower _ low).mp lowerReads)
        ((MixedNat.run_iff host recognizer upper _ high).mp upperReads)
    | observe term meaning =>
      simp only [inferFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨reading, checked, interpretation, offered, rfl⟩ := accepted
      exact .observe ((MixedNat.run_iff host recognizer term .synth reading).mp checked) offered
    | quote type =>
      obtain ⟨reading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .quote (ih type checked)
    | decode code =>
      obtain ⟨reading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .decode (ih code checked)
    | glue guard base part forward label =>
      simp only [inferFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
      obtain ⟨formedBase, baseReads, formedPart, partReads, readForward, forwardReads, extension, offered, rfl⟩ := accepted
      exact .glue (reading := ⟨formedBase, formedPart, readForward, extension⟩)
        (ih base baseReads)
        (ih (scope := scope.face (LexicalGlueSource.exterior scope guard).face)
          (decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face) part partReads)
        ((MixedNat.run_iff host recognizer (scope := scope.face (LexicalGlueSource.exterior scope guard).face)
          (decls := decls.faceExtension (LexicalGlueSource.exterior scope guard).face) forward _ readForward).mp forwardReads) offered

theorem completeFuel (host : Host) (recognizer : Recognizer) {fuel : Nat}
    {written : Formation kind n scope.dimensionCount} {result : kind.Result c}
    (formed : Forms host recognizer (_decls := decls) written result) (enough : written.nodes ≤ fuel) :
    inferFuel host recognizer fuel scope decls written = some result := by
  induction formed generalizing fuel <;> cases fuel
  all_goals try solve | simp [Formation.nodes] at enough
  case original.succ accepted fuel => exact accepted.accepts
  case pi.succ first next ihFirst ihNext fuel =>
    simp only [inferFuel, ihFirst (fuel := fuel) (by simp only [Formation.nodes] at enough; omega),
      ihNext (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Formation.pi_tail_nodes _ _) enough)),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case sigma.succ first next ihFirst ihNext fuel =>
    simp only [inferFuel, ihFirst (fuel := fuel) (by simp only [Formation.nodes] at enough; omega),
      ihNext (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Formation.sigma_tail_nodes _ _) enough)),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case path.succ line lowerAt upperAt ih fuel =>
    simp only [inferFuel, ih (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Formation.path_nodes _ _ _) enough)),
      (MixedNat.run_iff host recognizer _ _ _).mpr lowerAt, (MixedNat.run_iff host recognizer _ _ _).mpr upperAt,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case observe.succ checked offered fuel =>
    simp only [inferFuel, (MixedNat.run_iff host recognizer _ .synth _).mpr checked, offered,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  case quote.succ formed ih fuel =>
    simp only [inferFuel, ih (fuel := fuel) (by simp only [Formation.nodes] at enough; omega), Option.map_some]
  case decode.succ formed ih fuel =>
    simp only [inferFuel, ih (fuel := fuel) (by simp only [Formation.nodes] at enough; omega), Option.map_some]
  case glue.succ formedBase formedPart checked offered ihBase ihPart fuel =>
    simp only [inferFuel, ihBase (fuel := fuel) (by simp only [Formation.nodes] at enough; omega),
      ihPart (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Formation.glue_part_nodes _ _ _ _ _) enough)),
      (MixedNat.run_iff host recognizer _ _ _).mpr checked, offered,
      Option.bind_eq_bind, Option.bind_some, Option.map_some]

theorem infer_iff (host : Host) (recognizer : Recognizer)
    (written : Formation kind n scope.dimensionCount) (result : kind.Result c) :
    infer host recognizer scope decls written = some result ↔ Forms host recognizer (_decls := decls) written result :=
  ⟨soundFuel host recognizer written.nodes written,
    fun accepted => completeFuel host recognizer accepted (Nat.le_refl _)⟩


section Use

variable (host : Host) (recognizer : Recognizer)

theorem infer_original (written : Expr kind n scope.dimensionCount) :
    infer host recognizer scope decls (.original written) =
      LexicalRussell.Direct.infer host scope decls written := rfl

/-- A mixed program computes the actual carrier argument of a code,
    whose decoding retains the complete interpretation. -/
theorem decode_observed {term : MixedNat.Source .synth n scope.dimensionCount}
    {reading : SurfaceReading scope} {label : Nat} {meaning : Map reading.type.family.total russellUniverse.{0}}
    (accepted : MixedNat.Derives host recognizer (_decls := decls) term .synth reading)
    (offered : host.meaning scope reading.type label = some meaning) :
    infer host recognizer scope decls (.decode (.observe term label)) =
      some (decoded (Reading.fromCarrier reading.member meaning)) :=
  (infer_iff host recognizer _ _).mpr (.decode (.observe accepted offered))

/-- Check a mixed term at the independently read recursive formation. -/
def ascribe (scope : Telescope c n) (decls : VariableDeclarations scope)
    (type : Formation .formation n scope.dimensionCount) (body : MixedNat.Source .check n scope.dimensionCount) :
    Option (SurfaceReading scope) := do
  let expected ← infer host recognizer scope decls type
  let checked ← MixedNat.run host recognizer scope decls body (.check expected)
  return .ofDecorated checked.term

theorem ascribe_iff (type : Formation .formation n scope.dimensionCount)
    (body : MixedNat.Source .check n scope.dimensionCount) (result : SurfaceReading scope) :
    ascribe host recognizer scope decls type body = some result ↔
      ∃ (expected : Lexical.TypeReading c) (checked : SurfaceAt scope expected.expected.form),
        Forms host recognizer (_decls := decls) type expected ∧
          MixedNat.Derives host recognizer (_decls := decls) body (.check expected) checked ∧
          SurfaceReading.ofDecorated checked.term = result := by
  simp only [ascribe, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨expected, formed, checked, accepts, same⟩
    exact ⟨expected, checked, (infer_iff host recognizer type expected).mp formed,
      (MixedNat.run_iff host recognizer body (.check expected) checked).mp accepts, same⟩
  · rintro ⟨expected, checked, formed, accepts, same⟩
    exact ⟨expected, (infer_iff host recognizer type expected).mpr formed, checked,
      (MixedNat.run_iff host recognizer body (.check expected) checked).mpr accepts, same⟩

/-- Reuse the chosen structured formation for checking and the actual
    universe-term formation for the final Russell read. -/
def ascribeCode (scope : Telescope c n) (decls : VariableDeclarations scope)
    (code : Formation .code n scope.dimensionCount) (body : MixedNat.Source .check n scope.dimensionCount) :
    Option (SurfaceReading scope) := do
  let reading ← infer host recognizer scope decls code
  let checked ← MixedNat.run host recognizer scope decls body (.check reading.formed)
  return .ofDecorated (reading.atDecodedFormation checked).term

theorem ascribeCode_iff (code : Formation .code n scope.dimensionCount)
    (body : MixedNat.Source .check n scope.dimensionCount) (result : SurfaceReading scope) :
    ascribeCode host recognizer scope decls code body = some result ↔
      ∃ (reading : Reading c) (checked : SurfaceAt scope reading.formed.expected.form),
        Forms host recognizer (_decls := decls) code reading ∧
          MixedNat.Derives host recognizer (_decls := decls) body (.check reading.formed) checked ∧
          SurfaceReading.ofDecorated (reading.atDecodedFormation checked).term = result := by
  simp only [ascribeCode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨reading, formed, checked, accepts, same⟩
    exact ⟨reading, checked, (infer_iff host recognizer code reading).mp formed,
      (MixedNat.run_iff host recognizer body (.check reading.formed) checked).mp accepts, same⟩
  · rintro ⟨reading, checked, formed, accepts, same⟩
    exact ⟨reading, (infer_iff host recognizer code reading).mpr formed, checked,
      (MixedNat.run_iff host recognizer body (.check reading.formed) checked).mpr accepts, same⟩

/-- The Nat rule can select its motive using the mixed recursive
    formation checker, including a decoded carrier observation there. -/
def recursor (scope : Telescope c n) (decls : VariableDeclarations scope)
    (motive : Formation .formation (n + 1) scope.dimensionCount)
    (base : MixedNat.Source .check n scope.dimensionCount)
    (step : MixedNat.Source .check (n + 2) scope.dimensionCount)
    (input : MixedNat.Source .synth n scope.dimensionCount) : Option (SurfaceReading scope) := do
  let family ← infer host recognizer (scope.term (natural _)) (decls.termExtension (naturalForm _)) motive
  let form := family.expected.form
  let zeroAt ← MixedNat.run host recognizer scope decls base (.check ⟨⟨_, .pull form zero.member⟩, none⟩)
  let stepAt ← MixedNat.run host recognizer (stepScope scope family.expected.type) (stepDecls decls form)
    step (.check ⟨⟨_, .pull form (stepIndex family.expected.type)⟩, none⟩)
  let entry ← MixedNat.run host recognizer scope decls input .synth
  let value ← checkNat recognizer entry
  return recReading form zeroAt stepAt value

theorem recursor_iff (motive : Formation .formation (n + 1) scope.dimensionCount)
    (base : MixedNat.Source .check n scope.dimensionCount)
    (step : MixedNat.Source .check (n + 2) scope.dimensionCount)
    (input : MixedNat.Source .synth n scope.dimensionCount) (result : SurfaceReading scope) :
    recursor host recognizer scope decls motive base step input = some result ↔
      ∃ (family : Lexical.TypeReading (natural c).family.total)
        (zeroAt : SurfaceAt scope (.pull family.expected.form zero.member))
        (stepAt : SurfaceAt (stepScope scope family.expected.type) (.pull family.expected.form (stepIndex family.expected.type)))
        (entry : SurfaceReading scope) (value : Scoped.Read scope),
        Forms host recognizer (_decls := decls.termExtension (naturalForm c)) motive family ∧
          MixedNat.Derives host recognizer (_decls := decls) base
            (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) zeroAt ∧
          MixedNat.Derives host recognizer (_decls := stepDecls decls family.expected.form) step
            (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) stepAt ∧
          MixedNat.Derives host recognizer (_decls := decls) input .synth entry ∧
          checkNat recognizer entry = some value ∧ recReading family.expected.form zeroAt stepAt value = result := by
  simp only [recursor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨family, formed, zeroAt, baseRead, stepAt, stepRead, entry, inputRead, value, hasNat, same⟩
    exact ⟨family, zeroAt, stepAt, entry, value,
      (infer_iff host recognizer (scope := scope.term (natural c))
        (decls := decls.termExtension (naturalForm c)) motive family).mp formed,
      (MixedNat.run_iff host recognizer (decls := decls) base
        (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) zeroAt).mp baseRead,
      (MixedNat.run_iff host recognizer (scope := stepScope scope family.expected.type)
        (decls := stepDecls decls family.expected.form) step
        (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) stepAt).mp stepRead,
      (MixedNat.run_iff host recognizer (decls := decls) input .synth entry).mp inputRead, hasNat, same⟩
  · rintro ⟨family, zeroAt, stepAt, entry, value, formed, baseRead, stepRead, inputRead, hasNat, same⟩
    exact ⟨family, (infer_iff host recognizer (scope := scope.term (natural c))
        (decls := decls.termExtension (naturalForm c)) motive family).mpr formed,
      zeroAt, (MixedNat.run_iff host recognizer (decls := decls) base
        (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) zeroAt).mpr baseRead,
      stepAt, (MixedNat.run_iff host recognizer (scope := stepScope scope family.expected.type)
        (decls := stepDecls decls family.expected.form) step
        (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) stepAt).mpr stepRead,
      entry, (MixedNat.run_iff host recognizer (decls := decls) input .synth entry).mpr inputRead, value, hasNat, same⟩

/-- Observe a checked program of the common written language, so an
    actual mixed cut can be the carrier input of the universe operation. -/
def observeWritten (term : MixedNat.Written scope decls) (label : Nat) : Option (Reading c) := do
  let reading ← MixedNat.Written.synthesize host recognizer term
  let meaning ← host.meaning scope reading.type label
  return Reading.fromCarrier reading.member meaning

theorem observeWritten_iff (term : MixedNat.Written scope decls) (label : Nat) (result : Reading c) :
    observeWritten host recognizer term label = some result ↔
      ∃ (reading : SurfaceReading scope) (meaning : Map reading.type.family.total russellUniverse.{0}),
        MixedNat.Written.Checks host recognizer term reading ∧ host.meaning scope reading.type label = some meaning ∧
          Reading.fromCarrier reading.member meaning = result := by
  simp only [observeWritten, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    MixedNat.Written.synthesize_iff]
  constructor
  · rintro ⟨reading, accepted, meaning, offered, same⟩
    exact ⟨reading, meaning, accepted, offered, same⟩
  · rintro ⟨reading, meaning, accepted, offered, same⟩
    exact ⟨reading, accepted, meaning, offered, same⟩

/-- Mixed substitution of the carrier computes the pullback of its
    entire code if the target uses the pulled carrier interpretation. -/
theorem observeWritten_cut_code (ctx : SubstitutionContext)
    {term : MixedNat.Written ctx.source ctx.sourceDecls} {before : SurfaceReading ctx.source}
    {label : Nat} {meaning : Map before.type.family.total russellUniverse.{0}}
    (accepted : MixedNat.Written.Checks host recognizer term before)
    (targetMeaning : host.meaning ctx.target (before.pull ctx.target ctx.geometry.map).type label =
      some ((before.type.family.reindexFamilyMap ctx.geometry.map).value.thenMap meaning)) :
    (observeWritten host recognizer (.cut ctx term) label).map Reading.code =
      some (ctx.geometry.map.thenMap (Reading.fromCarrier before.member meaning).code) := by
  let pulled := before.pull ctx.target ctx.geometry.map
  let comparison := Comparison.canonical before.type ctx.geometry.map
  let localMeaning := comparison.map.value.thenMap meaning
  have reads : observeWritten host recognizer (.cut ctx term) label =
      some (Reading.fromCarrier pulled.member localMeaning) :=
    (observeWritten_iff host recognizer _ _ _).mpr ⟨pulled, localMeaning, .cut accepted, targetMeaning, rfl⟩
  rw [reads, Option.map_some]
  exact congrArg some (observedCode_along comparison before.member pulled.member
    (Section.recover_compares comparison before.member) meaning localMeaning rfl)

end Use

/-- Quotation reindexes the literal chosen type classifier. -/
theorem quote_pull_code {new : Presheaf.{0}} (formation : Lexical.TypeReading c) (change : Map new c) :
    ((Reading.fromFormation formation).pull change).code =
      (Reading.fromFormation ⟨⟨_, .pull formation.expected.form change⟩, none⟩).code :=
  (DependentRussell.quote_substitute formation.expected.form change).symm

/-- Native decoding of a pulled code keeps the entire reindexed fibrant
    family, including its chosen Kan operations. -/
theorem decode_pull_type {new : Presheaf.{0}} (code : Reading c) (change : Map new c) :
    (decoded (code.pull change)).expected.type = (decoded code).expected.type.reindex change :=
  DependentRussell.reuse_substitute code.code change


/-- Pull the actual formation tree or the whole universe code along
    the same interpreted mixed substitution. -/
def pullResult {new : Presheaf.{0}} (change : Map new c) :
    (kind : Kind) → kind.Result c → kind.Result new
  | .formation, entry => ⟨⟨_, .pull entry.expected.form change⟩, none⟩
  | .code, entry => entry.pull change

/-- A literal mixed cut can close a recursive type or code expression
    in the original written dependent substitution context. -/
inductive Written : {c : Presheaf.{0}} → {n : Nat} →
    (scope : Telescope c n) → VariableDeclarations scope → Kind → Type 1
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (expression : Formation kind n scope.dimensionCount) : Written scope decls kind
  | cut (ctx : SubstitutionContext) (body : Written ctx.source ctx.sourceDecls kind) :
      Written ctx.target ctx.targetDecls kind

namespace Written

def read (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      {kind : Kind} → Written scope decls kind → Option (kind.Result c)
  | _, _, scope, decls, _, .raw expression => infer host recognizer scope decls expression
  | _, _, _, _, kind, .cut ctx body => (read host recognizer body).map (pullResult ctx.geometry.map kind)
termination_by structural _ _ _ _ _ written => written

inductive Checks (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      {kind : Kind} → Written scope _decls kind → kind.Result c → Prop
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {expression : Formation kind n scope.dimensionCount} {entry : kind.Result c}
      (accepted : Forms host recognizer (_decls := decls) expression entry) :
      Checks host recognizer (.raw expression : Written scope decls kind) entry
  | cut {ctx : SubstitutionContext} {body : Written ctx.source ctx.sourceDecls kind} {entry : kind.Result ctx.old}
      (accepted : Checks host recognizer body entry) :
      Checks host recognizer (.cut ctx body) (pullResult ctx.geometry.map kind entry)

theorem sound (host : Host) (recognizer : Recognizer) (written : Written scope decls kind)
    {entry : kind.Result c} :
    read host recognizer written = some entry → Checks host recognizer written entry := by
  induction written with
  | raw expression => exact fun seen => .raw ((infer_iff host recognizer expression entry).mp seen)
  | cut ctx body ih =>
    intro selected
    obtain ⟨old, reads, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact .cut (ih reads)

theorem complete (host : Host) (recognizer : Recognizer) {written : Written scope decls kind} {entry : kind.Result c}
    (accepted : Checks host recognizer written entry) : read host recognizer written = some entry := by
  induction accepted with
  | raw accepted => exact (infer_iff host recognizer _ _).mpr accepted
  | @cut kind ctx body entry accepted ih =>
    exact congrArg (Option.map (pullResult ctx.geometry.map kind)) ih

theorem read_iff (host : Host) (recognizer : Recognizer) (written : Written scope decls kind)
    (entry : kind.Result c) :
    read host recognizer written = some entry ↔ Checks host recognizer written entry :=
  ⟨sound host recognizer written, complete host recognizer⟩

/-- The full code observed after the cut is the original chosen code
    precomposed with the actual interpreted mixed substitution. -/
theorem cut_code (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls .code} {entry : Reading ctx.old}
    (accepted : Checks host recognizer body entry) :
    (read host recognizer (.cut ctx body)).map Reading.code = some (ctx.geometry.map.thenMap entry.code) :=
  congrArg (Option.map Reading.code) (complete host recognizer (.cut (ctx := ctx) accepted))

/-- The literal formation tree after the mixed cut is its original
    native pullback tree, retaining the chosen fibrant type. -/
theorem cut_formation (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls .formation} {entry : Lexical.TypeReading ctx.old}
    (accepted : Checks host recognizer body entry) :
    (read host recognizer (.cut ctx body)).map Lexical.TypeReading.expected =
      some ⟨_, .pull entry.expected.form ctx.geometry.map⟩ :=
  congrArg (Option.map Lexical.TypeReading.expected) (complete host recognizer (.cut (ctx := ctx) accepted))

end Written


end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedRussell
