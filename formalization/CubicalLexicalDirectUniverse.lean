import CubicalLexicalSourceFormationBridge
import CubicalLexicalSourceGlue
import CubicalLexicalSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open DependentPaths (endpointSite)
open BoundSides (Dimension)
open ScheduledRussellProducts (Small)

inductive Kind where
  | formation
  | code

/-- Type and universe expressions share the same binding syntax.
Quotation and decoding are explicit transitions between the two sorts. -/
inductive Expr : Kind → Nat → Nat → Type
  | name (label : Nat) : Expr kind terms dimensions
  | pi (domain : Expr kind terms dimensions) (codomain : Expr kind (terms + 1) dimensions) :
      Expr kind terms dimensions
  | sigma (domain : Expr kind terms dimensions) (codomain : Expr kind (terms + 1) dimensions) :
      Expr kind terms dimensions
  | path (family : Expr kind terms (dimensions + 1)) (lower upper : LexicalTerm terms dimensions) :
      Expr kind terms dimensions
  | observe (term : LexicalTerm terms dimensions) (meaning : Nat) : Expr .code terms dimensions
  | quote (type : Expr .formation terms dimensions) : Expr .code terms dimensions
  | decode (code : Expr .code terms dimensions) : Expr .formation terms dimensions
  | glue (guard : Dimension dimensions) (base part : Expr .formation terms dimensions)
      (forward : LexicalTerm terms dimensions) (extension : Nat) : Expr .formation terms dimensions

def Expr.weight : Expr kind terms dimensions → Nat
  | .name _ | .observe _ _ => 1
  | .pi domain codomain | .sigma domain codomain => domain.weight + codomain.weight + 1
  | .path family _ _ => family.weight + 1
  | .quote type => type.weight + 1
  | .decode code => code.weight + 1
  | .glue _ base part _ _ => base.weight + part.weight + 1

def Expr.subst (written : Expr kind n d) (change : LexicalSubstitution n d m e) : Expr kind m e :=
  match written with
  | .name label => .name label
  | .pi domain codomain => .pi (domain.subst change) (codomain.subst change.termBinder)
  | .sigma domain codomain => .sigma (domain.subst change) (codomain.subst change.termBinder)
  | .path family lower upper =>
    .path (family.subst change.dimensionBinder) (lower.subst change) (upper.subst change)
  | .observe term meaning => .observe (term.subst change) meaning
  | .quote type => .quote (type.subst change)
  | .decode code => .decode (code.subst change)
  | .glue guard base part forward extension =>
    .glue (guard.subst change.dimension) (base.subst change) (part.subst change) (forward.subst change) extension

theorem Expr.subst_identity : {kind : Kind} → {n d : Nat} → (written : Expr kind n d) →
    written.subst LexicalSubstitution.identity = written
  | _, _, _, .name _ => rfl
  | _, _, _, .pi domain codomain | _, _, _, .sigma domain codomain => by
    simp only [Expr.subst, LexicalSubstitution.termBinder_identity, domain.subst_identity, codomain.subst_identity]
  | _, _, _, .path family lower upper => by
    simp only [Expr.subst, LexicalSubstitution.dimensionBinder_identity, family.subst_identity,
      lower.subst_identity, upper.subst_identity]
  | _, _, _, .observe term _ => by simp only [Expr.subst, term.subst_identity]
  | _, _, _, .quote type => by simp only [Expr.subst, type.subst_identity]
  | _, _, _, .decode code => by simp only [Expr.subst, code.subst_identity]
  | _, _, _, .glue guard base part forward extension => by
    simp only [Expr.subst, base.subst_identity, part.subst_identity, forward.subst_identity]
    exact congrArg (fun face => Expr.glue face base part forward extension) (Dimension.subst_identity guard)

theorem Expr.subst_compose : {kind : Kind} → {n d m e p f : Nat} → (written : Expr kind n d) →
    (first : LexicalSubstitution n d m e) → (next : LexicalSubstitution m e p f) →
    (written.subst first).subst next = written.subst (first.thenDo next)
  | _, _, _, _, _, _, _, .name _, _, _ => rfl
  | _, _, _, _, _, _, _, .pi domain codomain, first, next
  | _, _, _, _, _, _, _, .sigma domain codomain, first, next => by
    simp only [Expr.subst, domain.subst_compose first next,
      codomain.subst_compose first.termBinder next.termBinder, LexicalSubstitution.thenDo_termBinder]
  | _, _, _, _, _, _, _, .path family lower upper, first, next => by
    simp only [Expr.subst, family.subst_compose first.dimensionBinder next.dimensionBinder,
      lower.subst_compose first next, upper.subst_compose first next, LexicalSubstitution.thenDo_dimensionBinder]
  | _, _, _, _, _, _, _, .observe term _, first, next => by simp only [Expr.subst, term.subst_compose first next]
  | _, _, _, _, _, _, _, .quote type, first, next => by simp only [Expr.subst, type.subst_compose first next]
  | _, _, _, _, _, _, _, .decode code, first, next => by simp only [Expr.subst, code.subst_compose first next]
  | _, _, _, _, _, _, _, .glue guard base part forward _, first, next => by
    simp only [Expr.subst, guard.subst_compose, base.subst_compose first next, part.subst_compose first next,
      forward.subst_compose first next]
    rfl

def Expr.ofType : LexicalType n d → Expr .formation n d
  | .name label => .name label
  | .pi domain codomain => .pi (ofType domain) (ofType codomain)
  | .sigma domain codomain => .sigma (ofType domain) (ofType codomain)
  | .path family lower upper => .path (ofType family) lower upper

def Expr.ofCode : Code n d → Expr .code n d
  | .name label => .name label
  | .quote type => .quote (ofType type)
  | .observe term meaning => .observe term meaning
  | .pi domain codomain => .pi (ofCode domain) (ofCode codomain)
  | .sigma domain codomain => .sigma (ofCode domain) (ofCode codomain)
  | .path family lower upper => .path (ofCode family) lower upper

structure Host extends LexicalRussell.Host where
  extension : ∀ {context : Presheaf.{0}} {count : Nat} (_scope : Telescope context count)
    {part base : Small context} (forward : FamilyMap part.family.projection base.family.projection (Map.identityMap context)),
    Nat → Option (Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original))

def Host.glueHost (host : Host) : LexicalGlueSource.Host := ⟨host.lexical, host.extension⟩

def Expr.ofGlue (written : LexicalGlueSource.Written n d) : Expr .formation n d :=
  .glue written.guard (.ofType written.base) (.ofType written.part) written.forward written.extension

abbrev Kind.Result (kind : Kind) (context : Presheaf.{0}) : Type 1 :=
  match kind with
  | .formation => Lexical.TypeReading context
  | .code => Reading context

abbrev Kind.formed (kind : Kind) (result : kind.Result context) : Lexical.TypeReading context :=
  match kind with
  | .formation => result
  | .code => (show Reading context from result).formed

def Kind.fromFormation (kind : Kind) (formed : Lexical.TypeReading context) : kind.Result context :=
  match kind with
  | .formation => formed
  | .code => Reading.fromFormation formed

def Kind.pi (kind : Kind) (first : kind.Result context)
    (next : kind.Result (kind.formed first).expected.type.family.total) : kind.Result context :=
  let head := (kind.formed first).expected
  let tail := (kind.formed next).expected
  kind.fromFormation ⟨⟨head.type.pi tail.type, .pi head.form tail.form⟩, none⟩

def Kind.sigma (kind : Kind) (first : kind.Result context)
    (next : kind.Result (kind.formed first).expected.type.family.total) : kind.Result context :=
  let head := (kind.formed first).expected
  let tail := (kind.formed next).expected
  kind.fromFormation ⟨⟨head.type.sigma tail.type, .sigma head.form tail.form⟩, none⟩

def Kind.path (kind : Kind) {scope : Telescope context count}
    (family : kind.Result (Russell.UATransport.intervalProduct context))
    (lower : SurfaceAt scope (.pull (kind.formed family).expected.form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull (kind.formed family).expected.form (endpointSite context true))) :
    kind.Result context :=
  kind.fromFormation (Lexical.formedPath (kind.formed family).expected.form lower upper)

def decoded (result : Reading context) : Lexical.TypeReading context :=
  ⟨result.asType, none⟩

/-- In particular the decode case checks the written code at its
occurrence and returns the actual native universe-term formation. -/
def infer (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind count scope.dimensionCount) : Option (kind.Result context) :=
  match written with
  | .name label =>
    match kind with
    | .formation => (host.lexical.typeName scope label).map fun expected => ⟨expected, none⟩
    | .code => (host.name scope label).map Reading.fromCode
  | .pi domain codomain => do
    let first ← infer host scope declarations domain
    let head := (kind.formed first).expected
    let second ← infer host (.term scope head.type) (declarations.termExtension head.form) codomain
    return kind.pi first second
  | .sigma domain codomain => do
    let first ← infer host scope declarations domain
    let head := (kind.formed first).expected
    let second ← infer host (.term scope head.type) (declarations.termExtension head.form) codomain
    return kind.sigma first second
  | .path family lower upper => do
    let opened ← infer host (.dimension scope) declarations.dimensionExtension family
    let form := (kind.formed opened).expected.form
    let low ← Lexical.checkWithDeclarations host.lexical scope declarations lower
      ⟨⟨_, .pull form (endpointSite context false)⟩, none⟩
    let high ← Lexical.checkWithDeclarations host.lexical scope declarations upper
      ⟨⟨_, .pull form (endpointSite context true)⟩, none⟩
    return kind.path opened low high
  | .observe term meaning => do
    let read ← Lexical.synthesizeWithDeclarations host.lexical scope declarations term
    let interpretation ← host.meaning scope read.type meaning
    return Reading.fromCarrier read.member interpretation
  | .quote type => (infer host scope declarations type).map Reading.fromFormation
  | .decode code => (infer host scope declarations code).map decoded
  | .glue guard base part forward label => do
    let formedBase ← infer host scope declarations base
    let exterior := LexicalGlueSource.exterior scope guard
    let localScope := Telescope.face scope exterior.face
    let localDeclarations := declarations.faceExtension exterior.face
    let formedPart ← infer host localScope localDeclarations part
    let checked ← Lexical.checkWithDeclarations host.lexical localScope localDeclarations forward
      (LexicalGlueSource.forwardGoal exterior formedBase.expected formedPart.expected)
    (host.extension localScope (LexicalGlueSource.forwardMap checked.member) label).map fun extension =>
      (⟨formedBase, formedPart, checked, extension⟩ : LexicalGlueSource.Reading scope guard).asType
termination_by written.weight
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Telescope.dimensionCount, Expr.weight]
  all_goals omega

inductive Forms (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    (scope : Telescope context count) → VariableDeclarations scope → {kind : Kind} →
    Expr kind count scope.dimensionCount → kind.Result context → Prop
  | typeName {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {label : Nat} {reading : ExpectedType context}
      (found : host.lexical.typeName scope label = some reading) :
      Forms host scope decls (.name (kind := .formation) label) ⟨reading, none⟩
  | codeName {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {label : Nat} {reading : Map context russellUniverse.{0}}
      (found : host.name scope label = some reading) :
      Forms host scope decls (.name (kind := .code) label) (Reading.fromCode reading)
  | pi {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {kind : Kind} {domain : Expr kind count scope.dimensionCount}
      {codomain : Expr kind (count + 1) scope.dimensionCount} {head : kind.Result context}
      {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Forms host scope decls domain head)
      (second : Forms host (.term scope (kind.formed head).expected.type)
        (decls.termExtension (kind.formed head).expected.form) codomain tail) :
      Forms host scope decls (.pi domain codomain) (kind.pi head tail)
  | sigma {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {kind : Kind} {domain : Expr kind count scope.dimensionCount}
      {codomain : Expr kind (count + 1) scope.dimensionCount} {head : kind.Result context}
      {tail : kind.Result (kind.formed head).expected.type.family.total}
      (first : Forms host scope decls domain head)
      (second : Forms host (.term scope (kind.formed head).expected.type)
        (decls.termExtension (kind.formed head).expected.form) codomain tail) :
      Forms host scope decls (.sigma domain codomain) (kind.sigma head tail)
  | path {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {kind : Kind} {family : Expr kind count (scope.dimensionCount + 1)}
      {lower upper : LexicalTerm count scope.dimensionCount}
      {opened : kind.Result (Russell.UATransport.intervalProduct context)}
      {low : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite context false))}
      {high : SurfaceAt scope (.pull (kind.formed opened).expected.form (endpointSite context true))}
      (line : Forms host (.dimension scope) decls.dimensionExtension family opened)
      (lowerAt : Lexical.Checks host.lexical scope decls lower
        ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite context false)⟩, none⟩ low)
      (upperAt : Lexical.Checks host.lexical scope decls upper
        ⟨⟨_, .pull (kind.formed opened).expected.form (endpointSite context true)⟩, none⟩ high) :
      Forms host scope decls (.path family lower upper) (kind.path opened low high)
  | observe {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {term : LexicalTerm count scope.dimensionCount}
      {meaning : Nat} {read : SurfaceReading scope} {interpretation : Map read.type.family.total russellUniverse.{0}}
      (synthesis : Lexical.Synthesizes host.lexical scope decls term read)
      (offered : host.meaning scope read.type meaning = some interpretation) :
      Forms host scope decls (.observe term meaning) (Reading.fromCarrier read.member interpretation)
  | quote {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {type : Expr .formation count scope.dimensionCount}
      {reading : Lexical.TypeReading context} (formed : Forms host scope decls type reading) :
      Forms host scope decls (.quote type) (Reading.fromFormation reading)
  | decode {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {code : Expr .code count scope.dimensionCount}
      {reading : Reading context} (formed : Forms host scope decls code reading) :
      Forms host scope decls (.decode code) (decoded reading)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {guard : Dimension scope.dimensionCount}
      {base part : Expr .formation count scope.dimensionCount} {forward : LexicalTerm count scope.dimensionCount}
      {label : Nat} {reading : LexicalGlueSource.Reading scope guard}
      (formedBase : Forms host scope decls base reading.base)
      (formedPart : Forms host (.face scope (LexicalGlueSource.exterior scope guard).face)
        (decls.faceExtension (LexicalGlueSource.exterior scope guard).face) part reading.part)
      (checked : Lexical.Checks host.lexical (.face scope (LexicalGlueSource.exterior scope guard).face)
        (decls.faceExtension (LexicalGlueSource.exterior scope guard).face) forward
        (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior scope guard) reading.base.expected reading.part.expected)
        reading.forward)
      (offered : host.extension (.face scope (LexicalGlueSource.exterior scope guard).face)
        (LexicalGlueSource.forwardMap reading.forward.member) label = some reading.extension) :
      Forms host scope decls (.glue guard base part forward label) reading.asType

theorem Forms.accepts {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {declarations : VariableDeclarations scope} {kind : Kind}
    {written : Expr kind count scope.dimensionCount} {result : kind.Result context}
    (derivation : Forms host scope declarations written result) :
    infer host scope declarations written = some result := by
  induction derivation with
  | typeName found => simp [infer, found] <;> rfl
  | codeName found => simp [infer, found] <;> rfl
  | pi _ _ first next => simp [infer, first, next]
  | sigma _ _ first next => simp [infer, first, next]
  | path _ lower upper first =>
    have lo := (Lexical.check_iff _ _ _ _ _ _).mpr lower
    have hi := (Lexical.check_iff _ _ _ _ _ _).mpr upper
    simp [infer, first, lo, hi]
  | observe synth meaning =>
    have atTerm := (Lexical.synthesize_iff _ _ _ _ _).mpr synth
    simp [infer, atTerm, meaning] <;> rfl
  | quote _ accepted => simp [infer, accepted] <;> rfl
  | decode _ accepted => simp [infer, accepted] <;> rfl
  | glue _ _ checked offered first second =>
    have accepted := (Lexical.check_iff _ _ _ _ _ _).mpr checked
    simp [infer, first, second, Option.bind, accepted, offered, Option.map] <;> rfl

private theorem infer_reflects_lt (host : Host) (fuel : Nat) :
    ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
      (declarations : VariableDeclarations scope) {kind : Kind}
      (written : Expr kind count scope.dimensionCount) (result : kind.Result context),
      infer host scope declarations written = some result → written.weight < fuel →
      Forms host scope declarations written result := by
  induction fuel with
  | zero =>
    intro context count scope declarations kind written result accepted size
    exact (Nat.not_lt_zero _ size).elim
  | succ fuel smaller =>
    intro context count scope declarations kind written result accepted size
    cases written with
    | name label =>
      cases kind
      · rw [infer] at accepted
        obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
        exact .typeName found
      · rw [infer] at accepted
        obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
        exact .codeName found
    | pi domain codomain =>
      rw [infer] at accepted
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨head, first, tail, second, rfl⟩ := accepted
      simp only [Expr.weight] at size
      exact .pi (smaller scope declarations domain head first (by omega))
        (smaller (.term scope (kind.formed head).expected.type)
          (declarations.termExtension (kind.formed head).expected.form) codomain tail second
          (by change codomain.weight < fuel; omega))
    | sigma domain codomain =>
      rw [infer] at accepted
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨head, first, tail, second, rfl⟩ := accepted
      simp only [Expr.weight] at size
      exact .sigma (smaller scope declarations domain head first (by omega))
        (smaller (.term scope (kind.formed head).expected.type)
          (declarations.termExtension (kind.formed head).expected.form) codomain tail second
          (by change codomain.weight < fuel; omega))
    | path family lower upper =>
      rw [infer] at accepted
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
      obtain ⟨opened, line, low, lowerAt, high, upperAt, rfl⟩ := accepted
      simp only [Expr.weight] at size
      exact .path (smaller scope.dimension declarations.dimensionExtension family opened line
          (by change family.weight < fuel; omega))
        ((Lexical.check_iff _ _ _ _ _ _).mp lowerAt) ((Lexical.check_iff _ _ _ _ _ _).mp upperAt)
    | observe term meaning =>
      rw [infer] at accepted
      have legacy : synthesize host.toHost scope declarations (.observe term meaning) = some result := by
        rw [synthesize]
        exact accepted
      obtain ⟨read, typed, interpretation, offered, rfl⟩ :=
        (synthesize_observed_exact host.toHost declarations term meaning result).mp legacy
      exact .observe ((Lexical.synthesize_iff _ _ _ _ _).mp typed) offered
    | quote type =>
      rw [infer] at accepted
      obtain ⟨reading, formed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .quote (smaller scope declarations type reading formed (by simpa only [Expr.weight, Nat.succ_lt_succ_iff] using size))
    | decode code =>
      rw [infer] at accepted
      obtain ⟨reading, formed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact .decode (smaller scope declarations code reading formed (by simpa only [Expr.weight, Nat.succ_lt_succ_iff] using size))
    | glue guard base part forward label =>
      rw [infer] at accepted
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
      obtain ⟨baseRead, baseAt, partRead, partAt, mapRead, mapAt, finished⟩ := accepted
      have selected : (host.extension (.face scope (LexicalGlueSource.exterior scope guard).face)
          (LexicalGlueSource.forwardMap mapRead.member) label).map
          (fun extension => (⟨baseRead, partRead, mapRead, extension⟩ :
            LexicalGlueSource.Reading scope guard).asType) = some result := finished
      obtain ⟨extension, extensionAt, rfl⟩ := Option.map_eq_some_iff.mp selected
      simp only [Expr.weight] at size
      let reading : LexicalGlueSource.Reading scope guard := ⟨baseRead, partRead, mapRead, extension⟩
      exact .glue (reading := reading) (smaller scope declarations base baseRead baseAt (by omega))
        (smaller (.face scope (LexicalGlueSource.exterior scope guard).face)
          (declarations.faceExtension (LexicalGlueSource.exterior scope guard).face) part partRead partAt
          (by change part.weight < fuel; omega))
        ((Lexical.check_iff _ _ _ _ _ _).mp mapAt) extensionAt

theorem infer_iff (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind count scope.dimensionCount) (result : kind.Result context) :
    infer host scope declarations written = some result ↔ Forms host scope declarations written result :=
  ⟨fun accepted => infer_reflects_lt host (written.weight + 1) scope declarations written result accepted
      (Nat.lt_succ_self _), Forms.accepts⟩

theorem infer_ofType (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : LexicalType count scope.dimensionCount) :
    infer host scope declarations (Expr.ofType written) =
      Lexical.inferTypeWithDeclarations host.lexical scope declarations written := by
  cases shape : written with
  | name label =>
    rw [Expr.ofType, infer, Lexical.inferTypeWithDeclarations]
    cases host.lexical.typeName scope label <;> rfl
  | pi domain codomain =>
    rw [Expr.ofType, infer, Lexical.inferTypeWithDeclarations, infer_ofType host scope declarations domain]
    congr 1
    funext head
    change (do
      let tail ← infer host (.term scope head.expected.type) (declarations.termExtension head.expected.form)
        (Expr.ofType codomain)
      pure (Kind.formation.pi head tail)) = _
    erw [infer_ofType host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain]
    rfl
  | sigma domain codomain =>
    rw [Expr.ofType, infer, Lexical.inferTypeWithDeclarations, infer_ofType host scope declarations domain]
    congr 1
    funext head
    change (do
      let tail ← infer host (.term scope head.expected.type) (declarations.termExtension head.expected.form)
        (Expr.ofType codomain)
      pure (Kind.formation.sigma head tail)) = _
    erw [infer_ofType host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain]
    rfl
  | path family lower upper =>
    rw [Expr.ofType, infer, Lexical.inferTypeWithDeclarations]
    erw [infer_ofType host scope.dimension declarations.dimensionExtension family]
    rfl
termination_by written.weight
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [Telescope.dimensionCount, LexicalType.weight]
  all_goals omega

theorem infer_ofCode (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : Code count scope.dimensionCount) :
    infer host scope declarations (Expr.ofCode written) = synthesize host.toHost scope declarations written := by
  cases shape : written with
  | name label => rw [Expr.ofCode, infer, synthesize] <;> rfl
  | quote type => rw [Expr.ofCode, infer, synthesize, infer_ofType host scope declarations type] <;> rfl
  | observe term meaning => rw [Expr.ofCode, infer, synthesize]
  | pi domain codomain =>
    rw [Expr.ofCode, infer, synthesize, infer_ofCode host scope declarations domain]
    congr 1
    funext head
    change (do
      let tail ← infer host (.term scope head.formed.expected.type) (declarations.termExtension head.formed.expected.form)
        (Expr.ofCode codomain)
      pure (Kind.code.pi head tail)) = _
    erw [infer_ofCode host (.term scope head.formed.expected.type) (declarations.termExtension head.formed.expected.form) codomain]
    rfl
  | sigma domain codomain =>
    rw [Expr.ofCode, infer, synthesize, infer_ofCode host scope declarations domain]
    congr 1
    funext head
    change (do
      let tail ← infer host (.term scope head.formed.expected.type) (declarations.termExtension head.formed.expected.form)
        (Expr.ofCode codomain)
      pure (Kind.code.sigma head tail)) = _
    erw [infer_ofCode host (.term scope head.formed.expected.type) (declarations.termExtension head.formed.expected.form) codomain]
    rfl
  | path family lower upper =>
    rw [Expr.ofCode, infer, synthesize]
    erw [infer_ofCode host scope.dimension declarations.dimensionExtension family]
    rfl
termination_by written.weight
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [Telescope.dimensionCount, Code.weight]
  all_goals omega

theorem infer_ofGlue (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : LexicalGlueSource.Written count scope.dimensionCount) :
    infer host scope declarations (Expr.ofGlue written) =
      (LexicalGlueSource.synthesize host.glueHost scope declarations written).map LexicalGlueSource.Reading.asType := by
  rw [Expr.ofGlue, infer, infer_ofType host scope declarations written.base]
  dsimp only
  erw [infer_ofType host (.face scope (LexicalGlueSource.exterior scope written.guard).face)
    (declarations.faceExtension (LexicalGlueSource.exterior scope written.guard).face) written.part]
  simp only [LexicalGlueSource.synthesize, Host.glueHost, Option.bind_eq_bind, Option.map_bind, Option.map_map,
    Function.comp_def]

/-- A checked written Glue formation can be quoted and decoded in one
source expression. The decoded type retains the whole chosen fibrant
structure of the actual Glue formation. -/
theorem infer_glue_quote_decode (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : LexicalGlueSource.Written count scope.dimensionCount)
    (reading : LexicalGlueSource.Reading scope written.guard)
    (accepted : LexicalGlueSource.synthesize host.glueHost scope declarations written = some reading) :
    ∃ result : Lexical.TypeReading context,
      infer host scope declarations (.decode (.quote (Expr.ofGlue written))) = some result ∧
      result.expected.type = reading.asType.expected.type := by
  refine ⟨decoded (Reading.fromFormation reading.asType), ?_, (Reading.fromFormation reading.asType).decodes⟩
  rw [infer, infer, infer_ofGlue host scope declarations written, accepted]
  rfl


/-- A written decoded ascription checks the term in the constructor
presentation retained by its code, then gives it the literal native
universe-term formation. -/
def checkDecoded (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (code : Expr .code count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount) :
    Option (SurfaceReading scope) := do
  let reading ← infer host scope declarations code
  let body ← Lexical.checkWithDeclarations host.lexical scope declarations term reading.formed
  return .ofDecorated (reading.atDecodedFormation body).term

theorem checkDecoded_iff (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (code : Expr .code count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount)
    (result : SurfaceReading scope) :
    checkDecoded host scope declarations code term = some result ↔
      ∃ reading, Forms host scope declarations code reading ∧
        ∃ body, Lexical.Checks host.lexical scope declarations term reading.formed body ∧
          SurfaceReading.ofDecorated (reading.atDecodedFormation body).term = result := by
  unfold checkDecoded
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨reading, codeAt, body, bodyAt, rfl⟩
    exact ⟨reading, (infer_iff host scope declarations code reading).mp codeAt, body,
      (Lexical.check_iff host.lexical scope declarations term reading.formed body).mp bodyAt, rfl⟩
  · rintro ⟨reading, codeAt, body, bodyAt, rfl⟩
    exact ⟨reading, codeAt.accepts, body, (Lexical.check_iff host.lexical scope declarations term reading.formed body).mpr bodyAt, rfl⟩

/-- Quotation and decoding can be inserted around any successfully
formed type with a checked inhabitant. The rule returns the native
decoded formation and retains the checked rule tree. -/
theorem check_quote_decode (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {type : Expr .formation count scope.dimensionCount} {term : LexicalTerm count scope.dimensionCount}
    {formed : Lexical.TypeReading context} {body : SurfaceAt scope formed.expected.form}
    (hasType : Forms host scope declarations type formed)
    (checked : Lexical.Checks host.lexical scope declarations term formed body) :
    let quoteReading := Reading.fromFormation formed
    ∃ result : SurfaceReading scope,
      checkDecoded host scope declarations (.quote type) term = some result ∧
      result.inferredMember =
        ⟨quoteReading.asType.type, cast (congrArg Section quoteReading.decodes.symm) body.member, quoteReading.asType.form⟩ ∧
      result.term.ruleTree = body.term.ruleTree := by
  let quoteReading := Reading.fromFormation formed
  let native := quoteReading.atDecodedFormation body
  let result := SurfaceReading.ofDecorated native.term
  refine ⟨result, (checkDecoded_iff host scope declarations (.quote type) term result).mpr
    ⟨quoteReading, .quote hasType, body, checked, rfl⟩, ?_, quoteReading.atDecodedFormation_tree body⟩
  change (⟨quoteReading.asType.type, native.member, quoteReading.asType.form⟩ : InferredMember context) = _
  rw [quoteReading.atDecodedFormation_member body]
  rfl

namespace Example

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (registry eqIso)

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def naturalReading (context : Presheaf.{0}) : Lexical.TypeReading context :=
  ⟨⟨_, .pull (.given fibrantNat) (terminalMap context)⟩, none⟩

private def opened (context : Presheaf.{0}) : Lexical.TypeReading (intervalProduct context) :=
  decoded (Reading.fromFormation (naturalReading (intervalProduct context)))

private def endpoint (context : Presheaf.{0}) (side : Bool) : ExpectedType context :=
  ⟨_, .pull (opened context).expected.form (endpointSite context side)⟩

private def value (context : Presheaf.{0}) (side : Bool) : Section (endpoint context side).type :=
  let numeral : Section fibrantNat :=
    ⟨⟨fun site => ⟨site, if side then (1 : Nat) else (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  let code := Reading.fromFormation (naturalReading (intervalProduct context))
  let original : Section code.formed.expected.type := numeral.pull (terminalMap (intervalProduct context))
  let decodedSection : Section code.asType.type := cast (congrArg Section code.decodes.symm) original
  decodedSection.pull (endpointSite context side)

private def termAt (scope : Telescope context count) (side : Bool) : SurfaceReading scope :=
  .ofDecorated (.given (endpoint context side).form (value context side))

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ _ := some (naturalReading context).expected
    termName scope label := some (termAt scope (label == 1))
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def checked (scope : Telescope context count) (side : Bool) :
    SurfaceAt scope (endpoint context side).form :=
  ⟨_, .convert (endpoint context side).form (eqIso rfl) (termAt scope side).term, rfl⟩

private theorem checks_endpoint (scope : Telescope context count) (decls : VariableDeclarations scope)
    (side : Bool) :
    Lexical.Checks host.lexical scope decls (.name (if side then 1 else 0)) ⟨endpoint context side, none⟩
      (checked scope side) := by
  have known : host.lexical.termName scope (if side then 1 else 0) = some (termAt scope side) := by
    cases side <;> rfl
  have query : registry.query (termAt scope side).formation (endpoint context side).form = some (eqIso rfl) := by
    classical
    change (if equality : (endpoint context side).type = (endpoint context side).type
      then some (eqIso equality) else none) = _
    rw [dite_eq_left rfl]
    rfl
  exact .convert (.name known) query

private def decodedNat : Expr .formation n d := .decode (.quote (.name 0))

private theorem reads_nat (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Forms host scope decls decodedNat (decoded (Reading.fromFormation (naturalReading context))) :=
  .decode (.quote (.typeName rfl))

private def rawPath : Expr .formation n d := .path decodedNat (.name 0) (.name 1)

private def pathReading (scope : Telescope context count) : Lexical.TypeReading context :=
  Kind.formation.path (opened context) (checked scope false) (checked scope true)

private theorem reads_path (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Forms host scope decls rawPath (pathReading scope) :=
  .path (reads_nat scope.dimension decls.dimensionExtension)
    (checks_endpoint scope decls false) (checks_endpoint scope decls true)

/-- Decode a written quote in a sum domain and use a decoded family
under a Path binder in its codomain. The old term checker checks both
endpoints at the native pulled appearances of the decoded family. -/
theorem nested_decode_path_infers :
    let scope := Telescope.empty terminal
    let decls := VariableDeclarations.default scope
    let head := decoded (Reading.fromFormation (naturalReading terminal))
    let tail := pathReading (.term scope head.expected.type)
    infer host scope decls (.sigma decodedNat rawPath) = some (Kind.formation.sigma head tail) := by
  dsimp only
  exact (Forms.sigma (reads_nat _ _) (reads_path _ _)).accepts

end Example

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
