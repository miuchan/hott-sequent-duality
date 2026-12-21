import CubicalLexicalIntroductionAdequacy

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

set_option backward.isDefEq.respectTransparency false

open FormationCompiler (Derivation)
open DependentPaths (Ambient endpointSite)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

private theorem kan_boundary_exact (host : LexicalHost)
    {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    (lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false)))
    (sides : WallReadings scope ambient.expected.form) (result : SurfaceReading scope) :
    checkKanBoundary host lower sides = some result ↔
      ∃ boundary, host.kanBoundary (fun i => (sides.guards i).interpret) ambient.expected.type = some boundary ∧
        ∃ fits : DependentKan.Valid (fun i => (sides.guards i).interpret) lower.member
          (fun i => (sides.checked i).member), SurfaceReading.ofDecorated
            (.compose (fun i => (sides.guards i).interpret) sides.guards rfl ambient.expected.form
              lower.term (fun i => (sides.checked i).term) fits) = result := by
  unfold checkKanBoundary
  dsimp only
  cases selected : host.kanBoundary (fun i => (sides.guards i).interpret) ambient.expected.type with
  | none => simp
  | some boundary =>
    dsimp only
    constructor
    · intro success
      by_cases accepted : boundary.test lower.member (fun i => (sides.checked i).member) = true
      · rw [dite_eq_left accepted] at success
        exact ⟨boundary, rfl, (boundary.exact _ _).mp accepted, Option.some.inj success⟩
      · rw [dite_eq_right accepted] at success
        cases success
    · rintro ⟨chosen, h, fits, rfl⟩
      cases Option.some.inj h
      rw [dite_eq_left ((boundary.exact _ _).mpr fits)]

mutual

/-- The executable checker forms exactly the declared lexical types,
including their actual domain or ambient formations. -/
theorem inferType_iff (host : LexicalHost) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (code : LexicalType count scope.dimensionCount) (result : TypeReading context) :
    inferTypeWithDeclarations host scope declarations code = some result ↔
      Forms host scope declarations code result := by
  cases source : code with
  | name label =>
    rw [inferTypeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨_, named, rfl⟩
      exact .name named
    · intro proof
      cases proof with
      | name named => exact ⟨_, named, rfl⟩
  | pi domain codomain =>
    rw [inferTypeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨head, first, tail, second, rfl⟩
      exact .pi ((inferType_iff host scope declarations domain head).mp first)
        ((inferType_iff host (.term scope head.expected.type)
          (declarations.termExtension head.expected.form) codomain tail).mp second)
    · intro proof
      cases proof with
      | pi first second =>
        rename_i head tail
        exact ⟨head, (inferType_iff host scope declarations domain head).mpr first, tail,
          (inferType_iff host (.term scope head.expected.type)
            (declarations.termExtension head.expected.form) codomain tail).mpr second, rfl⟩
  | sigma domain codomain =>
    rw [inferTypeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨head, first, tail, second, rfl⟩
      exact .sigma ((inferType_iff host scope declarations domain head).mp first)
        ((inferType_iff host (.term scope head.expected.type)
          (declarations.termExtension head.expected.form) codomain tail).mp second)
    · intro proof
      cases proof with
      | sigma first second =>
        rename_i head tail
        exact ⟨head, (inferType_iff host scope declarations domain head).mpr first, tail,
          (inferType_iff host (.term scope head.expected.type)
            (declarations.termExtension head.expected.form) codomain tail).mpr second, rfl⟩
  | path family lower upper =>
    rw [inferTypeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨opened, formed, low, lowerRead, high, upperRead, rfl⟩
      exact .path ((inferType_iff host (.dimension scope) declarations.dimensionExtension family opened).mp formed)
        ((check_iff host scope declarations lower ⟨⟨_, .pull opened.expected.form (endpointSite context false)⟩, none⟩ low).mp lowerRead)
        ((check_iff host scope declarations upper ⟨⟨_, .pull opened.expected.form (endpointSite context true)⟩, none⟩ high).mp upperRead)
    · intro proof
      cases proof with
      | path formed lowerRead upperRead =>
        rename_i opened low high
        exact ⟨opened, (inferType_iff host (.dimension scope) declarations.dimensionExtension family opened).mpr formed,
          low, (check_iff host scope declarations lower ⟨⟨_, .pull opened.expected.form (endpointSite context false)⟩, none⟩ low).mpr lowerRead,
          high, (check_iff host scope declarations upper ⟨⟨_, .pull opened.expected.form (endpointSite context true)⟩, none⟩ high).mpr upperRead, rfl⟩
termination_by (code.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try rw [source]
  all_goals apply Prod.Lex.left
  all_goals try simp only [LexicalType.weight]
  all_goals omega

/-- Synthesis agrees with the source rules at the exact indexed reading.
In particular, a Kan rule requires its genuine lower and overlap laws. -/
theorem synthesize_iff (host : LexicalHost) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (term : LexicalTerm count scope.dimensionCount) (result : SurfaceReading scope) :
    synthesizeWithDeclarations host scope declarations term = some result ↔
      Synthesizes host scope declarations term result := by
  cases source : term with
  | name label =>
    rw [synthesizeWithDeclarations]
    exact ⟨.name, fun proof => by cases proof with | name named => exact named⟩
  | «variable» index =>
    rw [synthesizeWithDeclarations, Option.some.injEq]
    exact ⟨fun h => h ▸ .variable declarations index, fun proof => by cases proof; rfl⟩
  | apply function argument =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨fn, principal, head, selected, arg, operand, rfl⟩
      exact .apply ((synthesize_iff host scope declarations function fn).mp principal) selected
        ((check_iff host scope declarations argument ⟨⟨head.domain, head.head⟩, none⟩ arg).mp operand)
    · intro proof
      cases proof with
      | apply principal selected operand =>
        rename_i fn head arg
        exact ⟨fn, (synthesize_iff host scope declarations function fn).mpr principal, head, selected, arg,
          (check_iff host scope declarations argument ⟨⟨head.domain, head.head⟩, none⟩ arg).mpr operand, rfl⟩
  | first operand =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨reading, principal, projected⟩
      exact .first ((synthesize_iff host scope declarations operand reading).mp principal) projected
    · intro proof
      cases proof with
      | first principal projected =>
        exact ⟨_, (synthesize_iff host scope declarations operand _).mpr principal, projected⟩
  | second operand =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨reading, principal, projected⟩
      exact .second ((synthesize_iff host scope declarations operand reading).mp principal) projected
    · intro proof
      cases proof with
      | second principal projected =>
        exact ⟨_, (synthesize_iff host scope declarations operand _).mpr principal, projected⟩
  | pathApply operand position =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨reading, principal, projected⟩
      exact .pathApply ((synthesize_iff host scope declarations operand reading).mp principal) projected
    · intro proof
      cases proof with
      | pathApply principal projected =>
        exact ⟨_, (synthesize_iff host scope declarations operand _).mpr principal, projected⟩
  | unglue operand =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨reading, principal, projected⟩
      exact .unglue ((synthesize_iff host scope declarations operand reading).mp principal) projected
    · intro proof
      cases proof with
      | unglue principal projected =>
        exact ⟨_, (synthesize_iff host scope declarations operand _).mpr principal, projected⟩
  | annotate type operand =>
    rw [synthesizeWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨expected, formed, checked, checking, rfl⟩
      exact .annotate ((inferType_iff host scope declarations type expected).mp formed)
        ((check_iff host scope declarations operand expected checked).mp checking)
    · intro proof
      cases proof with
      | annotate formed checking =>
        exact ⟨_, (inferType_iff host scope declarations type _).mpr formed, _,
          (check_iff host scope declarations operand _ _).mpr checking, rfl⟩
  | compose family cap walls =>
    rw [synthesizeWithDeclarations.eq_def]
    dsimp only
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ambient, formed, lower, capRead, sides, wallRead, boundaryRead⟩
      obtain ⟨boundary, available, fits, rfl⟩ := (kan_boundary_exact host lower sides result).mp boundaryRead
      exact .compose ((inferType_iff host (.dimension scope) declarations.dimensionExtension family ambient).mp formed)
        ((check_iff host scope declarations cap ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ lower).mp capRead)
        ((checkWalls_iff host scope declarations ambient.expected.form walls sides).mp wallRead) available fits
    · intro proof
      cases proof with
      | compose formed capRead wallRead available fits =>
        rename_i ambient lower sides boundary
        exact ⟨ambient, (inferType_iff host (.dimension scope) declarations.dimensionExtension family ambient).mpr formed,
          lower, (check_iff host scope declarations cap ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ lower).mpr capRead,
          sides, (checkWalls_iff host scope declarations ambient.expected.form walls sides).mpr wallRead,
          (kan_boundary_exact host lower sides _).mpr ⟨boundary, available, fits, rfl⟩⟩
  | lambda _ | pair _ _ | pathAbstract _ | glue _ _ =>
    rw [synthesizeWithDeclarations.eq_def]
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      cases impossible
termination_by (term.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try rw [source]
  all_goals apply Prod.Lex.left
  all_goals try simp only [LexicalTerm.weight]
  all_goals omega

/-- Checking validates exactly the source rule, at the stated
formation and with all premises interpreted in their scopes. -/
theorem check_iff (host : LexicalHost) {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (declarations : VariableDeclarations scope) (term : LexicalTerm count scope.dimensionCount)
    (goal : TypeReading context) (result : SurfaceAt scope goal.expected.form) :
    checkWithDeclarations host scope declarations term goal = some result ↔
      Checks host scope declarations term goal result := by
  cases source : term
  case lambda body =>
    rw [check_lambda_iff]
    constructor
    · rintro ⟨domain, range, head, tail, site, inside, selected, checked, rfl⟩
      exact .lambda selected ((check_iff host (.term scope domain)
        (declarations.termExtension head) body ⟨⟨_, tail⟩, none⟩ inside).mp checked)
    · intro proof
      cases proof with
      | lambda selected checked =>
        rename_i domain range head tail inside site
        exact ⟨domain, range, head, tail, site, inside, selected, (check_iff host (.term scope domain)
          (declarations.termExtension head) body ⟨⟨_, tail⟩, none⟩ inside).mpr checked, rfl⟩
      | convert inferred _ => cases inferred
  case pair lhs rhs =>
    rw [check_pair_iff]
    constructor
    · rintro ⟨domain, range, head, tail, site, first, second, selected, left, right, rfl⟩
      exact .pair selected ((check_iff host scope declarations lhs ⟨⟨_, head⟩, none⟩ first).mp left)
        ((check_iff host scope declarations rhs ⟨⟨_, .pull tail first.member.member⟩, none⟩ second).mp right)
    · intro proof
      cases proof with
      | pair selected left right =>
        rename_i domain range head tail first second site
        exact ⟨domain, range, head, tail, site, first, second, selected,
          (check_iff host scope declarations lhs ⟨⟨_, head⟩, none⟩ first).mpr left,
          (check_iff host scope declarations rhs ⟨⟨_, .pull tail first.member.member⟩, none⟩ second).mpr right, rfl⟩
      | convert inferred _ => cases inferred
  case pathAbstract body =>
    rw [check_pathAbstract_iff]
    constructor
    · rintro ⟨ambient, form, ends, site, inside, boundary, selected, checked, test, fits, rfl⟩
      exact .pathAbstract selected ((check_iff host (.dimension scope)
        declarations.dimensionExtension body ⟨⟨_, form⟩, none⟩ inside).mp checked) test fits
    · intro proof
      cases proof with
      | pathAbstract selected checked test fits =>
        rename_i ambient form ends boundary inside site
        exact ⟨ambient, form, ends, site, inside, boundary, selected, (check_iff host (.dimension scope)
          declarations.dimensionExtension body ⟨⟨_, form⟩, none⟩ inside).mpr checked, test, fits, rfl⟩
      | convert inferred _ => cases inferred
  case glue base part =>
    rw [check_glue_iff]
    constructor
    · rintro ⟨formed, site, whole, localPart, boundary, selected, baseAt, partAt, test, fits, rfl⟩
      exact .glue selected ((check_iff host scope declarations base ⟨⟨_, formed.base⟩, none⟩ whole).mp baseAt)
        ((check_iff host (.face scope formed.input.face) (declarations.faceExtension formed.input.face)
          part ⟨⟨_, formed.part⟩, none⟩ localPart).mp partAt) test fits
    · intro proof
      cases proof with
      | glue selected baseAt partAt test fits =>
        rename_i formed boundary whole localPart site
        exact ⟨formed, site, whole, localPart, boundary, selected,
          (check_iff host scope declarations base ⟨⟨_, formed.base⟩, none⟩ whole).mpr baseAt,
          (check_iff host (.face scope formed.input.face) (declarations.faceExtension formed.input.face)
            part ⟨⟨_, formed.part⟩, none⟩ localPart).mpr partAt, test, fits, rfl⟩
      | convert inferred _ => cases inferred
  all_goals
    rw [checkWithDeclarations.eq_def]
    dsimp only
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨reading, inferred, converted⟩
      obtain ⟨iso, selected, rfl⟩ := (reading.coerce_exact host.conversions goal.expected.form result).mp converted
      exact .convert ((synthesize_iff host scope declarations _ reading).mp inferred) selected
    · intro proof
      cases proof with
      | convert inferred selected =>
        exact ⟨_, (synthesize_iff host scope declarations _ _).mpr inferred,
          (SurfaceReading.coerce_exact _ host.conversions goal.expected.form _).mpr ⟨_, selected, rfl⟩⟩
termination_by (term.weight, 1)
decreasing_by
  all_goals simp_wf
  all_goals try rw [source]
  all_goals first
    | apply Prod.Lex.right
      decide
    | apply Prod.Lex.left
      try simp only [LexicalTerm.weight]
      omega

/-- Checking a wall list and deriving its rules preserve each written
guard and the entire checked line, in order. -/
theorem checkWalls_iff (host : LexicalHost) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope) {ambient : Ambient context}
    (form : Derivation _ ambient) (walls : LexicalWalls count scope.dimensionCount)
    (result : WallReadings scope form) :
    checkWallsWithDeclarations host scope declarations form walls = some result ↔
      ChecksWalls host scope declarations form walls result := by
  cases source : walls with
  | empty =>
    rw [checkWallsWithDeclarations, Option.some.injEq]
    exact ⟨fun h => h ▸ .empty declarations form, fun proof => by cases proof; rfl⟩
  | extend guard line rest =>
    let face := (WrittenFace.ofScoped scope guard).interpret
    let localScope := Telescope.dimension (Telescope.face scope face.face)
    let localDecls := (declarations.faceExtension face.face).dimensionExtension
    let goal : TypeReading _ := ⟨⟨_, .pull form face.includeInterval⟩, none⟩
    rw [checkWallsWithDeclarations]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    constructor
    · rintro ⟨checked, lineRead, tail, tailRead, rfl⟩
      exact .extend ((check_iff host localScope localDecls line goal checked).mp lineRead)
        ((checkWalls_iff host scope declarations form rest tail).mp tailRead)
    · intro proof
      cases proof with
      | extend lineRead tailRead =>
        exact ⟨_, (check_iff host localScope localDecls line goal _).mpr lineRead, _,
          (checkWalls_iff host scope declarations form rest _).mpr tailRead, rfl⟩
termination_by (walls.weight, 0)
decreasing_by
  all_goals simp_wf
  all_goals try rw [source]
  all_goals apply Prod.Lex.left
  all_goals try simp only [LexicalWalls.weight]
  all_goals omega

end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
