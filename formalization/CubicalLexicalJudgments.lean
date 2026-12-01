import CubicalLexicalElaboration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (Ambient BoundaryMatches Endpoints endpointSite formPath pathType)
open ExpectedType (PiView SigmaView StandardPathHead GlueHead)

section

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

/-- The visible formation is used directly, or the checker restores the
literal goal along the comparison of its rebuilt formation. -/
inductive IntroductionSite (goal : ExpectedType context) : ExpectedType context → Type 1
  | direct : IntroductionSite goal goal
  | rebuilt : IntroductionSite goal ⟨goal.rebuilt.type, goal.rebuilt.form⟩

def IntroductionSite.finish {goal source : ExpectedType context}
    (site : IntroductionSite goal source) (result : SurfaceAt scope source.form) : SurfaceAt scope goal.form :=
  match site with
  | .direct => result
  | .rebuilt => goal.rebuilt.restore result

structure Introduction (Head : ExpectedType context → Type 1) (goal : ExpectedType context) where
  source : ExpectedType context
  site : IntroductionSite goal source
  head : Head source

abbrev PiHead (goal : ExpectedType context) := PiView goal.form
abbrev SigmaHead (goal : ExpectedType context) := SigmaView goal.form

def choosePi (goal : ExpectedType context) : Option (Introduction PiHead goal) :=
  goal.selectPi.map fun
    | .direct head => ⟨goal, .direct, head⟩
    | .rebuilt head => ⟨_, .rebuilt, head⟩

def chooseSigma (goal : ExpectedType context) : Option (Introduction SigmaHead goal) :=
  goal.selectSigma.map fun
    | .direct head => ⟨goal, .direct, head⟩
    | .rebuilt head => ⟨_, .rebuilt, head⟩

def choosePath (host : LexicalHost) (goal : TypeReading context) :
    Option (Introduction StandardPathHead goal.expected) :=
  match goal.canonicalPath with
  | some head => some ⟨goal.expected, .direct, head⟩
  | none =>
    match host.pathHead goal.expected with
    | some head => some ⟨goal.expected, .direct, head⟩
    | none => (host.pathHead ⟨goal.expected.rebuilt.type, goal.expected.rebuilt.form⟩).map
      fun head => ⟨_, .rebuilt, head⟩

def chooseGlue (goal : ExpectedType context) : Option (Introduction GlueHead goal) :=
  match goal.visibleGlue with
  | some head => some ⟨goal, .direct, head⟩
  | none => (ExpectedType.visibleGlue ⟨goal.rebuilt.type, goal.rebuilt.form⟩).map
    fun head => ⟨_, .rebuilt, head⟩

def formedPath {ambient : Ambient context} (form : Derivation _ ambient)
    (lower : SurfaceAt scope (.pull form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull form (endpointSite context true))) : TypeReading context :=
  let ends : Endpoints ambient := fun
    | false => lower.member
    | true => upper.member
  ⟨⟨pathType ends, formPath form ends⟩, some (.formed form ends)⟩

def extendWalls {ambient : Ambient context} {form : Derivation _ ambient} (written : WrittenFace scope)
    (checked : SurfaceAt (.dimension (.face scope written.interpret.face)) (.pull form written.interpret.includeInterval))
    (tail : WallReadings scope form) : WallReadings scope form :=
  ⟨tail.arity + 1, Fin.cases written tail.guards, Fin.cases checked tail.checked⟩

end

mutual
  /-- Formation at the actual scoped telescope. Binder and endpoint
  premises are also source judgments. -/
  inductive Forms (host : LexicalHost) : {context : Presheaf.{0}} → {count : Nat} →
      (scope : Telescope context count) → VariableDeclarations scope →
      LexicalType count scope.dimensionCount → TypeReading context → Prop
    | name {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {label : Nat} {expected : ExpectedType context}
        (declared : host.typeName scope label = some expected) :
        Forms host scope declarations (.name label) ⟨expected, none⟩
    | pi {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {domain codomain} {head tail}
        (first : Forms host scope declarations domain head)
        (second : Forms host (.term scope head.expected.type)
          (declarations.termExtension head.expected.form) codomain tail) :
        Forms host scope declarations (.pi domain codomain)
          ⟨⟨head.expected.type.pi tail.expected.type, .pi head.expected.form tail.expected.form⟩, none⟩
    | sigma {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {domain codomain} {head tail}
        (first : Forms host scope declarations domain head)
        (second : Forms host (.term scope head.expected.type)
          (declarations.termExtension head.expected.form) codomain tail) :
        Forms host scope declarations (.sigma domain codomain)
          ⟨⟨head.expected.type.sigma tail.expected.type, .sigma head.expected.form tail.expected.form⟩, none⟩
    | path {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {family lower upper} {opened}
        {low : SurfaceAt scope (.pull opened.expected.form (endpointSite context false))}
        {high : SurfaceAt scope (.pull opened.expected.form (endpointSite context true))}
        (line : Forms host (.dimension scope) declarations.dimensionExtension family opened)
        (lowerEndpoint : Checks host scope declarations lower
          ⟨⟨_, .pull opened.expected.form (endpointSite context false)⟩, none⟩ low)
        (upperEndpoint : Checks host scope declarations upper
          ⟨⟨_, .pull opened.expected.form (endpointSite context true)⟩, none⟩ high) :
        Forms host scope declarations (.path family lower upper) (formedPath opened.expected.form low high)

  inductive Synthesizes (host : LexicalHost) : {context : Presheaf.{0}} → {count : Nat} →
      (scope : Telescope context count) → VariableDeclarations scope →
      LexicalTerm count scope.dimensionCount → SurfaceReading scope → Prop
    | name {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {label : Nat} {reading : SurfaceReading scope}
        (declared : host.termName scope label = some reading) :
        Synthesizes host scope declarations (.name label) reading
    | variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        (declarations : VariableDeclarations scope) (index : Fin count) :
        Synthesizes host scope declarations (.variable index) (declarations.readVariable index)
    | apply {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {function argument} {fn : SurfaceReading scope}
        {head : SurfaceReading.ProductHead scope} {arg : SurfaceAt scope head.head}
        (principal : Synthesizes host scope declarations function fn) (selected : fn.productHead = some head)
        (operand : Checks host scope declarations argument ⟨⟨head.domain, head.head⟩, none⟩ arg) :
        Synthesizes host scope declarations (.apply function argument) (head.applyExact arg.term)
    | first {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {operand} {reading result : SurfaceReading scope}
        (principal : Synthesizes host scope declarations operand reading) (projected : reading.first = some result) :
        Synthesizes host scope declarations (.first operand) result
    | second {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {operand} {reading result : SurfaceReading scope}
        (principal : Synthesizes host scope declarations operand reading) (projected : reading.second = some result) :
        Synthesizes host scope declarations (.second operand) result
    | pathApply {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {operand position} {reading result : SurfaceReading scope}
        (principal : Synthesizes host scope declarations operand reading)
        (projected : reading.pathApplyScoped position = some result) :
        Synthesizes host scope declarations (.pathApply operand position) result
    | unglue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {operand} {reading result : SurfaceReading scope}
        (principal : Synthesizes host scope declarations operand reading) (projected : reading.unglue = some result) :
        Synthesizes host scope declarations (.unglue operand) result
    | annotate {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {type operand} {expected : TypeReading context}
        {checked : SurfaceAt scope expected.expected.form}
        (formed : Forms host scope declarations type expected)
        (checkedAt : Checks host scope declarations operand expected checked) :
        Synthesizes host scope declarations (.annotate type operand) (.ofDecorated checked.term)
    | compose {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {family cap walls} {ambient : TypeReading _}
        {lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
        {sides : WallReadings scope ambient.expected.form}
        {boundary : DependentKan.BoundaryCheck (fun i => (sides.guards i).interpret) ambient.expected.type}
        (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
        (capAt : Checks host scope declarations cap
          ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ lower)
        (wallsAt : ChecksWalls host scope declarations ambient.expected.form walls sides)
        (test : host.kanBoundary (fun i => (sides.guards i).interpret) ambient.expected.type = some boundary)
        (fits : DependentKan.Valid (fun i => (sides.guards i).interpret) lower.member (fun i => (sides.checked i).member)) :
        Synthesizes host scope declarations (.compose family cap walls)
          (.ofDecorated (.compose (fun i => (sides.guards i).interpret) sides.guards rfl ambient.expected.form
            lower.term (fun i => (sides.checked i).term) fits))

  inductive Checks (host : LexicalHost) : {context : Presheaf.{0}} → {count : Nat} →
      (scope : Telescope context count) → VariableDeclarations scope →
      LexicalTerm count scope.dimensionCount → (goal : TypeReading context) → SurfaceAt scope goal.expected.form → Prop
    | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {body} {goal : TypeReading context}
        {domain : Small context} {range : Small domain.family.total}
        {head : Derivation context domain} {tail : Derivation domain.family.total range}
        {site : IntroductionSite goal.expected ⟨domain.pi range, .pi head tail⟩}
        {inside : SurfaceAt (.term scope domain) tail}
        (selected : choosePi goal.expected = some ⟨_, site, .formed head tail⟩)
        (checked : Checks host (.term scope domain) (declarations.termExtension head) body ⟨⟨_, tail⟩, none⟩ inside) :
        Checks host scope declarations (.lambda body) goal (site.finish (ExpectedType.lambdaResult head inside))
    | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {lhs rhs} {goal : TypeReading context}
        {domain : Small context} {range : Small domain.family.total}
        {head : Derivation context domain} {tail : Derivation domain.family.total range}
        {site : IntroductionSite goal.expected ⟨domain.sigma range, .sigma head tail⟩}
        {first : SurfaceAt scope head} {second : SurfaceAt scope (.pull tail first.member.member)}
        (selected : chooseSigma goal.expected = some ⟨_, site, .formed head tail⟩)
        (left : Checks host scope declarations lhs ⟨⟨_, head⟩, none⟩ first)
        (right : Checks host scope declarations rhs ⟨⟨_, .pull tail first.member.member⟩, none⟩ second) :
        Checks host scope declarations (.pair lhs rhs) goal (site.finish (ExpectedType.pairResult tail first second))
    | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {body} {goal : TypeReading context}
        {ambient : Ambient context} {form : Derivation _ ambient} {ends : Endpoints ambient}
        {site : IntroductionSite goal.expected ⟨pathType ends, formPath form ends⟩}
        {inside : SurfaceAt (.dimension scope) form} {boundary : DependentPaths.BoundaryCheck ambient}
        (selected : choosePath host goal = some ⟨_, site, .formed form ends⟩)
        (checked : Checks host (.dimension scope) declarations.dimensionExtension body ⟨⟨_, form⟩, none⟩ inside)
        (test : host.pathBoundary ambient = some boundary) (fits : BoundaryMatches inside.member ends) :
        Checks host scope declarations (.pathAbstract body) goal (site.finish (ExpectedType.introducePath form ends inside fits))
    | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {base part} {goal : TypeReading context}
        {formed : DependentGlue.Formation context} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
        {whole : SurfaceAt scope formed.base} {localPart : SurfaceAt (.face scope formed.input.face) formed.part}
        {boundary : DependentGlue.BoundaryCheck formed.input}
        (selected : chooseGlue goal.expected = some ⟨_, site, .formed formed⟩)
        (baseAt : Checks host scope declarations base ⟨⟨_, formed.base⟩, none⟩ whole)
        (partAt : Checks host (.face scope formed.input.face) (declarations.faceExtension formed.input.face)
          part ⟨⟨_, formed.part⟩, none⟩ localPart)
        (test : host.glueBoundary formed.input = some boundary)
        (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
        Checks host scope declarations (.glue base part) goal (site.finish (ExpectedType.introduceGlue formed whole localPart fits))
    | convert {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {term} {goal : TypeReading context} {reading : SurfaceReading scope}
        {iso : FibrantIso reading.type goal.expected.type}
        (inferred : Synthesizes host scope declarations term reading)
        (conversion : host.conversions.query reading.formation goal.expected.form = some iso) :
        Checks host scope declarations term goal ⟨convert iso reading.member, .convert goal.expected.form iso reading.term, rfl⟩

  inductive ChecksWalls (host : LexicalHost) : {context : Presheaf.{0}} → {count : Nat} →
      (scope : Telescope context count) → VariableDeclarations scope →
      {ambient : Ambient context} → (form : Derivation _ ambient) →
      LexicalWalls count scope.dimensionCount → WallReadings scope form → Prop
    | empty {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        (declarations : VariableDeclarations scope) {ambient : Ambient context} (form : Derivation _ ambient) :
        ChecksWalls host scope declarations form .empty ⟨0, fun i => i.elim0, fun i => i.elim0⟩
    | extend {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
        {declarations : VariableDeclarations scope} {ambient : Ambient context} {form : Derivation _ ambient}
        {guard line rest} {tail : WallReadings scope form}
        {checked : SurfaceAt (.dimension (.face scope (WrittenFace.ofScoped scope guard).interpret.face))
          (.pull form (WrittenFace.ofScoped scope guard).interpret.includeInterval)}
        (atFace : Checks host (.dimension (.face scope (WrittenFace.ofScoped scope guard).interpret.face))
          (declarations.faceExtension (WrittenFace.ofScoped scope guard).interpret.face).dimensionExtension line
          ⟨⟨_, .pull form (WrittenFace.ofScoped scope guard).interpret.includeInterval⟩, none⟩ checked)
        (remaining : ChecksWalls host scope declarations form rest tail) :
        ChecksWalls host scope declarations form (.extend guard line rest)
          (extendWalls (WrittenFace.ofScoped scope guard) checked tail)
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
