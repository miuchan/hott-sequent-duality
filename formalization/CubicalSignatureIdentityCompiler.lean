import CubicalSmallDisplayedPaths

namespace NatCubical.Glue.Sections.SignatureIdentityCompiler

open BasedIdentity
open BoundSides (CubeSub)

universe u

abbrev Context := Presheaf.{u+1}

/-- A decoded source point is a typed section. A universe source point
    is a code, so its based context uses paths of actual codes. -/
inductive Binder (Γ : Context.{u}) : Type (u+2) where
  | members (code : Map Γ russellUniverse.{u})
      (start : Map Γ (Russell.decodeFibrant code).family.total)
      (over : ∀ {d} (parameter : Γ.At d), (start.apply parameter).1 = parameter)
  | codes (start : Map Γ russellUniverse.{u})

namespace Binder

variable {Γ : Context.{u}}

def pointed : Binder Γ → PointedFamily.{u+1,u+1} Γ
  | .members code start over => PointedFamily.forMembers code start over
  | .codes start => PointedFamily.forCodes start

abbrev scope (binder : Binder Γ) : Context.{u} := binder.pointed.based

def forget (binder : Binder Γ) : Map binder.scope Γ :=
  ⟨fun value => value.parameter, fun _ _ => rfl⟩

def endpoint (binder : Binder Γ) : Map binder.scope binder.pointed.total :=
  binder.pointed.endpointMap

def refl (binder : Binder Γ) : Map Γ binder.scope :=
  binder.pointed.reflexivity

theorem refl_over (binder : Binder Γ) (parameter : Γ.At d) :
    binder.forget.apply (binder.refl.apply parameter) = parameter := rfl

theorem endpoint_over (binder : Binder Γ) (input : binder.scope.At d) :
    binder.pointed.over.apply (binder.endpoint.apply input) = binder.forget.apply input :=
  input.endpoint_at

theorem refl_endpoint (binder : Binder Γ) (parameter : Γ.At d) :
    binder.endpoint.apply (binder.refl.apply parameter) = binder.pointed.point.apply parameter :=
  restrict_weaken_close binder.pointed.total _ true

/-- An ordinary relative identity type has both ends prescribed, in
    contrast with the binder scope where the second end is variable. -/
def identityLine (binder : Binder Γ) (finish : Map Γ binder.pointed.total)
    (atFinish : ∀ {d} (parameter : Γ.At d), binder.pointed.over.apply (finish.apply parameter) = parameter) :
    PathLine Γ binder.pointed.over :=
  PathLine.homogeneous (fun side => if side then finish else binder.pointed.point) (by
    intro d side parameter
    cases side
    · exact binder.pointed.atPoint parameter
    · exact atFinish parameter)

def identityArgument (binder : Binder Γ) (finish : Map Γ binder.pointed.total)
    (atFinish : ∀ {d} (parameter : Γ.At d), binder.pointed.over.apply (finish.apply parameter) = parameter) :
    Map (binder.identityLine finish atFinish).displayed.total binder.scope where
  apply input :=
    { parameter := input.1
      path := input.2.value
      along := input.2.atLine
      starts := input.2.endpoint false }
  natural _ _ := PointedFamily.Based.equal rfl rfl

/-- Reflexivity inhabits the ordinary two-endpoint path type as well
    as the bound path context. Its line is the weakened point. -/
def identityReflexivity (binder : Binder Γ) :
    Map Γ (binder.identityLine binder.pointed.point binder.pointed.atPoint).displayed.total where
  apply parameter :=
    let value := binder.refl.apply parameter
    ⟨parameter, ⟨value.path, value.along, fun upper => by
      cases upper
      · exact value.starts
      · exact binder.refl_endpoint parameter⟩⟩
  natural parameter sub :=
    Sigma.ext rfl (PathLine.Member.heq_value rfl
      (congrArg PointedFamily.Based.path (binder.refl.natural parameter sub)))

end Binder

/-- A body typed in the endpoint-and-identity telescope and a method
    typed at the simultaneous substitution of the point and reflexivity. -/
structure MotiveJudgement {Γ : Context.{u}} (binder : Binder Γ) where
  code : Map binder.scope russellUniverse.{u}
  method : Map Γ (Russell.decodeFibrant code).family.total
  method_at : ∀ {d} (parameter : Γ.At d), (method.apply parameter).1 = binder.refl.apply parameter

namespace MotiveJudgement

variable {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)

abbrev family := (Russell.decodeFibrant motive.code)

def decoded : CodedMotive binder.pointed :=
  ⟨motive.code, motive.method, motive.method_at⟩

/-- The syntactic motive type at any simultaneous substitution for
    the two bound variables is the name obtained by composition. -/
def atArguments (arguments : Map Γ binder.scope) : Map Γ russellUniverse.{u} :=
  arguments.thenMap motive.code

theorem methodType_at (parameter : Γ.At d) :
    motive.code.apply (motive.method.apply parameter).1 =
      (motive.atArguments binder.refl).apply parameter :=
  congrArg motive.code.apply (motive.method_at parameter)

/-- Install the recursively compiled motive code and term. The certificate
    identifies their types with the annotated source judgement. -/
def rebuild (compiledCode : Map binder.scope russellUniverse.{u}) (sameCode : compiledCode = motive.code)
    (compiledMethod : Map Γ motive.family.family.total) (sameMethod : compiledMethod = motive.method) :
    MotiveJudgement binder where
  code := compiledCode
  method := cast (congrArg (fun name => Map Γ (Russell.decodeFibrant name).family.total) sameCode.symm) compiledMethod
  method_at := by
    subst compiledCode
    subst compiledMethod
    exact motive.method_at

theorem rebuild_eq (compiledCode : Map binder.scope russellUniverse.{u}) (sameCode : compiledCode = motive.code)
    (compiledMethod : Map Γ motive.family.family.total) (sameMethod : compiledMethod = motive.method) :
    motive.rebuild compiledCode sameCode compiledMethod sameMethod = motive := by
  subst compiledCode
  subst compiledMethod
  cases motive
  rfl

end MotiveJudgement

/-- The two arguments to the eliminator are the endpoint and a
    same-context path whose actual upper end is that endpoint. -/
structure Arguments {Γ : Context.{u}} (binder : Binder Γ) where
  endpoint : Map Γ binder.pointed.total
  identity : Map Γ binder.scope
  parameter_at : ∀ {d} (parameter : Γ.At d), binder.forget.apply (identity.apply parameter) = parameter
  endpoint_at : ∀ {d} (parameter : Γ.At d), binder.endpoint.apply (identity.apply parameter) = endpoint.apply parameter

namespace Arguments

variable {Γ : Context.{u}} {binder : Binder Γ}

def reflexivity (binder : Binder Γ) : Arguments binder where
  endpoint := binder.pointed.point
  identity := binder.refl
  parameter_at := binder.refl_over
  endpoint_at := binder.refl_endpoint

/-- Both compiled operands populate the simultaneous endpoint and proof
    substitution. Their original scope equations supply its certificate. -/
def rebuild (arguments : Arguments binder) (reached : Map Γ binder.pointed.total) (reached_eq : reached = arguments.endpoint)
    (proof : Map Γ binder.scope) (proof_eq : proof = arguments.identity) : Arguments binder where
  endpoint := reached
  identity := proof
  parameter_at := by subst proof; exact arguments.parameter_at
  endpoint_at := by subst proof; subst reached; exact arguments.endpoint_at

theorem rebuild_eq (arguments : Arguments binder) (reached : Map Γ binder.pointed.total) (reached_eq : reached = arguments.endpoint)
    (proof : Map Γ binder.scope) (proof_eq : proof = arguments.identity) :
    arguments.rebuild reached reached_eq proof proof_eq = arguments := by
  subst proof
  subst reached
  cases arguments
  rfl

def ofPath (binder : Binder Γ) (finish : Map Γ binder.pointed.total)
    (atFinish : ∀ {d} (parameter : Γ.At d), binder.pointed.over.apply (finish.apply parameter) = parameter)
    (proof : Map Γ (binder.identityLine finish atFinish).displayed.total)
    (proof_at : ∀ {d} (parameter : Γ.At d), (proof.apply parameter).1 = parameter) : Arguments binder where
  endpoint := finish
  identity := proof.thenMap (binder.identityArgument finish atFinish)
  parameter_at := proof_at
  endpoint_at := fun parameter => ((proof.apply parameter).2.endpoint true).trans
    (congrArg finish.apply (proof_at parameter))

end Arguments

/-- Ordinary identity formation for two elements of a named small
    Russell type in one context. -/
structure MemberIdentity (Γ : Context.{u}) where
  type : Map Γ russellUniverse.{u}
  first : Map Γ (Russell.decodeFibrant type).family.total
  next : Map Γ (Russell.decodeFibrant type).family.total
  first_at : ∀ {d} (parameter : Γ.At d), (first.apply parameter).1 = parameter
  next_at : ∀ {d} (parameter : Γ.At d), (next.apply parameter).1 = parameter

namespace MemberIdentity

variable {Γ : Context.{u}} (meaning : MemberIdentity Γ)

abbrev ambient := Russell.decodeFibrant meaning.type

def binder : Binder Γ := .members meaning.type meaning.first meaning.first_at

abbrev line : PathLine Γ meaning.ambient.family.projection :=
  meaning.binder.identityLine meaning.next meaning.next_at

abbrev family : Fibrant.{u+1,u} Γ := SmallDisplayedPaths.fibrant meaning.ambient meaning.line

def code : Map Γ russellUniverse.{u} := meaning.family.classify

theorem code_decodes : Russell.decodeFibrant meaning.code = meaning.family :=
  SmallDisplayedPaths.decode_code _ _

/-- A typed proof in the small identity type supplies both bound
    arguments, including the endpoint of its actual path. -/
def arguments (proof : Map Γ meaning.family.family.total)
    (proof_at : ∀ {d} (parameter : Γ.At d), (proof.apply parameter).1 = parameter) :
    Arguments meaning.binder :=
  Arguments.ofPath meaning.binder meaning.next meaning.next_at
    (proof.thenMap (SmallDisplayedPaths.encodeMap meaning.ambient meaning.line)) proof_at

def reflexive (type : Map Γ russellUniverse.{u}) (point : Map Γ (Russell.decodeFibrant type).family.total)
    (atPoint : ∀ {d} (parameter : Γ.At d), (point.apply parameter).1 = parameter) : MemberIdentity Γ :=
  ⟨type, point, point, atPoint, atPoint⟩

def refl (type : Map Γ russellUniverse.{u}) (point : Map Γ (Russell.decodeFibrant type).family.total)
    (atPoint : ∀ {d} (parameter : Γ.At d), (point.apply parameter).1 = parameter) :
    Map Γ (reflexive type point atPoint).family.family.total :=
  (reflexive type point atPoint).binder.identityReflexivity.thenMap
    (SmallDisplayedPaths.decodeMap (reflexive type point atPoint).ambient (reflexive type point atPoint).line)

end MemberIdentity

/-- Equality of universe codes has a large path type. Its proof is a
    path of actual codes over the two interpreted endpoints. -/
structure CodeIdentity (Γ : Context.{u}) where
  first : Map Γ russellUniverse.{u}
  next : Map Γ russellUniverse.{u}

namespace CodeIdentity

variable {Γ : Context.{u}} (meaning : CodeIdentity Γ)

def binder : Binder Γ := .codes meaning.first

def endpoint : Map Γ meaning.binder.pointed.total := (PointedFamily.forCodes meaning.next).point

abbrev line : PathLine Γ meaning.binder.pointed.over :=
  meaning.binder.identityLine meaning.endpoint (fun _ => rfl)

abbrev family : Displayed.{u+1,u+1} Γ := meaning.line.displayed

def arguments (proof : Map Γ meaning.family.total)
    (proof_at : ∀ {d} (parameter : Γ.At d), (proof.apply parameter).1 = parameter) :
    Arguments meaning.binder :=
  Arguments.ofPath meaning.binder meaning.endpoint (fun _ => rfl) proof proof_at

def reflexive (code : Map Γ russellUniverse.{u}) : CodeIdentity Γ := ⟨code, code⟩

def refl (code : Map Γ russellUniverse.{u}) : Map Γ (reflexive code).family.total :=
  (reflexive code).binder.identityReflexivity

end CodeIdentity

namespace MotiveJudgement

variable {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)

def elimination (arguments : Arguments binder) : Map Γ motive.family.family.total :=
  arguments.identity.thenMap motive.decoded.motive.eliminateMap

theorem elimination_at (arguments : Arguments binder) (parameter : Γ.At d) :
    (motive.elimination arguments |>.apply parameter).1 = arguments.identity.apply parameter :=
  motive.decoded.motive.eliminate_at (arguments.identity.apply parameter)

abbrev largeBetaType : Displayed.{u+1,u+1} Γ :=
  motive.decoded.motive.betaLine.displayed

private def largeComputation : Map Γ motive.largeBetaType.total where
  apply parameter := ⟨parameter, motive.decoded.beta parameter⟩
  natural parameter sub := Sigma.ext rfl (heq_of_eq (motive.decoded.beta_natural parameter sub))

abbrev betaFamily : Fibrant.{u+1,u} Γ :=
  SmallDisplayedPaths.fibrant motive.family motive.decoded.motive.betaLine

def betaCode : Map Γ russellUniverse.{u} := motive.betaFamily.classify

theorem betaCode_decodes : Russell.decodeFibrant motive.betaCode = motive.betaFamily :=
  SmallDisplayedPaths.decode_code _ _

/-- The compiled beta term actually inhabits a small Russell identity
    display over the original context. -/
def computation : Map Γ motive.betaFamily.family.total :=
  motive.largeComputation.thenMap (SmallDisplayedPaths.decodeMap motive.family motive.decoded.motive.betaLine)

theorem computation_at (parameter : Γ.At d) : (motive.computation.apply parameter).1 = parameter := rfl

def betaLineValue (value : motive.betaFamily.family.total.At d) : motive.family.family.total.At (d+1) :=
  ((SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine).apply value).2.value

theorem computation_line (parameter : Γ.At d) :
    motive.betaLineValue (motive.computation.apply parameter) = motive.decoded.motive.beta parameter :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (motive.decoded.beta parameter))

theorem computation_ends (parameter : Γ.At d) :
    motive.family.family.total.restrict (motive.betaLineValue (motive.computation.apply parameter)) (CubeSub.close false) =
      (motive.elimination (Arguments.reflexivity binder)).apply parameter ∧
    motive.family.family.total.restrict (motive.betaLineValue (motive.computation.apply parameter)) (CubeSub.close true) =
      motive.method.apply parameter := by
  rw [motive.computation_line]
  exact ⟨motive.decoded.motive.beta_lower parameter, motive.decoded.motive.beta_upper parameter⟩

def eliminationHead {compiled : MotiveJudgement binder} (same : compiled = motive) :
    Map binder.scope motive.family.family.total :=
  same ▸ compiled.decoded.motive.eliminateMap

theorem eliminationHead_eq {compiled : MotiveJudgement binder} (same : compiled = motive) :
    motive.eliminationHead same = motive.decoded.motive.eliminateMap := by
  subst compiled
  rfl

def computationHead {compiled : MotiveJudgement binder} (same : compiled = motive) :
    Map Γ motive.betaFamily.family.total :=
  same ▸ compiled.computation

theorem computationHead_eq {compiled : MotiveJudgement binder} (same : compiled = motive) :
    motive.computationHead same = motive.computation := by
  subst compiled
  rfl

end MotiveJudgement

/-- The annotation of a raw expression is its contextual name. The
    annotation types determine all scope changes, while elimination and its
    computation are distinct source nodes. Each premise can be a nested term. -/
inductive Expr : ∀ {Γ A : Context.{u}}, Map Γ A → Type (u+2) where
  | named {Γ A : Context.{u}} (value : Map Γ A) : Expr value
  | substitute {Γ Δ A : Context.{u}} {value : Map Γ A} {change : Map Δ Γ} :
      Expr value → Expr change → Expr (change.thenMap value)
  | reflexivity {Γ : Context.{u}} (binder : Binder Γ) : Expr binder.refl
  | eliminate {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
      (arguments : Arguments binder) : Expr motive.code → Expr motive.method →
      Expr arguments.endpoint → Expr arguments.identity → Expr (motive.elimination arguments)
  | computationType {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder) :
      Expr motive.code → Expr motive.method → Expr motive.betaCode
  | computation {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder) :
      Expr motive.code → Expr motive.method → Expr motive.computation

/-- The target retains the explicit substitution as a cut.
    Its heads act on the actual presheaves at the typed interfaces. -/
inductive Program : Context.{u} → Context.{u} → Type (u+2) where
  | read {Γ A} : Map Γ A → Program Γ A
  | cut {Γ Δ A} : Program Δ A → Program Γ Δ → Program Γ A

namespace Program

def execute : ∀ {Γ A : Context.{u}}, Program Γ A → Map Γ A
  | _, _, .read value => value
  | _, _, .cut body incoming => incoming.execute.thenMap body.execute

end Program

structure Compilation {Γ A : Context.{u}} (expected : Map Γ A) where
  code : Program Γ A
  exactName : code.execute = expected

namespace Expr

/-- Instantiate the member-J rule using a recursively compiled proof
    of the formed small identity type. -/
def memberJ {Γ : Context.{u}} (identity : MemberIdentity Γ)
    (motive : MotiveJudgement identity.binder)
    {proof : Map Γ identity.family.family.total}
    (proof_at : ∀ {d} (parameter : Γ.At d), (proof.apply parameter).1 = parameter)
    (body : Expr motive.code) (method : Expr motive.method) (endpoint : Expr identity.next)
    (equality : Expr proof) :
    Expr (motive.elimination (identity.arguments proof proof_at)) :=
  .eliminate motive (identity.arguments proof proof_at) body method endpoint
    (.substitute (.named (identity.binder.identityArgument identity.next identity.next_at))
      (.substitute (.named (SmallDisplayedPaths.encodeMap identity.ambient identity.line)) equality))

/-- Instantiate the code-J rule using a recursively compiled proof of
    the (large) universe identity type. -/
def codeJ {Γ : Context.{u}} (identity : CodeIdentity Γ) (motive : MotiveJudgement identity.binder)
    {proof : Map Γ identity.family.total}
    (proof_at : ∀ {d} (parameter : Γ.At d), (proof.apply parameter).1 = parameter)
    (body : Expr motive.code) (method : Expr motive.method) (endpoint : Expr identity.endpoint)
    (equality : Expr proof) :
    Expr (motive.elimination (identity.arguments proof proof_at)) :=
  .eliminate motive (identity.arguments proof proof_at) body method endpoint
    (.substitute (.named (identity.binder.identityArgument identity.endpoint (fun _ => rfl))) equality)

private theorem thenMap_congr {Γ Δ A : Context.{u}} {f f' : Map Γ Δ} {g g' : Map Δ A}
    (input : f = f') (output : g = g') : f.thenMap g = f'.thenMap g' := by
  cases input
  cases output
  rfl

/-- Recursively compile source premises. The head is built from the
    compiled code and the compiled method. The compiled path is the
    principal argument of an explicit cut. -/
def compile : ∀ {Γ A : Context.{u}} {value : Map Γ A}, Expr value → Compilation value
  | _, _, _, .named value => ⟨.read value, rfl⟩
  | _, _, _, .substitute body change =>
    let next := body.compile
    let previous := change.compile
    ⟨.cut next.code previous.code, thenMap_congr previous.exactName next.exactName⟩
  | _, _, _, .reflexivity binder => ⟨.read binder.refl, rfl⟩
  | _, _, _, .eliminate motive arguments body method endpoint identity =>
    let body := body.compile
    let method := method.compile
    let endpoint := endpoint.compile
    let identity := identity.compile
    let rebuilt := motive.rebuild_eq body.code.execute body.exactName method.code.execute method.exactName
    let instantiated := arguments.rebuild_eq endpoint.code.execute endpoint.exactName identity.code.execute identity.exactName
    let head := motive.eliminationHead rebuilt
    ⟨.cut (.read head) identity.code,
      thenMap_congr (congrArg Arguments.identity instantiated) (motive.eliminationHead_eq rebuilt)⟩
  | _, _, _, .computationType motive body method =>
    let body := body.compile
    let method := method.compile
    let actual := motive.rebuild body.code.execute body.exactName method.code.execute method.exactName
    let rebuilt := motive.rebuild_eq body.code.execute body.exactName method.code.execute method.exactName
    ⟨.read actual.betaCode, congrArg MotiveJudgement.betaCode rebuilt⟩
  | _, _, _, .computation motive body method =>
    let body := body.compile
    let method := method.compile
    let rebuilt := motive.rebuild_eq body.code.execute body.exactName method.code.execute method.exactName
    ⟨.read (motive.computationHead rebuilt), motive.computationHead_eq rebuilt⟩

theorem compile_substitute {Γ Δ A : Context.{u}} {value : Map Γ A} {change : Map Δ Γ}
    (term : Expr value) (entries : Expr change) :
    (Expr.substitute term entries).compile.code = .cut term.compile.code entries.compile.code :=
  rfl

theorem execute_substitute {Γ Δ A : Context.{u}} {value : Map Γ A} {change : Map Δ Γ}
    (term : Expr value) (entries : Expr change) :
    (Expr.substitute term entries).compile.code.execute = entries.compile.code.execute.thenMap term.compile.code.execute :=
  rfl

theorem execute_natural {Γ A : Context.{u}} {value : Map Γ A} (term : Expr value)
    (parameter : Γ.At d) (sub : CubeSub d e) :
    A.restrict (term.compile.code.execute.apply parameter) sub =
      term.compile.code.execute.apply (Γ.restrict parameter sub) :=
  term.compile.code.execute.natural parameter sub

/-- The decoded type at the endpoint/identity substitution is
    literally the pulled-back chosen family of the well-typed motive. -/
theorem result_type {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
    (arguments : Arguments binder) :
    motive.family.reindex arguments.identity = Russell.decodeFibrant (motive.atArguments arguments.identity) :=
  motive.decoded.decode_substitute arguments.identity

theorem execute_eliminate_at {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
    (arguments : Arguments binder) (term : Expr (motive.elimination arguments)) (parameter : Γ.At d) :
    (term.compile.code.execute.apply parameter).1 = arguments.identity.apply parameter :=
  (congrArg (fun (name : Map Γ motive.family.family.total) => (name.apply parameter).1) term.compile.exactName).trans
    (motive.elimination_at arguments parameter)

theorem execute_beta_ends {Γ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)
    (term : Expr motive.computation) (parameter : Γ.At d) :
    motive.family.family.total.restrict (motive.betaLineValue (term.compile.code.execute.apply parameter)) (CubeSub.close false) =
      (motive.elimination (Arguments.reflexivity binder)).apply parameter ∧
    motive.family.family.total.restrict (motive.betaLineValue (term.compile.code.execute.apply parameter)) (CubeSub.close true) =
      motive.method.apply parameter :=
  term.compile.exactName.symm ▸ motive.computation_ends parameter

/-- The compiled result is a natural term in the exact substituted
    Russell family, obtained by the canonical lift of its evaluated name. -/
def execute_eliminate_section {Γ : Context.{u}} {binder : Binder Γ}
    (motive : MotiveJudgement binder) (arguments : Arguments binder)
    (term : Expr (motive.elimination arguments)) :
    Map Γ (motive.family.reindex arguments.identity).family.total :=
  let familyMap := motive.family.family.reindexFamilyMap arguments.identity
  let lift := motive.family.family.reindexLift arguments.identity
  let output := term.compile.code.execute
  let atParameter := fun {d} (parameter : Γ.At d) =>
    lift.lift parameter (output.apply parameter) (execute_eliminate_at motive arguments term parameter)
  have projection {d : Nat} (parameter : Γ.At d) :
      (motive.family.family.reindex arguments.identity).projection.apply (atParameter parameter) = parameter :=
    lift.lift_parameter _ _ _
  have reads {d : Nat} (parameter : Γ.At d) : familyMap.value.apply (atParameter parameter) = output.apply parameter :=
    lift.lift_value _ _ _
  { apply := atParameter
    natural := by
      intro d e parameter sub
      apply lift.ext
      · exact (((motive.family.family.reindex arguments.identity).projection.natural (atParameter parameter) sub).symm.trans
          (congrArg (fun value => Γ.restrict value sub) (projection parameter))).trans
          (projection (Γ.restrict parameter sub)).symm
      · exact ((familyMap.value.natural (atParameter parameter) sub).symm.trans
          (congrArg (fun value => motive.family.family.total.restrict value sub) (reads parameter))).trans
          ((output.natural parameter sub).trans (reads (Γ.restrict parameter sub)).symm) }

end Expr

end NatCubical.Glue.Sections.SignatureIdentityCompiler
