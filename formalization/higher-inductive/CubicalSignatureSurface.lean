import CubicalSignatureIdentityCompiler

namespace NatCubical.Glue.Sections.SignatureSurface

open SignatureIdentityCompiler
open BoundSides (CubeSub)

universe u

/-- A checked natural name together with its typed source derivation. -/
structure Term (Γ A : Context.{u}) where
  name : Map Γ A
  expr : Expr name

namespace Term

def named {Γ A : Context.{u}} (term : Map Γ A) : Term Γ A :=
  ⟨term, .named term⟩

def follow {Γ A B : Context.{u}} (term : Term Γ A) (map : Map A B) : Term Γ B :=
  ⟨term.name.thenMap map, .substitute (.named map) term.expr⟩

end Term

/-- A section of a chosen displayed Russell family. -/
structure SectionAt {Γ : Context.{u}} (family : Fibrant.{u+1,u} Γ) where
  term : Term Γ family.family.total
  atParameter : ∀ {d} (parameter : Γ.At d), (term.name.apply parameter).1 = parameter

abbrev MemberAt {Γ : Context.{u}} (type : Map Γ russellUniverse.{u}) :=
  SectionAt (Russell.decodeFibrant type)

structure LargePathAt {Γ : Context.{u}} (identity : CodeIdentity Γ) where
  term : Term Γ identity.family.total
  atParameter : ∀ {d} (parameter : Γ.At d), (term.name.apply parameter).1 = parameter

/-- The three possible conclusions of synthesis. Universe-code identity
    is large and is kept distinct from terms at a small code. -/
inductive Synthesized (Γ : Context.{u}) : Type (u+2) where
  | code (term : Term Γ russellUniverse.{u})
  | member (type : Map Γ russellUniverse.{u}) (term : MemberAt type)
  | codePath (identity : CodeIdentity Γ) (term : LargePathAt identity)

/-- Only host constants and conversion of named codes are delegated.
    The conversion predicate is the host judgement, independently of
    its decision procedure. Its evidence identifies actual named codes. -/
structure Host where
  lookup : ∀ Γ : Context.{u}, Nat → Option (Synthesized Γ)
  names : ∀ Γ : Context.{u}, Nat → Synthesized Γ → Prop
  lookup_exact : ∀ Γ symbol entry, lookup Γ symbol = some entry ↔ names Γ symbol entry
  converts : ∀ {Γ : Context.{u}}, Map Γ russellUniverse.{u} → Map Γ russellUniverse.{u} → Prop
  decide : ∀ {Γ} (left right : Map Γ russellUniverse.{u}), Decidable (converts left right)
  sound : ∀ {Γ} {left right : Map Γ russellUniverse.{u}}, converts left right → left = right

/-- The binder, type of the method and expected proof type are omitted
    from these source terms. They are inferred from the premises. -/
inductive Raw where
  | atom (symbol : Nat)
  | memberIdentity (first next : Raw)
  | refl (point : Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)

namespace Host

variable (host : Host.{u}) {Γ : Context.{u}}

structure RealizedConversion (left right : Map Γ russellUniverse.{u}) : Type (u+2) where
  equal : left = right

def conversion (left right : Map Γ russellUniverse.{u}) : Option (RealizedConversion left right) :=
  match host.decide left right with
  | .isTrue admitted => some ⟨host.sound admitted⟩
  | .isFalse _ => none

theorem conversion_exists (left right : Map Γ russellUniverse.{u}) :
    (∃ same, host.conversion left right = some same) ↔ host.converts left right := by
  unfold conversion
  cases host.decide left right with
  | isTrue admitted =>
    exact ⟨fun _ => admitted, fun _ => ⟨_, rfl⟩⟩
  | isFalse rejected =>
    constructor
    · rintro ⟨_, impossible⟩
      cases impossible
    · intro admitted
      exact (rejected admitted).elim

def member {actual expected : Map Γ russellUniverse.{u}} (reads : MemberAt actual) :
    Option (MemberAt expected) := do
  let same ← host.conversion actual expected
  return same.equal ▸ reads

theorem member_eq_some {actual expected : Map Γ russellUniverse.{u}}
    (input : MemberAt actual) (result : MemberAt expected) :
    host.member input = some result ↔
      ∃ h : host.converts actual expected, result = (host.sound h) ▸ input := by
  unfold member conversion
  cases decision : host.decide actual expected with
  | isTrue admitted =>
    change some ((host.sound admitted) ▸ input) = some result ↔ _
    exact ⟨fun same => ⟨admitted, (Option.some.inj same).symm⟩,
      fun ⟨_, same⟩ => congrArg some same.symm⟩
  | isFalse refused =>
    change none = some result ↔ _
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨proof, _⟩
      exact (refused proof).elim

theorem member_exists {actual expected : Map Γ russellUniverse.{u}} (input : MemberAt actual) :
    (∃ result : MemberAt expected, host.member input = some result) ↔ host.converts actual expected :=
  ⟨fun ⟨result, found⟩ => ((host.member_eq_some input result).mp found).choose,
    fun admitted => ⟨(host.sound admitted) ▸ input, (host.member_eq_some input _).mpr ⟨admitted, rfl⟩⟩⟩

end Host

namespace Binding

variable {Γ : Context.{u}}

/-- Construct the scope of the two motive binders from the actual
    synthesized point. A path of codes is never itself a point. -/
def fromPoint : Synthesized Γ → Option (Binder Γ)
  | .code point => some (.codes point.name)
  | .member type point => some (.members type point.term.name point.atParameter)
  | .codePath _ _ => none

def binderView (point : Synthesized Γ) : Option {binder : Binder Γ // fromPoint point = some binder} :=
  match point with
  | .code name => some ⟨.codes name.name, rfl⟩
  | .member type term => some ⟨.members type term.term.name term.atParameter, rfl⟩
  | .codePath _ _ => none

theorem binderView_found (point : Synthesized Γ) (binder : Binder Γ) (formed : fromPoint point = some binder) :
    binderView point = some ⟨binder, formed⟩ := by
  cases point with
  | code term =>
    have same : Binder.codes term.name = binder := Option.some.inj formed
    subst binder
    rfl
  | member type term =>
    have same : Binder.members type term.term.name term.atParameter = binder := Option.some.inj formed
    subst binder
    rfl
  | codePath _ _ => cases formed

private theorem decode_reindex {context : Context.{u}} (code : Map context russellUniverse.{u}) (map : Map Γ context) :
    (Russell.decodeFibrant code).reindex map = Russell.decodeFibrant (map.thenMap code) :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code map

/-- Check a method against the motive at the inferred reflexivity
    substitution and install the checked term in the actual motive. -/
def motive (host : Host.{u}) (binder : Binder Γ) (body : Term binder.scope russellUniverse.{u})
    (method : Synthesized Γ) :
    Option ((data : MotiveJudgement binder) × (Expr data.code × Expr data.method)) := do
  let expected := binder.refl.thenMap body.name
  let .member _ supplied := method | none
  let checked : MemberAt expected ← host.member supplied
  let echo := checked.term.follow
    (((Russell.decodeFibrant body.name).family.realizedMap binder.refl (congrArg Fibrant.family (decode_reindex body.name binder.refl))).value)
  let result : MotiveJudgement binder :=
    { code := body.name
      method := echo.name
      method_at := fun parameter =>
        ((((Russell.decodeFibrant body.name).family.realizedMap binder.refl
          (congrArg Fibrant.family (decode_reindex body.name binder.refl))).over (checked.term.name.apply parameter))).trans
          (congrArg binder.refl.apply (checked.atParameter parameter)) }
  return ⟨result, body.expr, echo.expr⟩

def memberMeaning {type : Map Γ russellUniverse.{u}} (first next : MemberAt type) : MemberIdentity Γ :=
  ⟨type, first.term.name, next.term.name, first.atParameter, next.atParameter⟩

def ordinaryIdentity (host : Host.{u}) (first next : Synthesized Γ) : Option (Term Γ russellUniverse.{u}) := do
  let .member _ first := first | none
  let .member _ next := next | none
  let next ← host.member next
  return Term.named (memberMeaning first next).code

private def transferSection {code : Map Γ russellUniverse.{u}} {type : Fibrant.{u+1,u} Γ}
    (agreement : Russell.decodeFibrant code = type) (term : SectionAt type) : MemberAt code :=
  cast (congrArg SectionAt agreement.symm) term

/-- The actual reflexivity terms are synthesized from the shape and
    decoded type of their operand. -/
def reflectReflexivity : Synthesized Γ → Option (Synthesized Γ)
  | .code start => some (.codePath (CodeIdentity.reflexive start.name) ⟨Term.named (CodeIdentity.refl start.name), fun _ => rfl⟩)
  | .member type start =>
    let meaning := MemberIdentity.reflexive type start.term.name start.atParameter
    let term := MemberIdentity.refl type start.term.name start.atParameter
    some (.member meaning.code (transferSection meaning.code_decodes ⟨Term.named term, fun _ => rfl⟩))
  | .codePath _ _ => none

private def readMemberFamily {code : Map Γ russellUniverse.{u}} {type : Fibrant.{u+1,u} Γ}
    (agreement : Russell.decodeFibrant code = type) (term : MemberAt code) : SectionAt type :=
  cast (congrArg SectionAt agreement) term

private def packageElimination {binder : Binder Γ} (motive : MotiveJudgement binder)
    (arguments : Arguments binder) (term : Expr (motive.elimination arguments)) :
    Synthesized Γ :=
  let typeCode := motive.atArguments arguments.identity
  let result := Expr.execute_eliminate_section motive arguments term
  .member typeCode (transferSection (Expr.result_type motive arguments).symm ⟨Term.named result, fun parameter =>
    (motive.family.family.reindexLift arguments.identity).lift_parameter parameter
      (term.compile.code.execute.apply parameter) (Expr.execute_eliminate_at motive arguments term parameter)⟩)

def applyMember (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (start : MemberAt type)
    (motive : MotiveJudgement (.members type start.term.name start.atParameter))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    Option (Synthesized Γ) := do
  let .member _ endpoint := endpoint | none
  let endpoint : MemberAt type ← host.member endpoint
  let identity := memberMeaning start endpoint
  let .member _ proof := proof | none
  let proof : MemberAt identity.code ← host.member proof
  let proof := readMemberFamily identity.code_decodes proof
  let args := identity.arguments proof.term.name proof.atParameter
  let term := Expr.memberJ identity motive proof.atParameter body method endpoint.term.expr proof.term.expr
  return packageElimination motive args term

private theorem codeIdentity_eq {first next : CodeIdentity Γ}
    (start : first.first = next.first) (finish : first.next = next.next) : first = next := by
  cases first
  cases next
  cases start
  cases finish
  rfl

def applyCode (host : Host.{u}) (start : Term Γ russellUniverse.{u})
    (motive : MotiveJudgement (.codes start.name)) (body : Expr motive.code) (method : Expr motive.method)
    (endpoint proof : Synthesized Γ) : Option (Synthesized Γ) := do
  let .code endpoint := endpoint | none
  let .codePath written proof := proof | none
  let meaning : CodeIdentity Γ := ⟨start.name, endpoint.name⟩
  let lower ← host.conversion written.first meaning.first
  let upper ← host.conversion written.next meaning.next
  let checked : LargePathAt meaning := (codeIdentity_eq lower.equal upper.equal) ▸ proof
  let args := meaning.arguments checked.term.name checked.atParameter
  let result := Expr.codeJ meaning motive checked.atParameter body method (.named meaning.endpoint) checked.term.expr
  return packageElimination motive args result

def eliminate (host : Host.{u}) (point : Synthesized Γ)
    (binder : Binder Γ) (formed : fromPoint point = some binder)
    (motive : MotiveJudgement binder) (body : Expr motive.code) (method : Expr motive.method)
    (endPoint proof : Synthesized Γ) : Option (Synthesized Γ) :=
  match point with
  | .code start => by
    have same : Binder.codes start.name = binder := Option.some.inj formed
    subst binder
    exact applyCode host start motive body method endPoint proof
  | .member type start => by
    have same : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
    subst binder
    exact applyMember host start motive body method endPoint proof
  | .codePath _ _ => by cases formed

def beta {binder : Binder Γ} (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) : Synthesized Γ :=
  let term := Expr.computation motive body method
  .member motive.betaCode (transferSection motive.betaCode_decodes
    ⟨⟨motive.computation, term⟩, motive.computation_at⟩)

private theorem bindSucceeds {A B : Type (u+2)} (first : Option A) (next : A → Option B) :
    (∃ output, first.bind next = some output) ↔
      ∃ input, first = some input ∧ ∃ output, next input = some output := by
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨output, input, selected, evaluated⟩
    exact ⟨input, selected, output, evaluated⟩
  · rintro ⟨input, selected, output, evaluated⟩
    exact ⟨output, input, selected, evaluated⟩

def FormationPremises (host : Host.{u}) : Synthesized Γ → Synthesized Γ → Prop
  | .member firstType _, .member nextType _ => host.converts nextType firstType
  | _, _ => False

theorem ordinaryIdentity_succeeds (host : Host.{u}) (first next : Synthesized Γ) :
    (∃ code, Binding.ordinaryIdentity host first next = some code) ↔ FormationPremises host first next := by
  cases first <;> cases next
  all_goals try simp [ordinaryIdentity, FormationPremises]
  case member.member firstType first nextType next =>
    change (∃ code, (host.member (expected := firstType) next).bind _ = some code) ↔ host.converts nextType firstType
    rw [bindSucceeds]
    constructor
    · rintro ⟨endPoint, checked, _⟩
      exact (host.member_exists next).mp ⟨endPoint, checked⟩
    · intro admitted
      obtain ⟨endPoint, checked⟩ := (host.member_exists next).mpr admitted
      exact ⟨endPoint, checked, _, rfl⟩

/-- A method check has no hidden fallback. The inferred motive must
    produce the host's admissible code at the reflexivity substitution. -/
def MethodPremise (host : Host.{u}) (binder : Binder Γ) (body : Term binder.scope russellUniverse.{u}) :
    Synthesized Γ → Prop
  | .member type _ => host.converts type (binder.refl.thenMap body.name)
  | _ => False

theorem motive_succeeds (host : Host.{u}) (binder : Binder Γ) (body : Term binder.scope russellUniverse.{u})
    (supplied : Synthesized Γ) :
    (∃ typed, motive host binder body supplied = some typed) ↔ MethodPremise host binder body supplied := by
  cases supplied with
  | code _ => simp [motive, MethodPremise]
  | codePath _ _ => simp [motive, MethodPremise]
  | member type method =>
    change (∃ typed, (host.member (expected := binder.refl.thenMap body.name) method).bind _ = some typed) ↔
      host.converts type (binder.refl.thenMap body.name)
    rw [bindSucceeds]
    constructor
    · rintro ⟨certified, found, _⟩
      exact (host.member_exists method).mp ⟨certified, found⟩
    · intro admitted
      obtain ⟨certified, found⟩ := (host.member_exists method).mpr admitted
      exact ⟨certified, found, _, rfl⟩

def MemberPremises (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (point : MemberAt type) :
    Synthesized Γ → Synthesized Γ → Prop
  | .member endType endpoint, .member proofType _ =>
      ∃ endFits : host.converts endType type,
        let endValue : MemberAt type := (host.sound endFits) ▸ endpoint
        host.converts proofType (memberMeaning point endValue).code
  | _, _ => False

theorem member_succeeds (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (point : MemberAt type)
    (motive : MotiveJudgement (.members type point.term.name point.atParameter))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (∃ typed, applyMember host point motive body method endpoint proof = some typed) ↔
      MemberPremises host point endpoint proof := by
  cases endpoint <;> cases proof
  all_goals try simp [applyMember, MemberPremises]
  case member.member endType endpoint proofType proof =>
    change (∃ typed, (host.member (expected := type) endpoint).bind _ = some typed) ↔ _
    rw [bindSucceeds]
    constructor
    · rintro ⟨chosenEnd, found, ran⟩
      obtain ⟨admitted, rfl⟩ := (host.member_eq_some endpoint chosenEnd).mp found
      refine ⟨admitted, ?_⟩
      obtain ⟨acceptedProof, read, _⟩ := (bindSucceeds _ _).mp ran
      exact (host.member_exists proof).mp ⟨acceptedProof, read⟩
    · rintro ⟨admitted, proofFits⟩
      let chosenEnd : MemberAt type := (host.sound admitted) ▸ endpoint
      refine ⟨chosenEnd, (host.member_eq_some endpoint _).mpr ⟨admitted, rfl⟩, ?_⟩
      obtain ⟨certified, found⟩ := (host.member_exists proof).mpr proofFits
      exact (bindSucceeds _ _).mpr ⟨certified, found, _, rfl⟩

def CodePremises (host : Host.{u}) (first : Term Γ russellUniverse.{u}) :
    Synthesized Γ → Synthesized Γ → Prop
  | .code next, .codePath identity _ => host.converts identity.first first.name ∧ host.converts identity.next next.name
  | _, _ => False

theorem code_succeeds (host : Host.{u}) (point : Term Γ russellUniverse.{u})
    (motive : MotiveJudgement (.codes point.name))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (∃ typed, applyCode host point motive body method endpoint proof = some typed) ↔
      CodePremises host point endpoint proof := by
  cases endpoint <;> cases proof
  all_goals try simp [applyCode, CodePremises]
  case code.codePath endpoint identity proof =>
    change (∃ typed, (host.conversion identity.first point.name).bind _ = some typed) ↔ _
    rw [bindSucceeds]
    constructor
    · rintro ⟨lower, findsLower, read⟩
      obtain ⟨upper, findsUpper, _⟩ := (bindSucceeds _ _).mp read
      exact ⟨(host.conversion_exists _ _).mp ⟨lower, findsLower⟩,
        (host.conversion_exists _ _).mp ⟨upper, findsUpper⟩⟩
    · rintro ⟨starts, ends⟩
      obtain ⟨lower, findsLower⟩ := (host.conversion_exists _ _).mpr starts
      obtain ⟨upper, findsUpper⟩ := (host.conversion_exists _ _).mpr ends
      exact ⟨lower, findsLower, (bindSucceeds _ _).mpr ⟨upper, findsUpper, _, rfl⟩⟩

def IdentityPremises (host : Host.{u}) (point : Synthesized Γ) (endpoint proof : Synthesized Γ) : Prop :=
  match point with
  | .member _ member => MemberPremises host member endpoint proof
  | .code code => CodePremises host code endpoint proof
  | .codePath _ _ => False

theorem eliminate_succeeds (host : Host.{u}) (point : Synthesized Γ) (binder : Binder Γ)
    (formed : fromPoint point = some binder) (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (∃ typed, eliminate host point binder formed motive body method endpoint proof = some typed) ↔
      IdentityPremises host point endpoint proof := by
  cases point with
  | code value =>
    have same : Binder.codes value.name = binder := Option.some.inj formed
    subst binder
    exact code_succeeds host value motive body method endpoint proof
  | member type value =>
    have same : Binder.members type value.term.name value.atParameter = binder := Option.some.inj formed
    subst binder
    exact member_succeeds host value motive body method endpoint proof
  | codePath _ _ => cases formed

end Binding

namespace Raw

variable (host : Host.{u})

def synthesize : ∀ (Γ : Context.{u}), Raw → Option (Synthesized Γ)
  | Γ, .atom symbol => host.lookup Γ symbol
  | Γ, .memberIdentity first next => do
    let first ← synthesize Γ first
    let next ← synthesize Γ next
    return .code (← Binding.ordinaryIdentity host first next)
  | Γ, .refl point => (synthesize Γ point).bind Binding.reflectReflexivity
  | Γ, .j point body method endpoint proof => do
    let point ← synthesize Γ point
    let formed ← Binding.binderView point
    let .code body ← synthesize formed.val.scope body | none
    let method ← synthesize Γ method
    let ⟨motive, body, method⟩ ← Binding.motive host formed.val body method
    let endpoint ← synthesize Γ endpoint
    let proof ← synthesize Γ proof
    Binding.eliminate host point formed.val formed.property motive body method endpoint proof
  | Γ, .jBeta point body method => do
    let point ← synthesize Γ point
    let binder ← Binding.fromPoint point
    let .code body ← synthesize binder.scope body | none
    let method ← synthesize Γ method
    let ⟨motive, body, method⟩ ← Binding.motive host binder body method
    return Binding.beta motive body method

/-- Contextual derivations expose each premise separately. The computed
    names of a successful local rule describe its typed conclusion. -/
inductive Derives : (Γ : Context.{u}) → Raw → Synthesized Γ → Prop where
  | atom {Γ symbol result} : host.names Γ symbol result → Derives Γ (.atom symbol) result
  | identity {Γ first next a b} (left : Derives Γ first a) (right : Derives Γ next b)
      {code} (formed : Binding.ordinaryIdentity host a b = some code) :
      Derives Γ (.memberIdentity first next) (.code code)
  | refl {Γ point value result} (pointDefined : Derives Γ point value)
      (formed : Binding.reflectReflexivity value = some result) : Derives Γ (.refl point) result
  | j {Γ point body method endpoint proof pointValue methodValue endValue proofValue binder}
      (pointDefined : Derives Γ point pointValue)
      (formed : Binding.fromPoint pointValue = some binder)
      {bodyValue : Term binder.scope russellUniverse.{u}}
      (bodyDefined : Derives binder.scope body (.code bodyValue))
      (methodDefined : Derives Γ method methodValue)
      {motive : MotiveJudgement binder} {bodyExpr : Expr motive.code} {methodExpr : Expr motive.method}
      (prepared : Binding.motive host binder bodyValue methodValue = some ⟨motive, bodyExpr, methodExpr⟩)
      (endDefined : Derives Γ endpoint endValue)
      (proofDefined : Derives Γ proof proofValue)
      {result} (computed : Binding.eliminate host pointValue binder formed motive bodyExpr methodExpr
        endValue proofValue = some result) :
      Derives Γ (.j point body method endpoint proof) result
  | beta {Γ point body method pointValue methodValue binder}
      (pointDefined : Derives Γ point pointValue)
      (formed : Binding.fromPoint pointValue = some binder)
      {bodyValue : Term binder.scope russellUniverse.{u}}
      (bodyDefined : Derives binder.scope body (.code bodyValue))
      (methodDefined : Derives Γ method methodValue)
      {motive : MotiveJudgement binder} {bodyExpr : Expr motive.code} {methodExpr : Expr motive.method}
      (prepared : Binding.motive host binder bodyValue methodValue = some ⟨motive, bodyExpr, methodExpr⟩) :
      Derives Γ (.jBeta point body method) (Binding.beta motive bodyExpr methodExpr)

theorem derives_complete {Γ : Context.{u}} {raw : Raw} {result : Synthesized Γ}
    (given : Derives host Γ raw result) : synthesize host Γ raw = some result := by
  induction given with
  | atom declared => exact (host.lookup_exact _ _ _).mpr declared
  | identity _ _ formed left right => simp [synthesize, left, right, formed]
  | refl _ formed point => simp [synthesize, point, formed]
  | j _ formed _ _ prepared _ _ computed point body method endpoint proof =>
    simp [synthesize, point, Binding.binderView_found _ _ formed, body, method, prepared, endpoint, proof, computed]
  | beta _ formed _ _ prepared point body method =>
    simp [synthesize, point, formed, body, method, prepared]

theorem derives_sound (raw : Raw) :
    ∀ (Γ : Context.{u}) (result : Synthesized Γ), synthesize host Γ raw = some result → Derives host Γ raw result := by
  induction raw with
  | atom symbol =>
    intro Γ result found
    exact .atom ((host.lookup_exact Γ symbol result).mp found)
  | memberIdentity left right leftSound rightSound =>
    intro Γ result found
    unfold synthesize at found
    obtain ⟨first, firstRead, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨next, nextRead, last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨code, codeRead, same⟩ := Option.bind_eq_some_iff.mp last
    cases same
    exact .identity (leftSound Γ first firstRead) (rightSound Γ next nextRead) codeRead
  | refl point fromPoint =>
    intro Γ result found
    unfold synthesize at found
    obtain ⟨value, read, formed⟩ := Option.bind_eq_some_iff.mp found
    exact .refl (fromPoint Γ value read) formed
  | j point body method endpoint proof fromPoint fromBody fromMethod fromEndpoint fromProof =>
    intro Γ result found
    unfold synthesize at found
    obtain ⟨pointValue, pointRead, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨binder, formed⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bodyValue, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases bodyValue with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code bodyValue =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨motive, bodyExpr, methodExpr⟩, prepared, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨endpointValue, endpointRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨proofValue, proofRead, computed⟩ := Option.bind_eq_some_iff.mp rest
      exact .j (fromPoint Γ pointValue pointRead) formed (fromBody _ _ bodyRead)
        (fromMethod Γ methodValue methodRead) prepared (fromEndpoint Γ endpointValue endpointRead)
        (fromProof Γ proofValue proofRead) computed
  | jBeta point body method fromPoint fromBody fromMethod =>
    intro Γ result found
    unfold synthesize at found
    obtain ⟨pointValue, pointRead, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨binder, formed, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bodyValue, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases bodyValue with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code bodyValue =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨motive, bodyExpr, methodExpr⟩, prepared, computed⟩ := Option.bind_eq_some_iff.mp rest
      cases computed
      exact .beta (fromPoint Γ pointValue pointRead) formed (fromBody _ _ bodyRead)
        (fromMethod Γ methodValue methodRead) prepared

theorem exact_synthesis (Γ : Context.{u}) (raw : Raw) (result : Synthesized Γ) :
    synthesize host Γ raw = some result ↔ Derives host Γ raw result :=
  ⟨derives_sound host raw Γ result, derives_complete host⟩

theorem rejects_iff (Γ : Context.{u}) (raw : Raw) :
    synthesize host Γ raw = none ↔ ∀ answer, ¬ Derives host Γ raw answer := by
  constructor
  · intro missing answer typed
    have found := derives_complete host typed
    rw [missing] at found
    cases found
  · intro impossible
    cases chosen : synthesize host Γ raw with
    | none => rfl
    | some answer => exact (impossible answer (derives_sound host raw Γ answer chosen)).elim

/-- The executable entry point returns the context-dependent typed term
    and its derivation certificate when synthesis accepts. -/
def check (Γ : Context.{u}) (raw : Raw) : Option {result : Synthesized Γ // Derives host Γ raw result} :=
  (synthesize host Γ raw).attachWith (Derives host Γ raw) (derives_sound host raw Γ)

theorem check_value (Γ : Context.{u}) (raw : Raw) :
    (check host Γ raw).map Subtype.val = synthesize host Γ raw := by
  exact Option.attachWith_map_subtype_val _ _

theorem check_rejects (Γ : Context.{u}) (raw : Raw) :
    check host Γ raw = none ↔ ∀ result, ¬ Derives host Γ raw result := by
  rw [← rejects_iff host Γ raw, ← check_value host Γ raw]
  cases check host Γ raw <;> simp

end Raw
end NatCubical.Glue.Sections.SignatureSurface
