import CubicalParameterExpectedType
import CubicalParameterEtaReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedType

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- An unannotated lambda body checks in the telescope introduced by
the actual expected domain. -/
abbrev LambdaPremise {context : Presheaf.{0}} (scope : Telescope context count) :=
  ∀ {domain : Small context} {bodyType : Small domain.family.total},
    (head : Derivation context domain) → (tail : Derivation domain.family.total bodyType) →
      Option (SurfaceAt (.term scope domain) tail)

/-- A lexical operand can check at any actual formation delivered by
the parent rule. Its evidence is indexed by that literal formation. -/
abbrev OrdinaryPremise {context : Presheaf.{0}} (scope : Telescope context count) :=
  ∀ {type : Small context}, (form : Derivation context type) → Option (SurfaceAt scope form)

inductive PiView : {type : Small context} → Derivation context type → Type 1
  | formed {domain : Small context} {bodyType : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation domain.family.total bodyType) : PiView (.pi head tail)

inductive SigmaView : {type : Small context} → Derivation context type → Type 1
  | formed {domain : Small context} {bodyType : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation domain.family.total bodyType) : SigmaView (.sigma head tail)

def visiblePi : {type : Small context} → (form : Derivation context type) → Option (PiView form)
  | _, .pi head tail => some (.formed head tail)
  | _, _ => none

def visibleSigma : {type : Small context} → (form : Derivation context type) → Option (SigmaView form)
  | _, .sigma head tail => some (.formed head tail)
  | _, _ => none

def lambdaResult {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) {tail : Derivation domain.family.total bodyType}
    (body : SurfaceAt (.term scope domain) tail) : SurfaceAt scope (.pi head tail) :=
  ⟨DependentPiSigma.lambda body.member, .lambda head body.term, congrArg (Derivation.pi head) body.formation⟩

def pairResult {domain : Small context} {bodyType : Small domain.family.total}
    {head : Derivation context domain} (tail : Derivation domain.family.total bodyType)
    (first : SurfaceAt scope head) (second : SurfaceAt scope (.pull tail first.member.member)) :
    SurfaceAt scope (.sigma head tail) :=
  ⟨pairTerm first.member second.member, .pair tail first.term second.term,
    congrArg (fun formed => Derivation.sigma formed tail) first.formation⟩

def checkLambdaAt {type : Small context} {form : Derivation context type} (view : PiView form)
    (body : LambdaPremise scope) : Option (SurfaceAt scope form) :=
  match view with
  | .formed head tail => (body head tail).map (lambdaResult head)

def checkPairAt {type : Small context} {form : Derivation context type} (view : SigmaView form)
    (left right : OrdinaryPremise scope) : Option (SurfaceAt scope form) :=
  match view with
  | .formed head tail => do
    let first ← left head
    let second ← right (.pull tail first.member.member)
    return pairResult tail first second

theorem checkLambdaAt_exact {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (body : LambdaPremise scope) (result : SurfaceAt scope (.pi head tail)) :
    checkLambdaAt (.formed head tail) body = some result ↔
      ∃ checked, body head tail = some checked ∧ lambdaResult head checked = result :=
  Option.map_eq_some_iff

theorem checkLambdaAt_none {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (body : LambdaPremise scope) :
    checkLambdaAt (.formed head tail) body = none ↔ body head tail = none :=
  Option.map_eq_none_iff

theorem checkPairAt_exact {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (left right : OrdinaryPremise scope) (result : SurfaceAt scope (.sigma head tail)) :
    checkPairAt (.formed head tail) left right = some result ↔
      ∃ (first : SurfaceAt scope head), left head = some first ∧
        ∃ second : SurfaceAt scope (.pull tail first.member.member),
          right (.pull tail first.member.member) = some second ∧ pairResult tail first second = result := by
  simp only [checkPairAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

theorem checkPairAt_none {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (left right : OrdinaryPremise scope) :
    checkPairAt (.formed head tail) left right = none ↔
      ∀ first, left head = some first → right (.pull tail first.member.member) = none := by
  unfold checkPairAt
  cases selected : left head with
  | none => simp [selected]
  | some first => cases checked : right (.pull tail first.member.member) <;> simp [selected, checked]

theorem checkLambdaAt_tree {type : Small context} {form : Derivation context type} (view : PiView form)
    {body : LambdaPremise scope} {result : SurfaceAt scope form}
    (premiseTree : ∀ {domain : Small context} {bodyType : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {checked : SurfaceAt (.term scope domain) tail}, body head tail = some checked → checked.term.ruleTree = expectedTree)
    (accepted : checkLambdaAt view body = some result) :
    result.term.ruleTree = .node .lambda [expectedTree] := by
  cases view with
  | formed head tail =>
    obtain ⟨checked, found, rfl⟩ := (checkLambdaAt_exact head tail body result).mp accepted
    exact congrArg (fun tree => RuleTree.node .lambda [tree]) (premiseTree head tail found)

theorem checkPairAt_tree {type : Small context} {form : Derivation context type} (view : SigmaView form)
    {left right : OrdinaryPremise scope} {result : SurfaceAt scope form}
    (leftTree : ∀ {type : Small context} (form : Derivation context type) {found : SurfaceAt scope form},
      left form = some found → found.term.ruleTree = firstTree)
    (rightTree : ∀ {type : Small context} (form : Derivation context type) {found : SurfaceAt scope form},
      right form = some found → found.term.ruleTree = secondTree)
    (accepted : checkPairAt view left right = some result) :
    result.term.ruleTree = .node .pair [firstTree, secondTree] := by
  cases view with
  | formed head tail =>
    obtain ⟨first, chosenLeft, second, chosenRight, rfl⟩ := (checkPairAt_exact head tail left right result).mp accepted
    change RuleTree.node .pair [first.term.ruleTree, second.term.ruleTree] = _
    rw [leftTree _ chosenLeft, rightTree _ chosenRight]

inductive SelectedPi (expected : ExpectedType context) where
  | direct (view : PiView expected.form)
  | rebuilt (view : PiView expected.rebuilt.form)

inductive SelectedSigma (expected : ExpectedType context) where
  | direct (view : SigmaView expected.form)
  | rebuilt (view : SigmaView expected.rebuilt.form)

/-- A visible head always wins. Rebuilding only exposes a missing
head. It does not retry a rejected premise at a different type. -/
def selectPi (expected : ExpectedType context) : Option (SelectedPi expected) :=
  match visiblePi expected.form with
  | some view => some (.direct view)
  | none => (visiblePi expected.rebuilt.form).map .rebuilt

def selectSigma (expected : ExpectedType context) : Option (SelectedSigma expected) :=
  match visibleSigma expected.form with
  | some view => some (.direct view)
  | none => (visibleSigma expected.rebuilt.form).map .rebuilt

private theorem PiView.shape {type : Small context} {form : Derivation context type} (view : PiView form) :
    ∃ body, form.ordinaryEtaShape = .function body := by
  cases view
  exact ⟨_, rfl⟩

private theorem SigmaView.shape {type : Small context} {form : Derivation context type} (view : SigmaView form) :
    ∃ first next, form.ordinaryEtaShape = .pair first next := by
  cases view
  exact ⟨_, _, rfl⟩

private theorem visiblePi_exposed_shape {type : Small context} (form : Derivation context type)
    (leaves : form.leafPulls) : (visiblePi form).isSome = true ↔ ∃ body, form.ordinaryEtaShape = .function body := by
  cases form with
  | pull prior _ => cases prior <;> first | (simp [visiblePi, Derivation.ordinaryEtaShape]; done) | cases leaves
  | _ => simp [visiblePi, Derivation.ordinaryEtaShape]

private theorem visibleSigma_exposed_shape {type : Small context} (form : Derivation context type)
    (leaves : form.leafPulls) : (visibleSigma form).isSome = true ↔ ∃ first next, form.ordinaryEtaShape = .pair first next := by
  cases form with
  | pull prior _ => cases prior <;> first | (simp [visibleSigma, Derivation.ordinaryEtaShape]; done) | cases leaves
  | _ => simp [visibleSigma, Derivation.ordinaryEtaShape]

/-- A written dependent introduction can see an expected formation
under any sequence of pulls. Supplied leaves remain opaque. -/
theorem selectPi_available (expected : ExpectedType context) :
    expected.selectPi.isSome = true ↔ ∃ body, expected.form.ordinaryEtaShape = .function body := by
  unfold selectPi
  cases visiblePi expected.form with
  | some view => exact ⟨fun _ => view.shape, fun _ => rfl⟩
  | none =>
    rw [Option.isSome_map]
    have leaves : expected.rebuilt.form.leafPulls := (expected.form.rebuild (Map.identityMap context)).leaves
    have shape : expected.rebuilt.form.ordinaryEtaShape = expected.form.ordinaryEtaShape :=
      expected.form.rebuild_ordinaryEtaShape (Map.identityMap context)
    exact (visiblePi_exposed_shape expected.rebuilt.form leaves).trans (by rw [shape])

theorem selectSigma_available (expected : ExpectedType context) :
    expected.selectSigma.isSome = true ↔ ∃ first next, expected.form.ordinaryEtaShape = .pair first next := by
  unfold selectSigma
  cases visibleSigma expected.form with
  | some view => exact ⟨fun _ => view.shape, fun _ => rfl⟩
  | none =>
    rw [Option.isSome_map]
    have leaves : expected.rebuilt.form.leafPulls := (expected.form.rebuild (Map.identityMap context)).leaves
    have shape : expected.rebuilt.form.ordinaryEtaShape = expected.form.ordinaryEtaShape :=
      expected.form.rebuild_ordinaryEtaShape (Map.identityMap context)
    exact (visibleSigma_exposed_shape expected.rebuilt.form leaves).trans (by rw [shape])

def SelectedPi.check {expected : ExpectedType context} (selected : SelectedPi expected)
    (body : LambdaPremise scope) : Option (SurfaceAt scope expected.form) :=
  match selected with
  | .direct view => checkLambdaAt view body
  | .rebuilt view => (checkLambdaAt view body).map expected.rebuilt.restore

def SelectedSigma.check {expected : ExpectedType context} (selected : SelectedSigma expected)
    (left right : OrdinaryPremise scope) : Option (SurfaceAt scope expected.form) :=
  match selected with
  | .direct view => checkPairAt view left right
  | .rebuilt view => (checkPairAt view left right).map expected.rebuilt.restore

def checkLambda (expected : ExpectedType context) (body : LambdaPremise scope) :
    Option (SurfaceAt scope expected.form) :=
  expected.selectPi.bind (fun picked => picked.check body)

def checkPair (expected : ExpectedType context) (left right : OrdinaryPremise scope) :
    Option (SurfaceAt scope expected.form) :=
  expected.selectSigma.bind (fun picked => picked.check left right)

theorem checkLambda_exact (expected : ExpectedType context) (body : LambdaPremise scope)
    (result : SurfaceAt scope expected.form) :
    expected.checkLambda body = some result ↔
      ∃ picked, expected.selectPi = some picked ∧ picked.check body = some result :=
  Option.bind_eq_some_iff

theorem checkPair_exact (expected : ExpectedType context) (left right : OrdinaryPremise scope)
    (result : SurfaceAt scope expected.form) :
    expected.checkPair left right = some result ↔
      ∃ picked, expected.selectSigma = some picked ∧ picked.check left right = some result :=
  Option.bind_eq_some_iff

private theorem bind_none_exact {A B : Type u} (chosen : Option A) (next : A → Option B) :
    chosen.bind next = none ↔ ∀ selection, chosen = some selection → next selection = none := by
  cases chosen <;> simp

theorem checkLambda_none_iff (expected : ExpectedType context) (body : LambdaPremise scope) :
    expected.checkLambda body = none ↔
      ∀ picked, expected.selectPi = some picked → picked.check body = none :=
  bind_none_exact _ _

theorem checkPair_none_iff (expected : ExpectedType context) (left right : OrdinaryPremise scope) :
    expected.checkPair left right = none ↔
      ∀ picked, expected.selectSigma = some picked → picked.check left right = none :=
  bind_none_exact _ _

theorem checkLambda_direct {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (body : LambdaPremise scope) :
    (ExpectedType.mk _ (.pi head tail)).checkLambda body = (body head tail).map (lambdaResult head) :=
  rfl

theorem checkPair_direct {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (left right : OrdinaryPremise scope) :
    (ExpectedType.mk _ (.sigma head tail)).checkPair left right = checkPairAt (.formed head tail) left right :=
  rfl

theorem checkLambda_rebuilt (expected : ExpectedType context) (body : LambdaPremise scope)
    (invisible : visiblePi expected.form = none) :
    expected.checkLambda body =
      (visiblePi expected.rebuilt.form).bind fun view => (checkLambdaAt view body).map expected.rebuilt.restore := by
  unfold checkLambda selectPi
  rw [invisible]
  cases visiblePi expected.rebuilt.form <;> rfl

theorem checkPair_rebuilt (expected : ExpectedType context) (left right : OrdinaryPremise scope)
    (invisible : visibleSigma expected.form = none) :
    expected.checkPair left right =
      (visibleSigma expected.rebuilt.form).bind fun view => (checkPairAt view left right).map expected.rebuilt.restore := by
  unfold checkPair selectSigma
  rw [invisible]
  cases visibleSigma expected.rebuilt.form <;> rfl

theorem checkLambda_tree (expected : ExpectedType context) {body : LambdaPremise scope}
    {result : SurfaceAt scope expected.form}
    (premiseTree : ∀ {domain : Small context} {bodyType : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {checked : SurfaceAt (.term scope domain) tail}, body head tail = some checked → checked.term.ruleTree = expectedTree)
    (accepted : expected.checkLambda body = some result) :
    result.term.ruleTree = .node .lambda [expectedTree] := by
  obtain ⟨picked, _, found⟩ := (checkLambda_exact expected body result).mp accepted
  cases picked with
  | direct view => exact checkLambdaAt_tree view premiseTree found
  | rebuilt view =>
    obtain ⟨localRead, checked, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [ExpectedPresentation.restore_tree]
    exact checkLambdaAt_tree view premiseTree checked

theorem checkPair_tree (expected : ExpectedType context) {left right : OrdinaryPremise scope}
    {result : SurfaceAt scope expected.form}
    (leftTree : ∀ {type : Small context} (form : Derivation context type) {found : SurfaceAt scope form},
      left form = some found → found.term.ruleTree = firstTree)
    (rightTree : ∀ {type : Small context} (form : Derivation context type) {found : SurfaceAt scope form},
      right form = some found → found.term.ruleTree = secondTree)
    (accepted : expected.checkPair left right = some result) :
    result.term.ruleTree = .node .pair [firstTree, secondTree] := by
  obtain ⟨picked, _, found⟩ := (checkPair_exact expected left right result).mp accepted
  cases picked with
  | direct view => exact checkPairAt_tree view leftTree rightTree found
  | rebuilt view =>
    obtain ⟨localRead, checked, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [ExpectedPresentation.restore_tree]
    exact checkPairAt_tree view leftTree rightTree checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedType
