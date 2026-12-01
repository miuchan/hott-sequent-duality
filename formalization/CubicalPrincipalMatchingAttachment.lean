import CubicalPrincipalMatchingDemand

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w o s r z t h y

namespace RequestTrace

def cubeSetoid (d e : Nat) : Setoid (CubeSub d e) where
  r := CubeEquivalent
  iseqv :=
    ⟨fun _ _ _ => rfl, fun same name value => (same name value).symm,
      fun first second name value => (first name value).trans (second name value)⟩

abbrev Trace (d e : Nat) := Quotient (cubeSetoid d e)

def ofSub (sub : CubeSub d e) : Trace d e := Quotient.mk (cubeSetoid d e) sub

def follow (trace : Trace d e) (sub : CubeSub e f) : Trace d f :=
  Quotient.lift (fun first => ofSub (first.thenDo sub))
    (fun _ _ same => Quotient.sound (s := cubeSetoid d f) (CubeEquivalent.after same sub)) trace

theorem follows_identity (trace : Trace d e) : follow trace CubeSub.identity = trace :=
  Quotient.inductionOn trace fun first => congrArg ofSub (cube_right_identity first)

theorem follows_compose (trace : Trace d e) (first : CubeSub e f) (next : CubeSub f g) :
    follow (follow trace first) next = follow trace (first.thenDo next) :=
  Quotient.inductionOn trace fun sub => congrArg ofSub (cube_compose sub first next)

theorem follows_congruent (trace : Trace d e) {first next : CubeSub e f}
    (same : CubeEquivalent first next) : follow trace first = follow trace next :=
  Quotient.inductionOn trace fun sub => Quotient.sound (s := cubeSetoid d f) (CubeEquivalent.before same sub)

theorem follow_root (sub : CubeSub d e) : follow (ofSub CubeSub.identity) sub = ofSub sub :=
  congrArg ofSub (cube_left_identity sub)

def interpret (X : Presheaf.{y}) (value : X.At d) (trace : Trace d e) : X.At e :=
  Quotient.lift (fun sub => X.restrict value sub) (fun _ _ same => X.congruent value same) trace

theorem interpret_follow (X : Presheaf.{y}) (value : X.At d) (trace : Trace d e) (sub : CubeSub e f) :
    X.restrict (interpret X value trace) sub = interpret X value (follow trace sub) :=
  Quotient.inductionOn trace fun first => X.compose value first sub

theorem interpret_root (X : Presheaf.{y}) (value : X.At d) :
    interpret X value (ofSub CubeSub.identity) = value :=
  X.identity value

end RequestTrace

namespace StageAttachment

variable {J : SortCategory.{u,v}} {X : Diagram.{u,v,w} J}
variable (old : ApplicationRows.{u,v,w,o,s,r} X)

abbrev Arguments (op : old.Operation) :=
  ∀ slot, (X.carrier (old.inputSort op slot)).At (old.inputCube op slot)

/-- The admission predicate is the already witnessed eligibility or demand
    for this raw input, supplied by the current ledger. -/
abbrev Ready := ∀ op, Arguments old op → Prop

structure Request (ready : Ready old) where
  operation : old.Operation
  arguments : Arguments old operation
  admitted : ready operation arguments

structure Fresh (ready : Ready old) (i : J.Obj) (d : Nat) where
  request : Request old ready
  path : J.Hom (old.outputSort request.operation) i
  trace : RequestTrace.Trace (old.outputCube request.operation) d

namespace Fresh

variable {old} {ready : Ready old}

def restrict {i d e} (tag : Fresh old ready i d) (sub : CubeSub d e) : Fresh old ready i e :=
  ⟨tag.request, tag.path, RequestTrace.follow tag.trace sub⟩

def project {i j d} (tag : Fresh old ready i d) (arrow : J.Hom i j) : Fresh old ready j d :=
  ⟨tag.request, J.thenDo tag.path arrow, tag.trace⟩

end Fresh

variable (ready : Ready old)

def carrier (i : J.Obj) : Presheaf where
  At d := Sum ((X.carrier i).At d) (Fresh old ready i d)
  restrict entry sub := match entry with
    | .inl previous => .inl ((X.carrier i).restrict previous sub)
    | .inr tag => .inr (tag.restrict sub)
  identity entry := by
    cases entry with
    | inl previous => exact congrArg Sum.inl ((X.carrier i).identity previous)
    | inr tag =>
      exact congrArg (fun trace => Sum.inr (Fresh.mk tag.request tag.path trace))
        (RequestTrace.follows_identity tag.trace)
  compose entry first next := by
    cases entry with
    | inl previous => exact congrArg Sum.inl ((X.carrier i).compose previous first next)
    | inr tag =>
      exact congrArg (fun trace => Sum.inr (Fresh.mk tag.request tag.path trace))
        (RequestTrace.follows_compose tag.trace first next)
  congruent := by
    intro d e entry first next same
    cases entry with
    | inl previous => exact congrArg Sum.inl ((X.carrier i).congruent previous same)
    | inr tag =>
      exact congrArg (fun trace => Sum.inr (Fresh.mk tag.request tag.path trace))
        (RequestTrace.follows_congruent tag.trace same)

def arrow {i j : J.Obj} (f : J.Hom i j) : Map (carrier old ready i) (carrier old ready j) where
  apply entry := match entry with
    | .inl previous => .inl ((X.arrow f).apply previous)
    | .inr tag => .inr (tag.project f)
  natural entry sub := by
    cases entry with
    | inl previous => exact congrArg Sum.inl ((X.arrow f).natural previous sub)
    | inr tag => rfl

/-- Adjoin every certified root, every structural projection of a root, and all
    cube restrictions of those tags to the old diagram. -/
def diagram : Diagram J where
  carrier := carrier old ready
  arrow := arrow old ready
  identity entry := by
    cases entry with
    | inl previous => exact congrArg Sum.inl (X.identity previous)
    | inr tag =>
      exact congrArg (fun path => Sum.inr (Fresh.mk tag.request path tag.trace)) (J.then_id tag.path)
  compose first next entry := by
    cases entry with
    | inl previous => exact congrArg Sum.inl (X.compose first next previous)
    | inr tag =>
      exact congrArg (fun path => Sum.inr (Fresh.mk tag.request path tag.trace)) (J.assoc tag.path first next)

def includeOld : DiagramMap X (diagram old ready) where
  component _ := ⟨fun value => Sum.inl value, fun _ _ => rfl⟩
  commutes _ _ := rfl

def root (op : old.Operation) (arguments : Arguments old op) (admitted : ready op arguments) :
    ((diagram old ready).carrier (old.outputSort op)).At (old.outputCube op) :=
  .inr ⟨⟨op, arguments, admitted⟩, J.id _, RequestTrace.ofSub CubeSub.identity⟩

theorem root_projection {i} (op : old.Operation) (arguments : Arguments old op)
    (admitted : ready op arguments) (f : J.Hom (old.outputSort op) i) :
    ((diagram old ready).arrow f).apply (root old ready op arguments admitted) =
    .inr ⟨⟨op, arguments, admitted⟩, f, RequestTrace.ofSub CubeSub.identity⟩ :=
  congrArg (fun path => Sum.inr (Fresh.mk ⟨op, arguments, admitted⟩ path
    (RequestTrace.ofSub CubeSub.identity))) (J.id_then f)

theorem root_restriction {d} (op : old.Operation) (arguments : Arguments old op)
    (admitted : ready op arguments) (sub : CubeSub (old.outputCube op) d) :
    ((diagram old ready).carrier (old.outputSort op)).restrict (root old ready op arguments admitted) sub =
    .inr ⟨⟨op, arguments, admitted⟩, J.id _, RequestTrace.ofSub sub⟩ :=
  congrArg (fun trace => Sum.inr (Fresh.mk ⟨op, arguments, admitted⟩ (J.id _) trace))
    (RequestTrace.follow_root sub)

/-- Rows consist of the old assignments and the actual certified inputs, for
    which the output is the newly manufactured root. -/
def rows : ApplicationRows (diagram old ready) where
  Operation := old.Operation
  Slot := old.Slot
  Row op := Sum (old.Row op) {input : Arguments old op // ready op input}
  inputSort := old.inputSort
  inputCube := old.inputCube
  outputSort := old.outputSort
  outputCube := old.outputCube
  input {op} value slot := match value with
    | .inl previous => ((includeOld old ready).component (old.inputSort op slot)).apply (old.input previous slot)
    | .inr fresh => ((includeOld old ready).component (old.inputSort op slot)).apply (fresh.val slot)
  output {op} value := match value with
    | .inl previous => ((includeOld old ready).component (old.outputSort op)).apply (old.output previous)
    | .inr fresh => root old ready op fresh.val fresh.property

variable {Y : Diagram.{u,v,y} J}

abbrev TargetRoots (Y : Diagram.{u,v,y} J) :=
  ∀ request : Request old ready,
    (Y.carrier (old.outputSort request.operation)).At (old.outputCube request.operation)

def interpretFresh (values : TargetRoots old ready Y) {i d} (tag : Fresh old ready i d) :
    (Y.carrier i).At d :=
  (Y.arrow tag.path).apply
    (RequestTrace.interpret (Y.carrier _) (values tag.request) tag.trace)

/-- A prescribed target value on a root fixes its values on all projections and restrictions. -/
def extendTo (prior : DiagramMap X Y) (values : TargetRoots old ready Y) : DiagramMap (diagram old ready) Y where
  component i :=
    ⟨fun entry => match entry with
      | .inl previous => (prior.component i).apply previous
      | .inr tag => interpretFresh old ready values tag,
      by
        intro d e entry sub
        cases entry with
        | inl previous => exact (prior.component i).natural previous sub
        | inr tag =>
          exact ((Y.arrow tag.path).natural _ sub).trans
            (congrArg (Y.arrow tag.path).apply (RequestTrace.interpret_follow _ _ _ sub))⟩
  commutes f entry := by
    cases entry with
    | inl previous => exact prior.commutes f previous
    | inr tag => exact Y.compose tag.path f _

theorem extend_old (prior : DiagramMap X Y) (values : TargetRoots old ready Y) {i d}
    (value : (X.carrier i).At d) :
    ((extendTo old ready prior values).component i).apply (((includeOld old ready).component i).apply value) =
      (prior.component i).apply value :=
  rfl

theorem extend_root (prior : DiagramMap X Y) (values : TargetRoots old ready Y)
    (op : old.Operation) (arguments : Arguments old op) (admitted : ready op arguments) :
    ((extendTo old ready prior values).component (old.outputSort op)).apply (root old ready op arguments admitted) =
      values ⟨op, arguments, admitted⟩ :=
  (congrArg ((Y.arrow (J.id _)).apply) (RequestTrace.interpret_root _ _)).trans (Y.identity _)

theorem generated_tag (request : Request old ready) {i d}
    (path : J.Hom (old.outputSort request.operation) i) (sub : CubeSub (old.outputCube request.operation) d) :
    ((diagram old ready).arrow path).apply
      (((diagram old ready).carrier _).restrict
        (root old ready request.operation request.arguments request.admitted) sub) =
      .inr ⟨request, path, RequestTrace.ofSub sub⟩ := by
  rw [root_restriction]
  exact congrArg (fun arrow => Sum.inr (Fresh.mk request arrow (RequestTrace.ofSub sub))) (J.id_then path)

theorem extend_unique (prior : DiagramMap X Y) (values : TargetRoots old ready Y)
    (map : DiagramMap (diagram old ready) Y)
    (onOld : ∀ i d (value : (X.carrier i).At d),
      (map.component i).apply (((includeOld old ready).component i).apply value) = (prior.component i).apply value)
    (onRoot : ∀ (request : Request old ready),
      (map.component (old.outputSort request.operation)).apply
        (root old ready request.operation request.arguments request.admitted) = values request) :
    map = extendTo old ready prior values := by
  apply DiagramMap.ext_components
  intro i d entry
  rcases entry with previous | ⟨request, path, trace⟩
  · exact onOld i d previous
  · refine Quotient.inductionOn trace ?_
    intro sub
    change (map.component i).apply (.inr ⟨request, path, RequestTrace.ofSub sub⟩) =
      ((extendTo old ready prior values).component i).apply (.inr ⟨request, path, RequestTrace.ofSub sub⟩)
    rw [← generated_tag old ready request path sub, ← map.commutes, ← (extendTo old ready prior values).commutes,
      ← (map.component _).natural, ← ((extendTo old ready prior values).component _).natural,
      onRoot, extend_root]

variable (equations : Equations (diagram old ready))

def stageCongruence : Congruence (diagram old ready) :=
  Generated.congruence equations (rows old ready)

def next : Diagram J := (stageCongruence old ready equations).quotient

def transition : DiagramMap X (next old ready equations) where
  component i := ((includeOld old ready).component i).thenMap ((stageCongruence old ready equations).project.component i)
  commutes _ _ := rfl

def nextRows : ApplicationRows (next old ready equations) :=
  Generated.quotientRows equations (rows old ready)

/-- The next stage services every certified input, with its actual transported arguments. -/
theorem services (op : old.Operation) (arguments : Arguments old op) (admitted : ready op arguments) :
    ∃ row : (nextRows old ready equations).Row op,
      (∀ slot, (nextRows old ready equations).input row slot =
        ((transition old ready equations).component (old.inputSort op slot)).apply (arguments slot)) ∧
      (nextRows old ready equations).output row =
        (((stageCongruence old ready equations).project.component (old.outputSort op)).apply
          (root old ready op arguments admitted)) :=
  ⟨.inr ⟨arguments, admitted⟩, fun _ => rfl, rfl⟩

def transportRow {op} (row : old.Row op) : (nextRows old ready equations).Row op := .inl row

theorem transported_input {op} (row : old.Row op) (slot : old.Slot op) :
    (nextRows old ready equations).input (transportRow old ready equations row) slot =
      ((transition old ready equations).component (old.inputSort op slot)).apply (old.input row slot) :=
  rfl

theorem transported_output {op} (row : old.Row op) :
    (nextRows old ready equations).output (transportRow old ready equations row) =
      ((transition old ready equations).component (old.outputSort op)).apply (old.output row) :=
  rfl

theorem next_functional :
    (nextRows old ready equations).Functional (fun _ _ left right => left = right) :=
  Generated.quotientRows_functional

theorem settles_old {op} (left right : old.Row op)
    (same : ∀ slot,
      ((transition old ready equations).component (old.inputSort op slot)).apply (old.input left slot) =
        ((transition old ready equations).component (old.inputSort op slot)).apply (old.input right slot)) :
    ((transition old ready equations).component (old.outputSort op)).apply (old.output left) =
      ((transition old ready equations).component (old.outputSort op)).apply (old.output right) :=
  next_functional old ready equations
    (transportRow old ready equations left) (transportRow old ready equations right) same

theorem stage_equation {i d left right} (witness : equations i d left right) :
    ((stageCongruence old ready equations).project.component i).apply left =
      ((stageCongruence old ready equations).project.component i).apply right :=
  Generated.quotient_equation (rows := rows old ready) witness

section Target

variable (prior : DiagramMap X Y) (values : TargetRoots old ready Y)
  (respects : ∀ {i d left right}, equations i d left right →
    (Congruence.kernel (extendTo old ready prior values)).relation i d left right)
  (functional : (rows old ready).Functional (Congruence.kernel (extendTo old ready prior values)).relation)

/-- Compatible target interpretations factor through the actual successor quotient. -/
def descendTo : DiagramMap (next old ready equations) Y :=
  Generated.factor (equations := equations) (rows := rows old ready)
    (extendTo old ready prior values) respects functional

theorem descend_old {i d} (value : (X.carrier i).At d) :
    ((descendTo old ready equations prior values respects functional).component i).apply
      (((transition old ready equations).component i).apply value) = (prior.component i).apply value :=
  rfl

theorem descend_root (op : old.Operation) (arguments : Arguments old op) (admitted : ready op arguments) :
    ((descendTo old ready equations prior values respects functional).component (old.outputSort op)).apply
      (((stageCongruence old ready equations).project.component (old.outputSort op)).apply
        (root old ready op arguments admitted)) = values ⟨op, arguments, admitted⟩ :=
  extend_root old ready prior values op arguments admitted

theorem descend_unique (map : DiagramMap (next old ready equations) Y)
    (onOld : ∀ i d (value : (X.carrier i).At d),
      (map.component i).apply (((transition old ready equations).component i).apply value) =
        (prior.component i).apply value)
    (onRoot : ∀ (request : Request old ready),
      (map.component (old.outputSort request.operation)).apply
        (((stageCongruence old ready equations).project.component (old.outputSort request.operation)).apply
          (root old ready request.operation request.arguments request.admitted)) = values request) :
    map = descendTo old ready equations prior values respects functional := by
  let projection := (stageCongruence old ready equations).project
  let lifted : DiagramMap (diagram old ready) Y :=
    { component := fun i => (projection.component i).thenMap (map.component i)
      commutes := fun arrow value =>
        (map.commutes arrow ((projection.component _).apply value)).trans
          (congrArg (map.component _).apply (projection.commutes arrow value)) }
  have equal := extend_unique old ready prior values lifted onOld onRoot
  apply Generated.factor_unique (equations := equations) (rows := rows old ready)
    (extendTo old ready prior values) respects functional map
  intro i d value
  exact congrArg (fun (maps : DiagramMap (diagram old ready) Y) => (maps.component i).apply value) equal

end Target
end StageAttachment

namespace DemandStep

variable {S : DirectedStages.{z}} {J : SortCategory.{u,v}} {C : DiagramChain.{u,v,w,z} S J}
  {R : SupportBoundRowChain.{u,v,w,z,o,s,r} C} {scope : DemandScope.{u,v,t} J}

variable (a : S.Stage) (ledger : DemandLedger R scope)
    {TestIndex : R.Operation → Type h}
    (tests : ∀ op, TestIndex op → DemandTest R (R.scopeOf op))

/-- Admit a call with its ordinary tests witnessed, or with a recorded demand
    whose argument evaluations are already witnessed. -/
def admission : StageAttachment.Ready (R.stageRows a) :=
  fun op inputs =>
    (∀ check, (tests op check).Holds (DemandInterpretation.stage R a) inputs) ∨
    ∃ (env : scope.Env (C.stage a))
      (terms : ∀ slot : R.Slot op, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)),
      ledger.demand a env (.call op terms) ∧ ∀ slot, DemandTerm.atStage a env (terms slot) (inputs slot)

variable (equations : Equations (StageAttachment.diagram (R.stageRows a) (admission a ledger tests)))

theorem services_demand {op} {env : scope.Env (C.stage a)}
    {terms : ∀ slot, DemandTerm R scope (R.inputSort op slot) (R.inputCube op slot)}
    (recorded : ledger.demand a env (.call op terms))
    (values : StageAttachment.Arguments (R.stageRows a) op)
    (witnesses : ∀ slot, DemandTerm.atStage a env (terms slot) (values slot)) :
    ∃ row : (StageAttachment.nextRows (R.stageRows a) (admission a ledger tests) equations).Row op,
      ∀ slot, (StageAttachment.nextRows (R.stageRows a) (admission a ledger tests) equations).input row slot =
        ((StageAttachment.transition (R.stageRows a) (admission a ledger tests) equations).component
          (R.inputSort op slot)).apply (values slot) := by
  obtain ⟨row, exactArgs, _⟩ := StageAttachment.services (R.stageRows a) (admission a ledger tests)
    equations op values (Or.inr ⟨env, terms, recorded, witnesses⟩)
  exact ⟨row, exactArgs⟩

theorem services_eligible {op} (values : StageAttachment.Arguments (R.stageRows a) op)
    (holds : ∀ check, (tests op check).Holds (DemandInterpretation.stage R a) values) :
    ∃ row : (StageAttachment.nextRows (R.stageRows a) (admission a ledger tests) equations).Row op,
      ∀ slot, (StageAttachment.nextRows (R.stageRows a) (admission a ledger tests) equations).input row slot =
        ((StageAttachment.transition (R.stageRows a) (admission a ledger tests) equations).component
          (R.inputSort op slot)).apply (values slot) := by
  obtain ⟨row, exactArgs, _⟩ := StageAttachment.services (R.stageRows a) (admission a ledger tests)
    equations op values (Or.inl holds)
  exact ⟨row, exactArgs⟩

end DemandStep
end NatCubical.Glue.Sections.PrincipalMatching
