import CubicalSignatureKaposiKovacsDeclarativeProvenance
import CubicalSignatureNativePrefixMemberJSource

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsScopedOccurrences

open SignatureIdentityCompiler (Binder Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDeclarativeProvenance (children)
open SignatureNativePrefixMemberJSource (Center readCenter readCenter_replays readMemberJ Elimination memberJ_exact)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureLexicalChartReindex (MemberChart eraseCore_weaken_member)

universe u

noncomputable section

/-- Retain the actual successive opens. Their composed names need not
    identify the nested syntactic substitution terms by definitional equality. -/
inductive ScopeChain : Scope.{u} → Scope.{u} → Type (u+2) where
  | stay (scope : Scope.{u}) : ScopeChain scope scope
  | under {first middle last : Scope.{u}} : ScopeWeakening first middle → ScopeChain middle last → ScopeChain first last

namespace ScopeChain

def offset : {first last : Scope.{u}} → ScopeChain first last → Nat
  | _, _, .stay _ => 0
  | _, _, .under step rest => step.offset + offset rest

def map : {first last : Scope.{u}} → ScopeChain first last → Map last.total first.total
  | _, _, .stay _ => Map.identityMap _
  | _, _, .under step rest => (map rest).thenMap step.map

def weaken : {first last : Scope.{u}} → ScopeChain first last → Value first.total → Value last.total
  | _, _, .stay _, value => value
  | _, _, .under step rest, value => weaken rest (value.weaken step.map)

def append : {first middle last : Scope.{u}} → ScopeChain first middle → ScopeChain middle last → ScopeChain first last
  | _, _, _, .stay _, next => next
  | _, _, _, .under step rest, next => .under step (append rest next)

theorem append_assoc {first middle next last : Scope.{u}} (prior : ScopeChain first middle)
    (suffix : ScopeChain middle next) (after : ScopeChain next last) :
    (prior.append suffix).append after = prior.append (suffix.append after) := by
  induction prior with
  | stay => rfl
  | under step rest ih => exact congrArg (ScopeChain.under step) (ih suffix)

theorem lookup {first last : Scope.{u}} (chain : ScopeChain first last) (slot : Nat) :
    last.locals[slot + chain.offset]? = first.locals[slot]?.map chain.weaken := by
  induction chain generalizing slot with
  | stay scope => simp only [offset, Nat.add_zero, weaken]; cases scope.locals[slot]? <;> rfl
  | @under first middle last step rest ih =>
    rw [offset, ← Nat.add_assoc, ih, step.locals]
    cases first.locals[slot]? <;> rfl

/-- Actual ancestor variable re-reading, with the two motive slots and
    the external context openings included in the computed displacement. -/
theorem read_variable {first last : Scope.{u}} (chain : ScopeChain first last) (source target : Host.{u})
    {slot : Nat} {value : Value first.total} (found : RawTerm.elaborate source first (.variable slot) = some value) :
    RawTerm.elaborate target last (.variable (slot + chain.offset)) = some (chain.weaken value) := by
  change last.locals[slot + chain.offset]? = _
  rw [chain.lookup, show first.locals[slot]? = some value from found]
  rfl

/-- Compare old and new retained members by their full erased name, even
    when there were several distinct binder openings on the route. -/
theorem erase_member {first last : Scope.{u}} (chain : ScopeChain first last)
    {value : Value first.total} {code : Map first.total russellUniverse.{u}} {member : MemberAt code}
    (found : value.eraseCore = some (.member code member)) :
    ∃ (name : Map last.total russellUniverse.{u}) (next : MemberAt name),
      (chain.weaken value).eraseCore = some (.member name next) ∧ MemberChart chain.map member next := by
  induction chain with
  | stay => exact ⟨_, _, found, rfl, rfl⟩
  | under step rest ih =>
    obtain ⟨domain, intermediate, erased, before⟩ := eraseCore_weaken_member step.map found
    obtain ⟨name, next, read, after⟩ := ih erased
    exact ⟨name, next, read, after.code_exact.trans (congrArg rest.map.thenMap before.code_exact),
      after.observed.trans (congrArg rest.map.thenMap before.observed)⟩

end ScopeChain

private abbrev ChildScope (scope : Scope.{u}) := (next : Scope.{u}) × ScopeChain scope next

private def memberMotive (host : Host.{u}) (scope : Scope.{u}) (code point : RawTerm) : Option (ChildScope scope) :=
  (readCenter host scope code point).map fun start => ⟨start.opened, .under (ScopeWeakening.motive scope start.binder) (.stay _)⟩

private def codeMotive (host : Host.{u}) (scope : Scope.{u}) (point : RawTerm) : Option (ChildScope scope) :=
  (RawTerm.code host scope point).map fun start =>
    let binder := Binder.codes start.name
    ⟨scope.underMotive binder, .under (ScopeWeakening.motive scope binder) (.stay _)⟩

/-- All indexing is supplied by the original `children` list. This
    decision supplies only the genuine scope changes on those edges. -/
private def enter (host : Host.{u}) (scope : Scope.{u}) : RawTerm → Nat → Option (ChildScope scope)
  | .memberJ code point _ _ _ _, 2 | .memberBeta code point _ _, 2 => memberMotive host scope code point
  | .codeJ point _ _ _ _, 1 | .codeBeta point _ _, 1 => codeMotive host scope point
  | .infinitaryProduct token _, 0 =>
    (host.external.type scope.base token).map fun domain =>
      ⟨scope.underExternal domain, .under (ScopeWeakening.external scope domain) (.stay _)⟩
  | _, _ => some ⟨scope, .stay scope⟩

abbrev Address := List Nat

structure Located (origin : Scope.{u}) where
  scope : Scope.{u}
  source : RawTerm
  opened : ScopeChain origin scope

namespace Located

def thenOpen {origin : Scope.{u}} (first : Located origin) (next : Located first.scope) : Located origin :=
  ⟨next.scope, next.source, first.opened.append next.opened⟩

theorem thenOpen_assoc {origin : Scope.{u}} (first : Located origin) (next : Located first.scope)
    (last : Located next.scope) : (first.thenOpen next).thenOpen last = first.thenOpen (next.thenOpen last) :=
  congrArg (Located.mk last.scope last.source) (first.opened.append_assoc next.opened last.opened)

end Located

/-- Follow a numerical address through the actual original syntax. At a
    motive or external product body, check the binder's independent premises. -/
def locate (host : Host.{u}) : (origin : Scope.{u}) → RawTerm → Address → Option (Located origin)
  | scope, source, [] => some ⟨scope, source, .stay scope⟩
  | scope, source, slot :: rest =>
    match (children source)[slot]? with
    | none => none
    | some child => do
      let entered ← enter host scope source slot
      let reached ← locate host entered.1 child rest
      return (⟨entered.1, child, entered.2⟩ : Located scope).thenOpen reached

def selected (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (address : Address) :
    Option ((reached : Located scope) × Value reached.scope.total) := do
  let reached ← locate host scope source address
  let value ← RawTerm.elaborate host reached.scope reached.source
  return ⟨reached, value⟩

theorem locate_append (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (first next : Address) :
    locate host scope source (first ++ next) =
      (locate host scope source first).bind (fun node => (locate host node.scope node.source next).map node.thenOpen) := by
  induction first generalizing scope source with
  | nil =>
    simp only [List.nil_append, locate, Option.bind_some]
    cases locate host scope source next <;> rfl
  | cons slot rest ih =>
    simp only [List.cons_append, locate]
    cases raw : (children source)[slot]? with
    | none => rfl
    | some child =>
      cases current : enter host scope source slot with
      | none => rfl
      | some entered =>
        simp only [Option.bind_eq_bind, Option.bind_some, ih]
        cases find : locate host entered.fst child rest with
        | none => rfl
        | some middle =>
          let head : Located scope := ⟨entered.1, child, entered.2⟩
          change (((locate host middle.scope middle.source next).map middle.thenOpen).bind fun reached =>
            some (head.thenOpen reached)) = (locate host middle.scope middle.source next).map (head.thenOpen middle).thenOpen
          cases follows : locate host middle.scope middle.source next with
          | none => rfl
          | some last => exact congrArg some (Located.thenOpen_assoc head middle last).symm

theorem selected_at {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {address : Address}
    {node : Located scope} {value : Value node.scope.total}
    (atNode : locate host scope source address = some node)
    (atValue : RawTerm.elaborate host node.scope node.source = some value) :
    selected host scope source address = some ⟨node, value⟩ := by
  unfold selected
  rw [atNode]
  change (RawTerm.elaborate host node.scope node.source).bind _ = _
  rw [atValue]
  rfl

/-- An occurrence of a shifted ancestor variable reads the actually
    inherited member and its full universal chart at the selected address. -/
theorem ancestor_member_at {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {node : Located origin} {slot : Nat} {before : Value origin.total}
    {code : Map origin.total russellUniverse.{u}} {member : MemberAt code}
    (located : locate host origin root address = some node)
    (uses : node.source = .variable (slot + node.opened.offset))
    (oldRead : RawTerm.elaborate host origin (.variable slot) = some before)
    (oldMember : before.eraseCore = some (.member code member)) :
    ∃ (shiftedCode : Map node.scope.total russellUniverse.{u}) (shifted : MemberAt shiftedCode),
      selected host origin root address = some ⟨node, node.opened.weaken before⟩ ∧
      (node.opened.weaken before).eraseCore = some (.member shiftedCode shifted) ∧
      MemberChart node.opened.map member shifted := by
  obtain ⟨name, next, erased, chart⟩ := node.opened.erase_member oldMember
  have found := node.opened.read_variable host host oldRead
  exact ⟨name, next, selected_at located (uses.symm ▸ found), erased, chart⟩

theorem member_motive_at {host : Host.{u}} {scope : Scope.{u}} {code point motive method endpoint path : RawTerm}
    (center : Center host scope code point) : locate host scope (.memberJ code point motive method endpoint path) [2] =
      some ⟨center.opened, motive, .under (ScopeWeakening.motive scope center.binder) (.stay _)⟩ := by
  rw [locate]
  change (memberMotive host scope code point).bind _ = _
  rw [memberMotive, readCenter_replays center]
  rfl

/-- Expose the two actual operand addresses and the typed cut, including
    when the written argument is itself a checked J occurrence. -/
theorem positive_children {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {address : Address}
    {node : Located scope} {function argument : RawTerm} {value : Value node.scope.total}
    (atNode : locate host scope source address = some node)
    (shape : node.source = .positiveApply function argument)
    (checked : RawTerm.elaborate host node.scope node.source = some value) :
    ∃ fn actual,
      selected host scope source (address ++ [0]) = some ⟨⟨node.scope, function, node.opened.append (.stay _)⟩, fn⟩ ∧
      selected host scope source (address ++ [1]) = some ⟨⟨node.scope, argument, node.opened.append (.stay _)⟩, actual⟩ ∧
      Value.positiveApply host.identity fn actual = some value := by
  rw [shape] at checked
  obtain ⟨fn, actual, fnRead, argRead, cut⟩ := (RawTerm.positive_apply_iff host node.scope _ _ _).mp checked
  refine ⟨fn, actual, selected_at ?_ fnRead, selected_at ?_ argRead, cut⟩
  · rw [locate_append, atNode]
    change (locate host node.scope node.source [0]).map node.thenOpen = _
    rw [shape]
    rfl
  · rw [locate_append, atNode]
    change (locate host node.scope node.source [1]).map node.thenOpen = _
    rw [shape]
    rfl

/-- Equality at the same retained typed address includes equality of its
    scope, value and binder history. It needs no equality test on raw texts. -/
theorem selected_same {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {address : Address}
    {first next : (reached : Located scope) × Value reached.scope.total}
    (atFirst : selected host scope source address = some first)
    (atNext : selected host scope source address = some next) : first = next :=
  Option.some.inj (atFirst.symm.trans atNext)

/-- The full accepted elimination is retained at its actual source node. -/
structure MemberJNode (host : Host.{u}) {origin : Scope.{u}} (node : Located origin) where
  domain : RawTerm
  point : RawTerm
  motive : RawTerm
  method : RawTerm
  endpoint : RawTerm
  proof : RawTerm
  form : node.source = .memberJ domain point motive method endpoint proof
  checked : Elimination host node.scope domain point motive method endpoint proof

def readJNode (host : Host.{u}) {origin : Scope.{u}} : (node : Located origin) → Option (MemberJNode host node)
  | ⟨scope, .memberJ domain point motive method endpoint proof, _⟩ =>
    (readMemberJ host scope domain point motive method endpoint proof).map fun checked =>
      ⟨domain, point, motive, method, endpoint, proof, rfl, checked⟩
  | _ => none

theorem readJNode_replays {host : Host.{u}} {origin : Scope.{u}} {node : Located origin}
    (chosen : MemberJNode host node) : readJNode host node = some chosen := by
  rcases node with ⟨scope, source, opened⟩
  rcases chosen with ⟨domain, point, motive, method, endpoint, proof, form, checked⟩
  change source = .memberJ domain point motive method endpoint proof at form
  subst source
  change (readMemberJ host scope domain point motive method endpoint proof).map _ = _
  rw [checked.replays]
  rfl

namespace MemberJNode

variable {host : Host.{u}} {origin : Scope.{u}} {node : Located origin} (chosen : MemberJNode host node)

theorem checks : RawTerm.elaborate host node.scope node.source = some chosen.checked.output := by
  rw [chosen.form]
  exact chosen.checked.checks

/-- Interoperability with any native chart using the typed original
    center. The checker uniquely determines that center at this address. -/
def atCenter (center : Center host node.scope chosen.domain chosen.point) :
    JRead host node.scope center.start chosen.motive chosen.method chosen.endpoint chosen.proof :=
  let equal := Option.some.inj ((readCenter_replays chosen.checked.center).symm.trans (readCenter_replays center))
  equal ▸ chosen.checked.call

end MemberJNode

abbrev StoredJ (host : Host.{u}) (origin : Scope.{u}) := (node : Located origin) × MemberJNode host node

def readMemberJAt (host : Host.{u}) (origin : Scope.{u}) (root : RawTerm) (address : Address) :
    Option (StoredJ host origin) := do
  let node ← locate host origin root address
  (readJNode host node).map fun result => ⟨node, result⟩

theorem readMemberJAt_replays {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {stored : StoredJ host origin} (found : locate host origin root address = some stored.1) :
    readMemberJAt host origin root address = some stored := by
  rcases stored with ⟨node, checked⟩
  unfold readMemberJAt
  rw [found]
  change (readJNode host node).map _ = _
  rw [readJNode_replays checked]
  rfl

theorem memberJ_at_of_source {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {node : Located origin} {domain point motive method endpoint proof : RawTerm} {result : Value node.scope.total}
    (located : locate host origin root address = some node)
    (form : node.source = .memberJ domain point motive method endpoint proof)
    (checked : RawTerm.elaborate host node.scope node.source = some result) :
    ∃ stored : MemberJNode host node, readMemberJAt host origin root address = some ⟨node, stored⟩ ∧
      stored.checked.output = result := by
  rw [form] at checked
  obtain ⟨accepted, _, output⟩ := memberJ_exact.mp checked
  let stored : MemberJNode host node := ⟨domain, point, motive, method, endpoint, proof, form, accepted⟩
  exact ⟨stored, readMemberJAt_replays (stored := ⟨node, stored⟩) located, output⟩

/-- Shared uses of one retained typed occurrence select identical kernel
    data, including the checked proof and opened motive. -/
theorem same_retained_call {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {first next : StoredJ host origin}
    (readFirst : readMemberJAt host origin root address = some first)
    (readNext : readMemberJAt host origin root address = some next) : first = next :=
  Option.some.inj (readFirst.symm.trans readNext)

private theorem read_lookup {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {stored : StoredJ host origin} (read : readMemberJAt host origin root address = some stored) :
    locate host origin root address = some stored.1 := by
  obtain ⟨node, reached, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨data, _, rfl⟩ := Option.map_eq_some_iff.mp read
  exact reached

theorem stored_reads {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {stored : StoredJ host origin} (read : readMemberJAt host origin root address = some stored) :
    selected host origin root address = some ⟨stored.1, stored.2.checked.output⟩ :=
  selected_at (read_lookup read) stored.2.checks

/-- A checked positive cut retains the exact elimination plugged into
    its written argument address. -/
theorem positive_j_argument {host : Host.{u}} {origin : Scope.{u}} {root : RawTerm} {address : Address}
    {node : Located origin} {function domain point motive method endpoint proof : RawTerm}
    {value : Value node.scope.total} (located : locate host origin root address = some node)
    (shape : node.source = .positiveApply function (.memberJ domain point motive method endpoint proof))
    (checked : RawTerm.elaborate host node.scope node.source = some value) :
    ∃ (supplied : Value node.scope.total) (stored : MemberJNode host ⟨node.scope, .memberJ domain point motive method endpoint proof,
        node.opened.append (.stay _)⟩),
      selected host origin root (address ++ [0]) = some ⟨⟨node.scope, function, node.opened.append (.stay _)⟩, supplied⟩ ∧
      readMemberJAt host origin root (address ++ [1]) = some ⟨_, stored⟩ ∧
      Value.positiveApply host.identity supplied stored.checked.output = some value := by
  obtain ⟨functionValue, argumentValue, functionAt, argumentAt, cut⟩ := positive_children located shape checked
  obtain ⟨argumentNode, found, rest⟩ := Option.bind_eq_some_iff.mp argumentAt
  obtain ⟨selectedValue, argumentRead, same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  obtain ⟨stored, read, output⟩ := memberJ_at_of_source found rfl argumentRead
  exact ⟨functionValue, stored, functionAt, read, output.symm ▸ cut⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsScopedOccurrences
