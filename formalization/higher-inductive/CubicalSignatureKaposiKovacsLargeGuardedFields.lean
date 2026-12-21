import CubicalSignatureKaposiKovacsTerminalSpines
import CubicalSignatureDeclaredVariableReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsLargeGuardedFields

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeAt TypeForm)
open SignatureDeclaredVariableReplay (hereMap hereLift)
open SignatureKaposiKovacsTerminalSpines (Cursor Section)
open SignatureLargeApplication (codePathLine)
open BoundSides (CubeSub)

universe u v

noncomputable section

variable {A X Y : Context.{u}} {formed : TypeForm A} {change : Map X A}

/-- A field realization is a natural map into the original native
    formation over its specified argument substitution. -/
structure Graph (formed : TypeForm A) (change : Map X A) where
  value : Map X formed.formed.total
  over : value.thenMap formed.formed.projection = change

namespace Graph

theorem ext {first next : Graph formed change} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def pull (graph : Graph formed change) (along : Map Y X) : Graph formed (along.thenMap change) :=
  ⟨along.thenMap graph.value, congrArg along.thenMap graph.over⟩

def ofSection (sectionValue : Section X formed) : Graph formed sectionValue.parameter :=
  ⟨sectionValue.term.name, Map.equal_of_apply_eq sectionValue.over⟩

def generic (formed : TypeForm A) : Graph formed (TypeAt.here formed).atCurrent.projection :=
  ⟨(hereMap formed).value, Map.equal_of_apply_eq (hereMap formed).over⟩

set_option hygiene false in
local notation "Bind" => (TypeAt.here formed).atCurrent

/-- The graph names the unique lift into the literal native binder,
    whose total is the actual new scope used by the checker. -/
def lift (graph : Graph formed change) : Map X (Bind).total where
  apply point := (hereLift formed).lift (change.apply point) (graph.value.apply point)
    (congrArg (fun map => map.apply point) graph.over)
  natural point sub := by
    apply (hereLift formed).ext
    · calc
        _ = A.restrict (change.apply point) sub :=
          ((Bind).projection.natural _ sub).symm.trans
            (congrArg (fun base => A.restrict base sub) ((hereLift formed).lift_parameter _ _ _))
        _ = change.apply (X.restrict point sub) := change.natural point sub
        _ = _ := ((hereLift formed).lift_parameter _ _ _).symm
    · calc
        _ = formed.formed.total.restrict (graph.value.apply point) sub :=
          ((hereMap formed).value.natural _ sub).symm.trans
            (congrArg (fun term => formed.formed.total.restrict term sub) ((hereLift formed).lift_value _ _ _))
        _ = graph.value.apply (X.restrict point sub) := graph.value.natural point sub
        _ = _ := ((hereLift formed).lift_value _ _ _).symm

theorem lift_over (graph : Graph formed change) : graph.lift.thenMap (Bind).projection = change :=
  Map.equal_of_apply_eq fun _ => (hereLift formed).lift_parameter _ _ _

theorem lift_value (graph : Graph formed change) : graph.lift.thenMap (hereMap formed).value = graph.value :=
  Map.equal_of_apply_eq fun _ => (hereLift formed).lift_value _ _ _

theorem lift_unique (graph : Graph formed change) (other : Map X (Bind).total)
    (over : other.thenMap (Bind).projection = change) (names : other.thenMap (hereMap formed).value = graph.value) :
    other = graph.lift := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (hereLift formed).ext
  · exact (congrArg (fun map => map.apply point) (over.trans graph.lift_over.symm))
  · exact (congrArg (fun map => map.apply point) (names.trans graph.lift_value.symm))

theorem lift_pull (graph : Graph formed change) (along : Map Y X) :
    (graph.pull along).lift = along.thenMap graph.lift :=
  ((graph.pull along).lift_unique (along.thenMap graph.lift)
    (congrArg along.thenMap graph.lift_over) (congrArg along.thenMap graph.lift_value)).symm

theorem generic_lift (formed : TypeForm A) : (generic formed).lift = Map.identityMap (TypeAt.here formed).atCurrent.total :=
  ((generic formed).lift_unique _ rfl rfl).symm

end Graph

/-- A guarded boundary provides a named section on its actual
    parameter context, including its projection to the original field. -/
structure Boundary (formed : TypeForm A) (change : Map X A) where
  context : Context.{u}
  along : Map context X
  expected : Graph formed (along.thenMap change)

namespace Boundary

def pull (boundary : Boundary formed change) (along : Map Y X) : Boundary formed (along.thenMap change) where
  context := boundary.along.pullback along
  along := boundary.along.pullbackProjection along
  expected := {
    value := (boundary.along.pullbackForget along).thenMap boundary.expected.value
    over := by
      apply Map.equal_of_apply_eq
      intro d point
      exact (congrArg (fun map => map.apply ((boundary.along.pullbackForget along).apply point)) boundary.expected.over).trans
        (congrArg change.apply point.property) }

end Boundary

variable {Index : Type v}

def Satisfies (graph : Graph formed change) (boundaries : Index → Boundary formed change) : Prop :=
  ∀ address, (boundaries address).along.thenMap graph.value = (boundaries address).expected.value

theorem Satisfies.pull {graph : Graph formed change} {boundaries : Index → Boundary formed change}
    (satisfied : Satisfies graph boundaries) (along : Map Y X) :
    Satisfies (graph.pull along) (fun address => (boundaries address).pull along) := by
  intro address
  apply Map.equal_of_apply_eq
  intro d point
  have same := congrArg (fun map => map.apply (((boundaries address).along).pullbackForget along |>.apply point)) (satisfied address)
  exact (congrArg graph.value.apply point.property).symm.trans same

/-- Select the original candidate only when the named restrictions
    on all stipulated boundaries agree. This is a classical selector. -/
def choose (graph : Graph formed change) (boundaries : Index → Boundary formed change) :
    Option { selected : Graph formed change // selected = graph ∧ Satisfies selected boundaries } := by
  classical
  exact if admitted : Satisfies graph boundaries then some ⟨graph, rfl, admitted⟩ else none

theorem choose_iff (graph : Graph formed change) (boundaries : Index → Boundary formed change) :
    (choose graph boundaries).isSome ↔ Satisfies graph boundaries := by
  classical
  unfold choose
  split <;> simp_all

theorem choose_replays (graph : Graph formed change) (boundaries : Index → Boundary formed change)
    (checked : Satisfies graph boundaries) : choose graph boundaries = some ⟨graph, rfl, checked⟩ := by
  classical
  unfold choose
  rw [dite_eq_left checked]

theorem choose_pull (graph : Graph formed change) (boundaries : Index → Boundary formed change)
    (checked : (choose graph boundaries).isSome) (along : Map Y X) :
    (choose (graph.pull along) (fun address => (boundaries address).pull along)).isSome :=
  (choose_iff _ _).mpr (((choose_iff graph boundaries).mp checked).pull along)

section UniverseGraph

/-- A natural code map selects the actual section of the original
    universe formation over the specified argument substitution. -/
def universeGraph (change : Map X A) (code : Map X russellUniverse.{u}) : Graph .universeType change :=
  ⟨⟨fun point => ⟨change.apply point, code.apply point⟩,
    fun point sub => Sigma.ext (change.natural point sub) (heq_of_eq (code.natural point sub))⟩, rfl⟩

def universeName (graph : Graph (TypeForm.universeType (Γ := A)) change) : Map X russellUniverse.{u} :=
  graph.value.thenMap ⟨fun point => point.2, fun _ _ => rfl⟩

theorem universeName_graph (code : Map X russellUniverse.{u}) : universeName (universeGraph change code) = code := rfl

theorem universeGraph_name (graph : Graph (TypeForm.universeType (Γ := A)) change) :
    universeGraph change (universeName graph) = graph := by
  apply Graph.ext
  apply Map.equal_of_apply_eq
  intro degree point
  exact Sigma.ext (congrArg (fun map => map.apply point) graph.over).symm HEq.rfl

theorem universeGraph_pull (code : Map X russellUniverse.{u}) (along : Map Y X) :
    (universeGraph change code).pull along = universeGraph (along.thenMap change) (along.thenMap code) := rfl

end UniverseGraph

section CodeIdentityGraph

variable (first last : Term A russellUniverse.{u})

/-- A whole line with its actual prescribed endpoint maps is the
    semantic section datum for the large identity declaration. -/
structure MatchingLine (change : Map X A) where
  line : NamedLine X russellUniverse.{u}
  lower : line.endpoint false = change.thenMap first.name
  upper : line.endpoint true = change.thenMap last.name

namespace MatchingLine

variable {first last} (matched : MatchingLine first last change)

theorem ext {before after : MatchingLine first last change} (same : before.line = after.line) : before = after := by
  cases before
  cases after
  cases same
  rfl

/-- Install the whole line as a section in the original formed
    identity family, with no choice of a new path in its fibres. -/
def graph : Graph (.codeIdentity first last) change where
  value := {
    apply := fun point => ⟨change.apply point,
      ⟨⟨A.restrict (change.apply point) CubeSub.weaken, matched.line.value point⟩, rfl, fun side => by
        cases side
        · exact Sigma.ext (restrict_weaken_close A (change.apply point) false) (heq_of_eq
            ((matched.line.end_at point false).trans (congrArg (fun map => map.apply point) matched.lower)))
        · exact Sigma.ext (restrict_weaken_close A (change.apply point) true) (heq_of_eq
            ((matched.line.end_at point true).trans (congrArg (fun map => map.apply point) matched.upper)))⟩⟩
    natural := fun point sub =>
      Sigma.ext (change.natural point sub) (PathLine.Member.heq_value (change.natural point sub)
        (Sigma.ext ((restrict_weaken_lift A (change.apply point) sub).trans
          (congrArg (fun parameter => A.restrict parameter CubeSub.weaken) (change.natural point sub)))
          (heq_of_eq (matched.line.natural point sub)))) }
  over := rfl

end MatchingLine

def codeIdentityLine (graph : Graph (.codeIdentity first last) change) : MatchingLine first last change :=
  ⟨codePathLine change ⟨first.name, last.name⟩ (Term.named graph.value)
    (fun point => congrArg (fun map => map.apply point) graph.over), rfl, rfl⟩

private theorem line_ext {left right : NamedLine X russellUniverse.{u}} (values : @left.value = @right.value)
    (ends : left.endpoint = right.endpoint) : left = right := by
  cases left
  cases right
  cases values
  cases ends
  rfl

theorem codeIdentityLine_graph (matched : MatchingLine first last change) :
    codeIdentityLine first last matched.graph = matched := by
  apply MatchingLine.ext
  refine line_ext (left := (codeIdentityLine first last matched.graph).line) (right := matched.line) rfl ?_
  funext side
  cases side
  · exact matched.lower.symm
  · exact matched.upper.symm

theorem codeIdentityGraph_line (graph : Graph (.codeIdentity first last) change) :
    (codeIdentityLine first last graph).graph = graph := by
  apply Graph.ext
  apply Map.equal_of_apply_eq
  intro degree point
  have base : change.apply point = (graph.value.apply point).1 :=
    (congrArg (fun map => map.apply point) graph.over).symm
  apply Sigma.ext base
  apply PathLine.Member.heq_value base
  apply Sigma.ext
  · exact (congrArg (fun value => A.restrict value CubeSub.weaken) base).trans (graph.value.apply point).2.atLine.symm
  · rfl

def MatchingLine.pull (matched : MatchingLine first last change) (along : Map Y X) :
    MatchingLine first last (along.thenMap change) :=
  ⟨matched.line.substitute along, congrArg along.thenMap matched.lower, congrArg along.thenMap matched.upper⟩

theorem MatchingLine.graph_pull (matched : MatchingLine first last change) (along : Map Y X) :
    (matched.pull first last along).graph = matched.graph.pull along := rfl

end CodeIdentityGraph

section NativeAdmission

open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureBoundUniverseReplay (namedCodeProof universeCode)

/-- Guard tests can be run on an actual checked applied field, at its
    actual dependent argument map. -/
def chooseApplied {host : Host.{u}} {current : Scope.{u}} {source : RawTerm}
    (cursor : Cursor host current formed source)
    (boundaries : Index → Boundary formed cursor.sectionValue.parameter) :=
  choose (Graph.ofSection cursor.sectionValue) boundaries

/-- At an actual checked applied universe field, the guard selection
    retains the exact original code and its graph into the native binder. -/
theorem chooseApplied_universe {host : Host.{u}} {current : Scope.{u}} {source : RawTerm}
    (cursor : Cursor host current (.universeType (Γ := A)) source)
    (boundaries : Index → Boundary .universeType cursor.sectionValue.parameter)
    (satisfied : Satisfies (Graph.ofSection cursor.sectionValue) boundaries) :
    let graph := Graph.ofSection cursor.sectionValue
    chooseApplied cursor boundaries = some ⟨graph, rfl, satisfied⟩ ∧
      RawTerm.code host current source = some (universeCode cursor.sectionValue.term) ∧
        universeName graph = (universeCode cursor.sectionValue.term).name :=
  ⟨choose_replays (Graph.ofSection cursor.sectionValue) boundaries satisfied, cursor.universe_reads, rfl⟩

/-- At an actual checked applied code identity, the selected graph
    recovers precisely the original native proof of the complete line. -/
theorem chooseApplied_identity {host : Host.{u}} {current : Scope.{u}} {source : RawTerm}
    (first last : Term A russellUniverse.{u}) (cursor : Cursor host current (.codeIdentity first last) source)
    (boundaries : Index → Boundary (.codeIdentity first last) cursor.sectionValue.parameter)
    (satisfied : Satisfies (Graph.ofSection cursor.sectionValue) boundaries) :
    let graph := Graph.ofSection cursor.sectionValue
    let line := (codeIdentityLine first last graph).line
    chooseApplied cursor boundaries = some ⟨graph, rfl, satisfied⟩ ∧
      (RawTerm.elaborate host current source).bind Value.eraseCore = some (.codePath line.codeIdentity (namedCodeProof line)) :=
  ⟨choose_replays (Graph.ofSection cursor.sectionValue) boundaries satisfied, cursor.codeIdentity_reads first last⟩

/-- This describes the terminal of a declaration, irrespective of the
    number and order of its positive and external binders. -/
def LargeTerminal : RawType → Prop
  | .typeUniverse => True
  | .codeIdentity _ _ => True
  | .decode _ => False
  | .positiveProduct _ body => LargeTerminal body
  | .externalProduct _ body => LargeTerminal body

variable (host : Host.{u}) (scope : Scope.{u}) (written : RawType)

abbrev BoundaryPolicy :=
  ∀ (formed : TypeForm scope.total), RawType.elaborate host scope written = some formed →
    (address : Type v) × (address → Boundary formed (TypeAt.here formed).atCurrent.projection)

variable (policy : BoundaryPolicy.{u,v} host scope written)

/-- Keep the original successful formation and the guard check at
    the binder's genuine generic section. -/
structure AcceptedLarge where
  formed : TypeForm scope.total
  native : RawType.elaborate host scope written = some formed
  terminal : LargeTerminal written
  guards : Satisfies (Graph.generic formed) (policy formed native).2

def admitLarge : Option (AcceptedLarge host scope written policy) := by
  classical
  exact if terminal : LargeTerminal written then
    (RawType.elaborate host scope written).attach.bind fun formed =>
      (choose (Graph.generic formed.val) (policy formed.val formed.property).2).map fun ⟨_, same, guards⟩ =>
        ⟨formed.val, formed.property, terminal, same ▸ guards⟩
  else none

theorem admitLarge_replays (accepted : AcceptedLarge host scope written policy) :
    admitLarge host scope written policy = some accepted := by
  classical
  unfold admitLarge
  rw [dite_eq_left accepted.terminal, Option.attach_eq_some _ ⟨accepted.formed, accepted.native⟩, Option.bind_some]
  rw [choose_replays (Graph.generic accepted.formed) (policy accepted.formed accepted.native).2 accepted.guards]
  cases accepted
  rfl

theorem admitLarge_iff : (admitLarge host scope written policy).isSome ↔
    LargeTerminal written ∧ ∃ (formed : TypeForm scope.total) (native : RawType.elaborate host scope written = some formed),
      Satisfies (Graph.generic formed) (policy formed native).2 := by
  constructor
  · intro found
    let accepted := (admitLarge host scope written policy).get found
    exact ⟨accepted.terminal, accepted.formed, accepted.native, accepted.guards⟩
  · rintro ⟨terminal, formed, native, guards⟩
    exact Option.isSome_of_eq_some (admitLarge_replays host scope written policy ⟨formed, native, terminal, guards⟩)

end NativeAdmission

section MixedHistory

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDeclarativeTelescope (type_elaborate_iff)
open SignatureKaposiKovacsConstructorTelescopeBridge (Constructor Field)
open SignatureCompleteSignature (TypeHost)

universe m w

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (native : Host.{u}) {TermSyntax : Type w} (lexical : TypeHost.{u,w} TermSyntax) (translate : RawTerm → TermSyntax)

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
set_option hygiene false in
local notation "Ordinary" => Constructor (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)

/-- The mixed history binds every original native field. A checked
    ordinary request advances the actual guarded row stage. A checked
    large graph extends the native context at the same row stage. -/
inductive History : Scope.{u} → Stage → RawSignature → Scope.{u} → Stage → Type (max (u + 2) (m + 1) (v + 1) w) where
  | empty (scope : Scope.{u}) (stage : Stage) : History scope stage [] scope stage
  | ordinary {scope finish : Scope.{u}} {earlier terminal : Stage}
      {declaration : Ordinary} {rest : RawSignature} (decoded : ¬ LargeTerminal declaration.type)
      (field : Field native lexical translate scope earlier declaration)
      (tail : History field.nextScope field.nextStage rest finish terminal) :
      History scope earlier (declaration.type :: rest) finish terminal
  | large {scope finish : Scope.{u}} {earlier terminal : Stage} {first : RawType} {rest : RawSignature}
      {policy : BoundaryPolicy.{u,v} native scope first} (selected : AcceptedLarge native scope first policy)
      (tail : History (scope.bind selected.formed) earlier rest finish terminal) :
      History scope earlier (first :: rest) finish terminal

namespace History

variable {native lexical translate}

def fields : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature},
    History.{u,v,m,w} native lexical translate scope earlier written finish terminal → Fields native scope written
  | _, _, _, _, _, .empty scope _ => .empty scope
  | _, _, _, _, _, .ordinary _ field rest => .extend field.formed
      ((RawType.elaborate_iff native).mp (type_elaborate_iff.mpr field.type)) (fields rest)
  | _, _, _, _, _, .large selected rest => .extend selected.formed
      ((RawType.elaborate_iff native).mp selected.native) (fields rest)

def ordinaryChain : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature},
    History.{u,v,m,w} native lexical translate scope earlier written finish terminal → AdaptiveSequential.Chain earlier terminal
  | _, _, _, _, _, .empty _ _ => .nil
  | _, _, _, _, _, .ordinary _ field rest =>
    (AdaptiveSequential.Chain.snoc .nil ⟨field.request, field.guards⟩).concat (ordinaryChain rest)
  | _, _, _, _, _, .large _ rest => ordinaryChain rest

variable {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature}
  (history : History.{u,v,m,w} native lexical translate scope earlier written finish terminal)

theorem finish_exact : history.fields.finish = finish := by
  induction history with
  | empty => rfl
  | ordinary decoded field rest ih => exact ih
  | large selected rest ih => exact ih

include history in
/-- The mixed installation replays the original complete native
    source checker and the selected large declaration guard queries. -/
theorem native_replays : checkSignature native scope written = some finish :=
  (Fields.checks history.fields).trans (congrArg some history.finish_exact)

open SignatureKaposiKovacsTerminalHistory (InstalledField install)
open SignatureKaposiKovacsScopedConstructorNames (lexicalSlot)

private def retagInstalled {first next atRoot : Scope.{u}} {formed : TypeForm atRoot.total} {slot : Nat}
    (same : first = next) (field : InstalledField atRoot formed first slot) : InstalledField atRoot formed next slot :=
  same ▸ field

def installed (index : Fin written.length) : InstalledField (history.fields.locate index).scope
    (history.fields.locate index).formation finish (lexicalSlot index) :=
  retagInstalled history.finish_exact (install history.fields index)

end History

end MixedHistory

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsLargeGuardedFields
