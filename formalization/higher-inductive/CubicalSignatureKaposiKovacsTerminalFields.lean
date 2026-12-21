import CubicalSignatureKaposiKovacsExternalAtlas
import CubicalSignatureKaposiKovacsDisplayedUniverse
import CubicalSignatureBoundUniverseReplay
import CubicalSignatureLexicalChartReindex
import CubicalNaturalLineEquivalence

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalFields

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term LargePathAt Synthesized)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (codePathLine)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (Branch Choices branchChart terminalAt readChoice)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open SignatureLexicalChartReindex (decodedMap_observe)

universe u m

noncomputable section

section Semantics

variable {Γ Δ : Context.{u}}

/-- A universe field specifies the family classified by its actual
    code. Decoding preserves the chosen uniform composition. -/
def universeFamily (code : Term Γ russellUniverse.{u}) : Fibrant.{u + 1,u} Γ :=
  Russell.decodeFibrant code.name

theorem universeFamily_classifies (code : Term Γ russellUniverse.{u}) :
    (universeFamily code).classify = code.name :=
  Russell.classify_decodeFibrant code.name

theorem universeFamily_restrict (code : Term Γ russellUniverse.{u}) (change : Map Δ Γ) :
    Russell.decodeFibrant (change.thenMap code.name) = (universeFamily code).reindex change :=
  (show Fibrant.{u + 1,u} russellUniverse.{u} from ⟨Russell.decoded, Russell.decodedKan⟩).reindex_compose code.name change |>.symm

private abbrev RussellFamily : Fibrant.{u + 1,u} russellUniverse.{u} :=
  ⟨Russell.decoded, Russell.decodedKan⟩

def ambientLine (line : NamedLine Γ russellUniverse.{u}) : NaturalTypeLine Γ russellUniverse.{u} :=
  ⟨line.value, line.natural⟩

theorem ambientLine_endMap (line : NamedLine Γ russellUniverse.{u}) (side : Bool) :
    (ambientLine line).endMap side = line.endpoint side :=
  Map.equal_of_apply_eq fun parameter => line.end_at parameter side

private theorem endFamily (line : NamedLine Γ russellUniverse.{u}) (side : Bool) :
    (ambientLine line).endType RussellFamily side = Russell.decodeFibrant (line.endpoint side) :=
  congrArg RussellFamily.reindex (ambientLine_endMap line side)

/-- The whole code line induces an equivalence over its original
    argument context, with chosen extension of its homotopy fibres. -/
def equivalence (line : NamedLine Γ russellUniverse.{u}) :
    RelativeEquivalence (Russell.decodeFibrant (line.endpoint false)) (Russell.decodeFibrant (line.endpoint true)) :=
  (ambientLine line).equivalenceAt RussellFamily (endFamily line false) (endFamily line true)

def codeEquivalence {type : CodeIdentity Γ} (proof : LargePathAt type) :
    RelativeEquivalence (Russell.decodeFibrant type.first) (Russell.decodeFibrant type.next) :=
  equivalence (SignatureLexical.largeLine type proof)

private def includeEnd (line : NamedLine Γ russellUniverse.{u}) (side : Bool) :
    FamilyMap (Russell.decodeFibrant (line.endpoint side)).family.projection Russell.decoded.projection
      ((ambientLine line).endMap side) :=
  (ambientLine line).includeEndpoint RussellFamily side (endFamily line side)

private theorem includeEnd_value (line : NaturalTypeLine Γ russellUniverse.{u}) (side : Bool)
    (code : Map Γ russellUniverse.{u}) (same : line.endMap side = code) :
    (line.includeEndpoint RussellFamily side (congrArg RussellFamily.reindex same)).value =
      (Russell.decoded.reindexFamilyMap code).value := by
  cases same
  rfl

private theorem includeEnd_exact (line : NamedLine Γ russellUniverse.{u}) (side : Bool) :
    (includeEnd line side).value = (Russell.decoded.reindexFamilyMap (line.endpoint side)).value :=
  includeEnd_value (ambientLine line) side (line.endpoint side) (ambientLine_endMap line side)

open BoundSides (CubeSub)

private theorem transport_cap {d : Nat} {line shifted : russellUniverse.{u}.At (d + 1)} (sameLine : line = shifted)
    {cap next : Russell.decoded.{u}.total.At d} (same : cap = next)
    (firstAt : Russell.decoded.projection.apply cap = russellUniverse.restrict line (CubeSub.close false))
    (nextAt : Russell.decoded.projection.apply next = russellUniverse.restrict shifted (CubeSub.close false)) :
    Russell.decodedKan.lineForward line cap firstAt = Russell.decodedKan.lineForward shifted next nextAt := by
  cases sameLine
  cases same
  rfl

/-- The forward field is exactly transport in the given complete line,
    with its original endpoint inclusions. -/
theorem equivalence_transports (line : NamedLine Γ russellUniverse.{u}) {d : Nat}
    (member : (Russell.decodeFibrant (line.endpoint false)).family.total.At d) :
    ((Russell.decoded.reindexFamilyMap (line.endpoint true)).value).apply ((equivalence line).forward.value.apply member) =
      Russell.decodedKan.lineForward (line.value member.1)
        (((Russell.decoded.reindexFamilyMap (line.endpoint false)).value).apply member)
        (((Russell.decoded.reindexFamilyMap (line.endpoint false)).over member).trans
          (line.end_at member.1 false).symm) := by
  have moved := (ambientLine line).equivalenceAt_transport RussellFamily (endFamily line false) (endFamily line true) member
  change (includeEnd line true).value.apply ((equivalence line).forward.value.apply member) =
    Russell.decodedKan.lineForward (line.value member.1) ((includeEnd line false).value.apply member)
      ((includeEnd line false).over member) at moved
  have upper := congrArg (fun map => map.apply ((equivalence line).forward.value.apply member)) (includeEnd_exact line true)
  have lower := congrArg (fun map => map.apply member) (includeEnd_exact line false)
  exact upper.symm.trans (moved.trans (transport_cap rfl lower _ _))

/-- Contextual substitution in the whole line commutes with forward
    transport at the two actual decoded endpoint families. -/
theorem equivalence_forward_restrict (line : NamedLine Γ russellUniverse.{u}) (change : Map Δ Γ) :
    (equivalence (line.substitute change)).forward.value.thenMap (SignatureLexical.decodedMap change (line.endpoint true)).value =
      (SignatureLexical.decodedMap change (line.endpoint false)).value.thenMap (equivalence line).forward.value := by
  let lower := SignatureLexical.decodedMap change (line.endpoint false)
  let upper := SignatureLexical.decodedMap change (line.endpoint true)
  let old := equivalence line
  let next := equivalence (line.substitute change)
  apply Map.equal_of_apply_eq
  intro d member
  let source := lower.value.apply member
  let shifted := next.forward.value.apply member
  apply (Russell.decoded.reindexLift (line.endpoint true)).ext
  · exact (upper.over shifted).trans ((congrArg change.apply (next.forward.over member)).trans
      ((old.forward.over source).trans (lower.over member)).symm)
  · have upperName := congrArg (fun map => map.apply shifted) (decodedMap_observe change (line.endpoint true))
    have lowerName := congrArg (fun map => map.apply member) (decodedMap_observe change (line.endpoint false))
    have wholeLine : (line.substitute change).value member.1 = line.value source.1 :=
      congrArg line.value (lower.over member).symm
    exact upperName.trans ((equivalence_transports (line.substitute change) member).trans
      ((transport_cap wholeLine lowerName.symm _ _).trans (equivalence_transports line source).symm))

end Semantics

section Routes

open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureKaposiKovacsConstructorBoundaryBridge (checkedTypeRecipe)

variable {host : Host.{u}} {scope : Scope.{u}} {B : Context.{u}}

/-- A native terminal is a family, a decoded section, or a line
    between families. The two product rules only introduce binders. -/
inductive Leaf (host : Host.{u}) (scope : Scope.{u}) : RawType → TypeForm scope.total → Type (u + 2) where
  | sort : Leaf host scope .typeUniverse .universeType
  | member {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
      (checked : RawTerm.code host scope source = some code) : Leaf host scope (.decode source) (.decoded code)
  | codeIdentity {first next : RawTerm} {left right : Term scope.total russellUniverse.{u}}
      (firstChecked : RawTerm.code host scope first = some left)
      (nextChecked : RawTerm.code host scope next = some right) :
      Leaf host scope (.codeIdentity first next) (.codeIdentity left right)

def leafAt : ∀ {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
    (recipe : Recipe host scope written formed) (chart : Map B scope.base) (choice : Choices.{u,m} recipe chart),
    let final := terminalAt recipe chart choice
    Leaf host final.scope final.written final.type
  | _, _, _, .universeType _, _, _ => .sort
  | _, _, _, .decoded read, _, _ => .member read
  | _, _, _, .identity first next, _, _ => .codeIdentity first next
  | _, _, _, .positive _ tail, chart, choice => leafAt tail chart choice
  | _, _, _, .external (domain := domain) _ tail, chart, choice =>
    let chosen : (branch : Branch.{u,m} host chart domain) × Choices tail (branchChart host chart domain branch) := choice
    leafAt tail (branchChart host chart domain chosen.1) chosen.2

variable {written : RawType} {formed : TypeForm scope.total}
  (recipe : Recipe host scope written formed) (chart : Map B scope.base)

/-- The terminal route is indexed by the actual host-selected tag
    tape and stores both the native recipe and its terminal class. -/
structure Selected (tokens : List Nat) where
  choice : Choices.{u,m} recipe chart
  read : readChoice.{u,m} recipe chart tokens = some choice
  leaf : let final := terminalAt recipe chart choice
    Leaf host final.scope final.written final.type

def readTerminal (tokens : List Nat) : Option (Selected.{u,m} recipe chart tokens) :=
  (readChoice.{u,m} recipe chart tokens).attach.map fun selected =>
    ⟨selected.val, selected.property, leafAt recipe chart selected.val⟩

theorem readTerminal_replays {tokens : List Nat} {choice : Choices.{u,m} recipe chart}
    (read : readChoice.{u,m} recipe chart tokens = some choice) :
    readTerminal recipe chart tokens = some ⟨choice, read, leafAt recipe chart choice⟩ := by
  unfold readTerminal
  rw [Option.attach_eq_some _ ⟨choice, read⟩]
  rfl

theorem readTerminal_rejects (tokens : List Nat) :
    readTerminal.{u,m} recipe chart tokens = none ↔ readChoice.{u,m} recipe chart tokens = none := by
  rw [readTerminal, Option.map_eq_none_iff, Option.attach_eq_none_iff]

/-- The complete terminal router can start from the independent
    native derivation. It does not interpret an unchecked tag. -/
def readTypedTerminal (checked : TypeDerives host scope written formed) (tokens : List Nat) :
    Option (Selected.{u,m} (checkedTypeRecipe checked) chart tokens) :=
  readTerminal (checkedTypeRecipe checked) chart tokens

end Routes

section Generic

variable {host : Host.{u}} (scope : Scope.{u})

abbrev genericUniverse := SignatureKaposiKovacsDisplayedUniverse.genericCode scope

/-- The actual generic universe field reads as a code and determines
    its classified small family, rather than an ordinary decoded point. -/
theorem generic_universe_reads :
    (RawTerm.elaborate host (scope.bind .universeType) (.variable 0)).bind Value.eraseCore =
      some (.code (genericUniverse scope)) := rfl

variable (first next : Term scope.total russellUniverse.{u})

private abbrev PathType := TypeAt.here (TypeForm.codeIdentity first next)

/-- Read the generic proof of the whole large identity field, in
    the actual native context after the declaration has been bound. -/
def genericCodeLine : NamedLine (scope.bind (.codeIdentity first next)).total russellUniverse.{u} :=
  let type := PathType scope first next
  codePathLine (type.atCurrent.projection.thenMap type.parameters) ⟨first.name, next.name⟩
    (Value.boundTerm type) (Value.boundTerm_over type)

theorem generic_codeIdentity_reads :
    (RawTerm.elaborate host (scope.bind (.codeIdentity first next)) (.variable 0)).bind Value.eraseCore =
      some (.codePath (genericCodeLine scope first next).codeIdentity (namedCodeProof (genericCodeLine scope first next))) := rfl

theorem generic_codeIdentity_endpoints (side : Bool) :
    (genericCodeLine scope first next).endpoint side =
      ((PathType scope first next).atCurrent.projection.thenMap (PathType scope first next).parameters).thenMap
        (if side then next.name else first.name) := by
  cases side <;> rfl

theorem generic_codeIdentity_equivalence :
    codeEquivalence (namedCodeProof (genericCodeLine scope first next)) = equivalence (genericCodeLine scope first next) := by
  have same {before after : NamedLine (scope.bind (.codeIdentity first next)).total russellUniverse.{u}}
      (named : before = after) : HEq (equivalence before) (equivalence after) := by
    cases named
    rfl
  exact eq_of_heq (same (namedCodeProof_reads (genericCodeLine scope first next)))

/-- An ordinary small constructor erases to a member. The original
    universe and large identity variables have different native views. -/
theorem generic_universe_not_member {code : Map (scope.bind .universeType).total russellUniverse.{u}}
    {member : SignatureSurface.MemberAt code} :
    (RawTerm.elaborate host (scope.bind .universeType) (.variable 0)).bind Value.eraseCore ≠ some (.member code member) := by
  rw [generic_universe_reads]
  intro impossible
  cases impossible

theorem generic_codeIdentity_not_member
    {code : Map (scope.bind (.codeIdentity first next)).total russellUniverse.{u}}
    {member : SignatureSurface.MemberAt code} :
    (RawTerm.elaborate host (scope.bind (.codeIdentity first next)) (.variable 0)).bind Value.eraseCore ≠
      some (.member code member) := by
  rw [generic_codeIdentity_reads]
  intro impossible
  cases impossible

end Generic

section Materialized

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}

/-- The terminal case determines the erasure view of the newly bound
    generic field. This is the original scope's actual variable zero. -/
def Leaf.native : Leaf host scope written formed → Synthesized (scope.bind formed).total
  | .sort => .code (genericUniverse scope)
  | .member (code := code) _ =>
    let type := TypeAt.here (.decoded code)
    let parameter := type.atCurrent.projection.thenMap type.parameters
    let member := SignatureLexical.member parameter code.name (Value.boundTerm type).name (Value.boundTerm_over type)
    .member (parameter.thenMap code.name) member
  | .codeIdentity (left := first) (right := next) _ _ =>
    let line := genericCodeLine scope first next
    .codePath line.codeIdentity (namedCodeProof line)

theorem Leaf.native_reads (leaf : Leaf host scope written formed) :
    (RawTerm.elaborate host (scope.bind formed) (.variable 0)).bind Value.eraseCore = some leaf.native := by
  cases leaf <;> rfl

/-- The small section interpretation applies to decoded terms. A
    universe term classifies a family and a large identity gives an
    equivalence of its two endpoint families over the same context. -/
inductive Realization {Γ : Context.{u}} : Synthesized Γ → Type (u + 2) where
  | sort (code : Term Γ russellUniverse.{u}) (family : Fibrant.{u + 1,u} Γ)
      (classifies : family.classify = code.name) : Realization (.code code)
  | member {code : Map Γ russellUniverse.{u}} (member : SignatureSurface.MemberAt code) : Realization (.member code member)
  | codeIdentity {type : CodeIdentity Γ} (proof : LargePathAt type)
      (realized : RelativeEquivalence (Russell.decodeFibrant type.first) (Russell.decodeFibrant type.next)) :
      Realization (.codePath type proof)

def realize {Γ : Context.{u}} : (native : Synthesized Γ) → Realization native
  | .code code => .sort code (universeFamily code) (universeFamily_classifies code)
  | .member _ member => .member member
  | .codePath _ proof => .codeIdentity proof (codeEquivalence proof)

variable {B : Context.{u}} {recipe : Recipe host scope written formed} {chart : Map B scope.base}
  {tokens : List Nat} (selected : Selected.{u,m} recipe chart tokens)

/-- Each branch chosen by the original host tape has the appropriate
    semantic model field at the exact native bound local. -/
theorem Selected.realizes :
    let terminal := terminalAt recipe chart selected.choice
    ∃ native : Synthesized (terminal.scope.bind terminal.type).total,
      (RawTerm.elaborate host (terminal.scope.bind terminal.type) (.variable 0)).bind Value.eraseCore = some native ∧
        Nonempty (Realization native) :=
  ⟨selected.leaf.native, selected.leaf.native_reads, ⟨realize selected.leaf.native⟩⟩

end Materialized

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsTerminalFields
