import CubicalSignatureKaposiKovacsMemberIdentityReplay
import CubicalSignatureKaposiKovacsTerminalFields

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsCodeIdentityReplay

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term LargePathAt)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsScopedVariableReplay (Renaming code_iff_erase)
open SignatureKaposiKovacsMemberIdentityReplay (CodeReplay decodedIndex)
open SignatureKaposiKovacsTerminalFields
  (genericUniverse genericCodeLine generic_universe_reads generic_codeIdentity_reads generic_codeIdentity_endpoints)
open SignatureDeclaredVariableReplay (bindMap)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (declaredVariables respectsWeakening)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

variable {old next : Scope.{u}} (rename : Renaming old next)

/-- Advance an actual KK declaration with its selected Cartesian type chart. The fresh
    lexical variable retains its address, and inherited reads retain their given renaming. -/
def bindRenaming (first : TypeForm old.total) (last : TypeForm next.total)
    (formed : FormationChart rename.change first last) : Renaming (old.bind first) (next.bind last) where
  change := (bindMap first last rename.change formed.cartesian.map).value
  index := decodedIndex rename.index
  lookup := by
    intro slot value found
    cases slot with
    | zero =>
      have selected : Value.boundVariable (TypeAt.here first) = value := Option.some.inj found
      exact ⟨_, rfl, selected ▸ declaredVariables formed⟩
    | succ older =>
      let original := (ScopeWeakening.bind old first)
      let shifted := (ScopeWeakening.bind next last)
      change (old.bind first).locals[older + original.offset]? = _ at found
      rw [original.locals older] at found
      obtain ⟨initial, read, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨later, observed, names⟩ := rename.lookup read
      refine ⟨later.weaken shifted.map, ?_, respectsWeakening (bindMap first last rename.change formed.cartesian.map) names⟩
      change (next.bind last).locals[rename.index older + shifted.offset]? = _
      rw [shifted.locals, observed]
      rfl

variable (source target : Host.{u})

def bindUniverse : Renaming (old.bind .universeType) (next.bind .universeType) :=
  bindRenaming rename .universeType .universeType (.universe rename.change)

theorem raw_universe : RawType.elaborate target next .typeUniverse = some .universeType := rfl

theorem fresh_universe_code {host : Host.{u}} (scope : Scope.{u}) :
    RawTerm.code host (scope.bind .universeType) (.variable 0) = some (genericUniverse scope) :=
  code_iff_erase.mpr (generic_universe_reads scope)

include source target in
/-- Re-run the universe-field variable reader at the target declaration and retain its complete code name. -/
theorem universe_code_along : (genericUniverse next).name = (bindUniverse rename).change.thenMap (genericUniverse old).name := by
  obtain ⟨movedCode, checked, names⟩ := (bindUniverse rename).codeVariable source target (fresh_universe_code (host := source) old)
  have selected : genericUniverse next = movedCode := Option.some.inj ((fresh_universe_code (host := target) next).symm.trans checked)
  exact (congrArg Term.name selected).trans names

section CodeIdentity

variable (first last : Term old.total russellUniverse.{u}) (newFirst newLast : Term next.total russellUniverse.{u})
  (lower : newFirst.name = rename.change.thenMap first.name) (upper : newLast.name = rename.change.thenMap last.name)

def bindCodeIdentity : Renaming (old.bind (.codeIdentity first last)) (next.bind (.codeIdentity newFirst newLast)) :=
  bindRenaming rename _ _ (.codeIdentity rename.change lower upper)

include source target in
theorem whole_line_along : genericCodeLine next newFirst newLast =
    (genericCodeLine old first last).substitute (bindCodeIdentity rename first last newFirst newLast lower upper).change := by
  let opened := bindCodeIdentity rename first last newFirst newLast lower upper
  obtain ⟨moved, checked, related⟩ := opened.coreVariable source target (generic_codeIdentity_reads old first last)
  have chosen := Option.some.inj ((generic_codeIdentity_reads (host := target) next newFirst newLast).symm.trans checked)
  subst moved
  cases related with
  | line whole =>
    rw [namedCodeProof_reads, namedCodeProof_reads] at whole
    exact whole

include source target in
theorem line_endpoint_along (side : Bool) :
    (genericCodeLine next newFirst newLast).endpoint side =
      (bindCodeIdentity rename first last newFirst newLast lower upper).change.thenMap ((genericCodeLine old first last).endpoint side) :=
  congrArg (fun line : NamedLine (next.bind (.codeIdentity newFirst newLast)).total russellUniverse.{u} => line.endpoint side)
    (whole_line_along rename source target first last newFirst newLast lower upper)

end CodeIdentity

section EndpointVariables

variable {host : Host.{u}} (scope : Scope.{u}) (first last : Term scope.total russellUniverse.{u})
  {lowerSlot upperSlot : Nat}
  (lower : RawTerm.code host scope (.variable lowerSlot) = some first)
  (upper : RawTerm.code host scope (.variable upperSlot) = some last)

include lower upper in
/-- Both faces of the freshly read proof are the old independently checked variables,
    read again at their actual moved addresses after the declaration bind. -/
theorem bound_line_endpoint_variables (side : Bool) :
    ∃ checked, RawTerm.code host (scope.bind (.codeIdentity first last)) (.variable ((if side then upperSlot else lowerSlot) + 1)) = some checked ∧
      checked.name = (genericCodeLine scope first last).endpoint side := by
  let moves := ScopeWeakening.bind scope (.codeIdentity first last)
  cases side
  · obtain ⟨checked, read, name⟩ := moves.variable_code lower
    exact ⟨checked, read, name.trans (generic_codeIdentity_endpoints scope first last false).symm⟩
  · obtain ⟨checked, read, name⟩ := moves.variable_code upper
    exact ⟨checked, read, name.trans (generic_codeIdentity_endpoints scope first last true).symm⟩

end EndpointVariables

section RawCodeIdentity

variable {lowerSlot upperSlot : Nat}
  {first last : Term old.total russellUniverse.{u}}

/-- Recheck the actual raw code-identity type at its two renamed endpoints, whose syntax
    need not occupy neighboring slots. The resulting binder is the selected native one. -/
theorem raw_codeIdentity_variables
    (lower : RawTerm.code source old (.variable lowerSlot) = some first)
    (upper : RawTerm.code source old (.variable upperSlot) = some last) :
    ∃ newFirst newLast,
      RawType.elaborate target next (.codeIdentity (.variable (rename.index lowerSlot)) (.variable (rename.index upperSlot))) =
        some (.codeIdentity newFirst newLast) ∧
      RawTerm.code target next (.variable (rename.index lowerSlot)) = some newFirst ∧
      RawTerm.code target next (.variable (rename.index upperSlot)) = some newLast ∧
      newFirst.name = rename.change.thenMap first.name ∧ newLast.name = rename.change.thenMap last.name := by
  obtain ⟨newFirst, firstRead, firstName⟩ := rename.codeVariable source target lower
  obtain ⟨newLast, lastRead, lastName⟩ := rename.codeVariable source target upper
  exact ⟨newFirst, newLast, (RawType.elaborate_iff target).mpr (.codeIdentity firstRead lastRead),
    firstRead, lastRead, firstName, lastName⟩

end RawCodeIdentity

/-- Any retained code proof variable reads the full original cube after substitution,
    and both endpoint code names compare even after further declaration bindings. -/
theorem pathVariable {slot : Nat} {identity : CodeIdentity old.total} {path : LargePathAt identity}
    (found : (RawTerm.elaborate source old (.variable slot)).bind Value.eraseCore = some (.codePath identity path)) :
    ∃ (selected : CodeIdentity next.total) (proof : LargePathAt selected),
      (RawTerm.elaborate target next (.variable (rename.index slot))).bind Value.eraseCore = some (.codePath selected proof) ∧
      SignatureLexical.largeLine selected proof = (SignatureLexical.largeLine identity path).substitute rename.change ∧
      selected.first = rename.change.thenMap identity.first ∧ selected.next = rename.change.thenMap identity.next := by
  obtain ⟨moved, checked, chart⟩ := rename.coreVariable source target found
  cases chart with
  | line full =>
    refine ⟨_, _, checked, full, ?_, ?_⟩
    · exact congrArg (fun line : NamedLine next.total russellUniverse.{u} => line.endpoint false) full
    · exact congrArg (fun line : NamedLine next.total russellUniverse.{u} => line.endpoint true) full

/-- The written fragment of universe declarations and large identity declarations at variable endpoints. -/
inductive Program where
  | empty
  | universeField (rest : Program)
  | identityField (lower upper : Nat) (rest : Program)

namespace Program

def written : Program → RawSignature
  | .empty => []
  | .universeField rest => .typeUniverse :: rest.written
  | .identityField lower upper rest => .codeIdentity (.variable lower) (.variable upper) :: rest.written

def renamed (address : Nat → Nat) : Program → Program
  | .empty => .empty
  | .universeField rest => .universeField (renamed (decodedIndex address) rest)
  | .identityField lower upper rest => .identityField (address lower) (address upper) (renamed (decodedIndex address) rest)

def finishAddresses : Program → (Nat → Nat) → (Nat → Nat)
  | .empty, address => address
  | .universeField rest, address | .identityField _ _ rest, address => finishAddresses rest (decodedIndex address)

/-- A genuine finite KK source tape rechecks under the supported lexical renaming.
    Every step opens the two actual checked contexts, and the final map retains all new and old addresses. -/
theorem rechecks (program : Program) : ∀ {old next : Scope.{u}} (rename : Renaming old next) {finish : Scope.{u}},
    checkSignature source old program.written = some finish →
    ∃ (targetFinish : Scope.{u}) (moved : Renaming finish targetFinish),
      checkSignature target next (program.renamed rename.index).written = some targetFinish ∧
      moved.index = program.finishAddresses rename.index := by
  induction program with
  | empty =>
    intro old next rename finish checked
    have atOld : old = finish := Option.some.inj checked
    subst finish
    exact ⟨next, rename, rfl, rfl⟩
  | universeField rest ih =>
    intro old next rename finish checked
    have oldRead : checkSignature source (old.bind .universeType) rest.written = some finish := checked
    obtain ⟨targetFinish, moved, targetRead, addresses⟩ := ih (bindUniverse rename) oldRead
    exact ⟨targetFinish, moved, targetRead, addresses⟩
  | identityField lower upper rest ih =>
    intro old next rename finish checked
    change ((RawType.elaborate source old (.codeIdentity (.variable lower) (.variable upper))).bind
      (fun formed => checkSignature source (old.bind formed) rest.written)) = some finish at checked
    obtain ⟨formed, firstRead, oldRead⟩ := Option.bind_eq_some_iff.mp checked
    have typed := (RawType.elaborate_iff source).mp firstRead
    cases typed with
    | @codeIdentity _ _ _ first last lowerRead upperRead =>
      obtain ⟨newFirst, newLast, f, _, _, firstName, lastName⟩ := raw_codeIdentity_variables rename source target lowerRead upperRead
      let step := bindCodeIdentity rename first last newFirst newLast firstName lastName
      obtain ⟨targetFinish, moved, targetRead, addresses⟩ := ih step oldRead
      refine ⟨targetFinish, moved, ?_, addresses⟩
      change ((RawType.elaborate target next (.codeIdentity (.variable (rename.index lower)) (.variable (rename.index upper)))).bind
        (fun formed => checkSignature target (next.bind formed) (rest.renamed (decodedIndex rename.index)).written)) = some targetFinish
      exact Option.bind_eq_some_iff.mpr ⟨_, f, targetRead⟩

/-- The new accepted telescope can feed any originally checked terminal code proof variable
    to the actual renamed scope. The terminal compiler keeps its whole line in the chosen chart. -/
theorem rechecks_with_path (program : Program) (rename : Renaming old next) {finish : Scope.{u}}
    (checked : checkSignature source old program.written = some finish)
    {slot : Nat} {identity : CodeIdentity finish.total} {proof : LargePathAt identity}
    (found : (RawTerm.elaborate source finish (.variable slot)).bind Value.eraseCore = some (.codePath identity proof)) :
    ∃ (targetFinish : Scope.{u}) (moved : Renaming finish targetFinish),
      checkSignature target next (program.renamed rename.index).written = some targetFinish ∧
      moved.index = program.finishAddresses rename.index ∧
      ∃ (selected : CodeIdentity targetFinish.total) (path : LargePathAt selected),
        (RawTerm.elaborate target targetFinish (.variable (program.finishAddresses rename.index slot))).bind Value.eraseCore =
          some (.codePath selected path) ∧
        SignatureLexical.largeLine selected path = (SignatureLexical.largeLine identity proof).substitute moved.change ∧
        selected.first = moved.change.thenMap identity.first ∧ selected.next = moved.change.thenMap identity.next := by
  obtain ⟨targetFinish, moved, targetChecked, addresses⟩ := rechecks source target program rename checked
  obtain ⟨selected, path, targetRead, whole, lower, upper⟩ := pathVariable moved source target found
  exact ⟨targetFinish, moved, targetChecked, addresses, selected, path, by rw [← addresses]; exact targetRead, whole, lower, upper⟩

end Program

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsCodeIdentityReplay
