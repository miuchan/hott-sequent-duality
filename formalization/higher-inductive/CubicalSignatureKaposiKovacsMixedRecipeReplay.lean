import CubicalSignatureKaposiKovacsCodeIdentityReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsMixedRecipeReplay

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term LargePathAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsMemberIdentityReplay (IdentitySyntax codeReplay_of_core decodedIndex decodedRenaming)
open SignatureKaposiKovacsCodeIdentityReplay (bindRenaming)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureLocatedSourceReindex (decodedSquare)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

/-- The external interface rechecks only the selected token in the reached external
    contexts and returns a Cartesian comparison of its local domains. -/
def ExternalReads (source target : Host.{u}) : Prop :=
  ∀ {old next : Scope.{u}} (rename : Renaming old next) {token : Nat}
    {first : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some first →
    ∃ last : Fibrant.{u+1,u} next.base, target.external.type next.base token = some last ∧
      Nonempty (Cartesian rename.change (.small (first.reindex old.parameters)) (.small (last.reindex next.parameters)))

theorem ExternalReads.ofCanonical {source target : Host.{u}}
    (external : ∀ {old next : Scope.{u}} (rename : Renaming old next) {token : Nat}
      {first : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some first →
      ∃ last : Fibrant.{u+1,u} next.base, target.external.type next.base token = some last ∧
        (first.reindex old.parameters).reindex rename.change = last.reindex next.parameters) :
    ExternalReads source target := by
  intro old next rename token first known
  obtain ⟨last, checked, same⟩ := external rename known
  let original := first.reindex old.parameters
  have families := congrArg Fibrant.family same
  exact ⟨last, checked, ⟨⟨original.family.realizedMap rename.change families,
    original.family.realizedLift rename.change families⟩⟩⟩

/-- This raw type fragment allows all five actual KK type rules. Its embedded code
    expressions belong to the structurally replayed identity fragment. -/
inductive FormationSyntax : RawType → Type where
  | universeField : FormationSyntax .typeUniverse
  | decoded {code : RawTerm} (source : IdentitySyntax code) : FormationSyntax (.decode code)
  | identity {lower upper : RawTerm} (first : IdentitySyntax lower) (last : IdentitySyntax upper) :
      FormationSyntax (.codeIdentity lower upper)
  | positive {code : RawTerm} {body : RawType} (domain : IdentitySyntax code) (tail : FormationSyntax body) :
      FormationSyntax (.positiveProduct code body)
  | external {token : Nat} {body : RawType} (tail : FormationSyntax body) : FormationSyntax (.externalProduct token body)

namespace FormationSyntax

def renamed (address : Nat → Nat) : {written : RawType} → FormationSyntax written → RawType
  | _, .universeField => .typeUniverse
  | _, .decoded code => .decode (code.renamed address)
  | _, .identity first last => .codeIdentity (first.renamed address) (last.renamed address)
  | _, .positive domain tail => .positiveProduct (domain.renamed address) (renamed (decodedIndex address) tail)
  | _, .external (token := token) tail => .externalProduct token (renamed address tail)

variable (source target : Host.{u}) (converts : ConversionReplay source.identity target.identity)
  (external : ExternalReads source target) {written : RawType}

include converts external in
/-- Rebuild the actual target Recipe rather than assuming target type acceptance.
    Recursion follows the original checked positive and external openings. -/
theorem recipe_rechecks (form : FormationSyntax written) :
    ∀ {old next : Scope.{u}} (rename : Renaming old next) {formation : TypeForm old.total},
      Recipe source old written formation →
      ∃ (moved : TypeForm next.total) (_checked : Recipe target next (form.renamed rename.index) moved),
        Nonempty (FormationChart rename.change formation moved) := by
  induction form with
  | universeField =>
    intro old next rename formation actual
    cases actual
    exact ⟨.universeType, .universeType next, ⟨.universe rename.change⟩⟩
  | decoded code =>
    intro old next rename formation actual
    cases actual with
    | decoded original =>
      obtain ⟨_, read, name⟩ := (codeReplay_of_core source target rename.change (code.rechecks source target converts rename)) _ original
      exact ⟨.decoded _, .decoded read, ⟨.decoded rename.change name⟩⟩
  | identity first last =>
    intro old next rename formation actual
    cases actual with
    | identity lower upper =>
      obtain ⟨_, firstRead, firstName⟩ := (codeReplay_of_core source target rename.change (first.rechecks source target converts rename)) _ lower
      obtain ⟨_, lastRead, lastName⟩ := (codeReplay_of_core source target rename.change (last.rechecks source target converts rename)) _ upper
      exact ⟨.codeIdentity _ _, .identity firstRead lastRead, ⟨.codeIdentity rename.change firstName lastName⟩⟩
  | positive domain tail ih =>
    intro old next rename formation actual
    cases actual with
    | @positive _ _ _ original codomain known body =>
      obtain ⟨selected, read, names⟩ :=
        (codeReplay_of_core source target rename.change (domain.rechecks source target converts rename)) original known
      let opened := decodedRenaming rename original selected names
      obtain ⟨movedBody, mapped, ⟨bodyChart⟩⟩ := ih opened body
      have connection : (Cartesian.decoded rename.change original selected names).map.value = opened.change :=
        congrArg FamilyMap.value (Cartesian.decoded_map rename.change original selected names)
      exact ⟨.inductiveProduct selected movedBody, .positive read mapped,
        ⟨.inductiveProduct names (connection.symm ▸ bodyChart)⟩⟩
  | external tail ih =>
    intro old next rename formation actual
    cases actual with
    | @external _ _ _ original codomain known body =>
      obtain ⟨selected, read, ⟨domains⟩⟩ := external rename known
      let opened := rename.underExternal original selected domains.map
      obtain ⟨movedBody, mapped, ⟨bodyChart⟩⟩ := ih opened body
      exact ⟨.externalProduct (selected.reindex next.parameters) movedBody, .external read mapped,
        ⟨.externalProduct domains bodyChart⟩⟩

include converts external in
theorem raw_rechecks (form : FormationSyntax written) {old next : Scope.{u}}
    (rename : Renaming old next) {formation : TypeForm old.total}
    (found : RawType.elaborate source old written = some formation) :
    ∃ (moved : TypeForm next.total), RawType.elaborate target next (form.renamed rename.index) = some moved ∧
      Nonempty (FormationChart rename.change formation moved) := by
  let actual := Recipe.ofDerives ((RawType.elaborate_iff source).mp found)
  obtain ⟨moved, selected, chart⟩ := form.recipe_rechecks source target converts external rename actual
  exact ⟨moved, selected.source_replay, chart⟩

end FormationSyntax

/-- A finite written telescope built from the mixed formation fragment. -/
inductive Tape : RawSignature → Type where
  | empty : Tape []
  | extend {first : RawType} {rest : RawSignature} (head : FormationSyntax first) (later : Tape rest) : Tape (first :: rest)

namespace Tape

def renamed (address : Nat → Nat) : {written : RawSignature} → Tape written → RawSignature
  | _, .empty => []
  | _, .extend head rest => head.renamed address :: renamed (decodedIndex address) rest

def finishAddresses (address : Nat → Nat) : {written : RawSignature} → Tape written → (Nat → Nat)
  | _, .empty => address
  | _, .extend _ rest => finishAddresses (decodedIndex address) rest

/-- A successful mixed replay records the actual target checker output and its terminal lexical map. -/
structure Rechecked (target : Host.{u}) (first movedFrom : Scope.{u})
    (written : RawSignature) (addresses : Nat → Nat) where
  finish : Scope.{u}
  change : Renaming first finish
  checked : checkSignature target movedFrom written = some finish
  actualAddresses : change.index = addresses

variable (source target : Host.{u})

/-- Read a retained universe code from the actual terminal target scope. -/
theorem Rechecked.codeVariable {before newStart : Scope.{u}} {written : RawSignature} {addresses : Nat → Nat}
    (compiled : Rechecked target before newStart written addresses) {slot : Nat}
    {code : Term before.total russellUniverse.{u}} (found : RawTerm.code source before (.variable slot) = some code) :
    ∃ selected, RawTerm.code target compiled.finish (.variable (addresses slot)) = some selected ∧
      selected.name = compiled.change.change.thenMap code.name := by
  have address := congrFun compiled.actualAddresses slot
  rw [← address]
  exact compiled.change.codeVariable source target found

/-- Read any retained whole universe proof from the actual terminal target scope. -/
theorem Rechecked.pathVariable {before newStart : Scope.{u}} {written : RawSignature} {addresses : Nat → Nat}
    (compiled : Rechecked target before newStart written addresses) {slot : Nat} {identity : CodeIdentity before.total}
    {path : LargePathAt identity} (found : (RawTerm.elaborate source before (.variable slot)).bind Value.eraseCore =
      some (.codePath identity path)) :
    ∃ (selected : CodeIdentity compiled.finish.total) (proof : LargePathAt selected),
      (RawTerm.elaborate target compiled.finish (.variable (addresses slot))).bind Value.eraseCore = some (.codePath selected proof) ∧
      SignatureLexical.largeLine selected proof = (SignatureLexical.largeLine identity path).substitute compiled.change.change ∧
      selected.first = compiled.change.change.thenMap identity.first ∧
      selected.next = compiled.change.change.thenMap identity.next := by
  have address := congrFun compiled.actualAddresses slot
  rw [← address]
  exact SignatureKaposiKovacsCodeIdentityReplay.pathVariable compiled.change source target found

variable (converts : ConversionReplay source.identity target.identity) (external : ExternalReads source target)
  {written : RawSignature}

include converts external in
/-- Recheck the entire written tape, preserving the checked bound value and
    advancing the supported lexical map after every constructor declaration. -/
theorem rechecks (tape : Tape written) : ∀ {old next : Scope.{u}} (rename : Renaming old next) {finish : Scope.{u}},
    checkSignature source old written = some finish →
    Nonempty (Rechecked target finish next (tape.renamed rename.index) (tape.finishAddresses rename.index)) := by
  induction tape with
  | empty =>
    intro old next rename finish found
    have same : old = finish := Option.some.inj found
    subst finish
    exact ⟨⟨next, rename, rfl, rfl⟩⟩
  | @extend written rest form tail ih =>
    intro old next rename finish found
    change ((RawType.elaborate source old written).bind (fun formed => checkSignature source (old.bind formed) rest)) = some finish at found
    obtain ⟨formation, reached, continued⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨shifted, recheck, ⟨chart⟩⟩ := form.raw_rechecks source target converts external rename reached
    let opened := bindRenaming rename formation shifted chart
    obtain ⟨accepted⟩ := ih opened continued
    refine ⟨⟨accepted.finish, accepted.change, ?_, accepted.actualAddresses⟩⟩
    change ((RawType.elaborate target next (form.renamed rename.index)).bind (fun formed =>
      checkSignature target (next.bind formed) (tail.renamed (decodedIndex rename.index)))) = some accepted.finish
    exact Option.bind_eq_some_iff.mpr ⟨shifted, recheck, accepted.checked⟩

def compile (tape : Tape written) {old next : Scope.{u}} (rename : Renaming old next) {finish : Scope.{u}}
    (found : checkSignature source old written = some finish) :
    Rechecked target finish next (tape.renamed rename.index) (tape.finishAddresses rename.index) :=
  Classical.choice (tape.rechecks source target converts external rename found)

end Tape

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsMixedRecipeReplay
