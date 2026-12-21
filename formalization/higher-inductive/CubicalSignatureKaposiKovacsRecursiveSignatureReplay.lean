import CubicalSignatureKaposiKovacsRawRenaming
import CubicalSignatureKaposiKovacsExternalKernelReplay
import CubicalSignatureKaposiKovacsCodeIdentityReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveSignatureReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRawRenaming (term type signature finalAddresses)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsMemberIdentityReplay (decodedRenaming)
open SignatureKaposiKovacsCodeIdentityReplay (bindRenaming)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureLocatedSourceReindex (decodedSquare)
open SignatureDeclaredVariableReplay (bindMap)

universe u

noncomputable section

section Scope

variable {old next : Scope.{u}} (move : ScopeChange old next)

/-- Opening a positive product changes the signature scope by its actual
    decoded pullback and keeps the original external parameter map. -/
def underDecoded (left : Term old.total russellUniverse.{u}) (right : Term next.total russellUniverse.{u})
    (names : right.name = move.rename.change.thenMap left.name) : ScopeChange (old.decoded left) (next.decoded right) where
  base := move.base
  rename := decodedRenaming move.rename left right names
  parameters := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((Russell.decodeFibrant right.name).family.projection.apply point))
      move.parameters).trans (congrArg old.parameters.apply ((decodedSquare left right names).over point)).symm

/-- Extend both actual declarations. The new lexical slot and every old
    slot use the chosen Cartesian chart of the formed type. -/
def underDeclaration (left : TypeForm old.total) (right : TypeForm next.total)
    (chart : FormationChart move.rename.change left right) : ScopeChange (old.bind left) (next.bind right) where
  base := move.base
  rename := bindRenaming move.rename left right chart
  parameters := Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((SignatureLexicalTypeClosure.TypeAt.here right).atCurrent.projection.apply point))
      move.parameters).trans
      (congrArg old.parameters.apply ((bindMap left right move.rename.change chart.cartesian.map).over point)).symm

end Scope

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}

/-- The term induction supplies this law on actual accepted code reads. -/
def CodeReplay (source target : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) : Prop :=
  ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
    ∀ (written : RawTerm) {left : Term old.total russellUniverse.{u}},
      RawTerm.code source old written = some left →
      ∃ right, RawTerm.code target next (term move.rename.index written) = some right ∧
        right.name = move.rename.change.thenMap left.name

variable (kernel : Kernel source target Admits) (codes : CodeReplay source target Admits)

include kernel codes in
/-- Every original KK type derivation rechecks at its corresponding native
    declaration, including both dependent products and arbitrary term codes. -/
theorem type_rechecks (written : RawType) :
    ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
      ∀ {left : TypeForm old.total}, RawType.elaborate source old written = some left →
      ∃ right, RawType.elaborate target next (type move.rename.index written) = some right ∧
        Nonempty (FormationChart move.rename.change left right) := by
  induction written with
  | typeUniverse =>
    intro old next move admitted left checked
    cases (RawType.elaborate_iff source).mp checked
    exact ⟨.universeType, rfl, ⟨.universe move.rename.change⟩⟩
  | decode code =>
    intro old next move admitted left checked
    cases (RawType.elaborate_iff source).mp checked with
    | decode found =>
      obtain ⟨right, atRight, names⟩ := codes move admitted code found
      exact ⟨.decoded right, (RawType.elaborate_iff target).mpr (.decode atRight), ⟨.decoded move.rename.change names⟩⟩
  | codeIdentity first last =>
    intro old next move admitted left checked
    cases (RawType.elaborate_iff source).mp checked with
    | codeIdentity atFirst atLast =>
      obtain ⟨first, firstChecked, firstNames⟩ := codes move admitted first atFirst
      obtain ⟨last, lastChecked, lastNames⟩ := codes move admitted last atLast
      exact ⟨.codeIdentity first last, (RawType.elaborate_iff target).mpr (.codeIdentity firstChecked lastChecked),
        ⟨.codeIdentity move.rename.change firstNames lastNames⟩⟩
  | positiveProduct head body child =>
    intro old next move admitted left checked
    cases (RawType.elaborate_iff source).mp checked with
    | @positiveProduct _ _ _ leftDomain leftBody domainAt bodyDerives =>
      obtain ⟨rightDomain, domainChecked, names⟩ := codes move admitted head domainAt
      let opened := underDecoded move leftDomain rightDomain names
      obtain ⟨rightBody, bodyChecked, ⟨bodyChart⟩⟩ := child opened admitted
        ((RawType.elaborate_iff source).mpr bodyDerives)
      have square : (Cartesian.decoded move.rename.change leftDomain rightDomain names).map.value = opened.rename.change :=
        congrArg FamilyMap.value (Cartesian.decoded_map move.rename.change leftDomain rightDomain names)
      exact ⟨.inductiveProduct rightDomain rightBody, (RawType.elaborate_iff target).mpr
        (.positiveProduct domainChecked ((RawType.elaborate_iff target).mp bodyChecked)),
        ⟨.inductiveProduct names (square.symm ▸ bodyChart)⟩⟩
  | externalProduct token body child =>
    intro old next move admitted left checked
    cases (RawType.elaborate_iff source).mp checked with
    | @externalProduct _ _ _ leftDomain leftBody domainAt bodyDerives =>
      let opened := move.underExternal leftDomain
      obtain ⟨rightBody, bodyChecked, ⟨bodyChart⟩⟩ := child opened (kernel.underExternal admitted domainAt)
        ((RawType.elaborate_iff source).mpr bodyDerives)
      let domains : Cartesian move.rename.change (.small (leftDomain.reindex old.parameters))
          (.small ((move.nextExternal leftDomain).reindex next.parameters)) :=
        ⟨move.totalComparison leftDomain, move.totalLift leftDomain⟩
      exact ⟨.externalProduct _ rightBody, (RawType.elaborate_iff target).mpr
        (.externalProduct (kernel.domains admitted domainAt) ((RawType.elaborate_iff target).mp bodyChecked)),
        ⟨.externalProduct domains bodyChart⟩⟩

/-- The result retains the real target terminal scope and the full
    two-zone comparison there, including the admitted external base map. -/
structure Rechecked (target : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop)
    (sourceFinish targetStart : Scope.{u}) (written : RawSignature) (addresses : Nat → Nat) where
  finish : Scope.{u}
  move : ScopeChange sourceFinish finish
  admitted : Admits move.base
  checked : checkSignature target targetStart written = some finish
  addresses_eq : move.rename.index = addresses

include kernel codes in
/-- Interpret the actual written signature directly. The constructor list
    needs no parallel description or prespecified table of selected reads. -/
theorem signature_rechecks (written : RawSignature) :
    ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
      ∀ {finish : Scope.{u}}, checkSignature source old written = some finish →
      Nonempty (Rechecked target Admits finish next (signature move.rename.index written)
        (finalAddresses move.rename.index written)) := by
  induction written with
  | nil =>
    intro old next move admitted finish checked
    cases Option.some.inj checked
    exact ⟨⟨next, move, admitted, rfl, rfl⟩⟩
  | cons head tail ih =>
    intro old next move admitted finish checked
    change ((RawType.elaborate source old head).bind fun formed => checkSignature source (old.bind formed) tail) = some finish at checked
    obtain ⟨left, headChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨right, headRechecked, ⟨chart⟩⟩ := type_rechecks kernel codes head move admitted headChecked
    let opened := underDeclaration move left right chart
    obtain ⟨moved⟩ := ih opened admitted tailChecked
    refine ⟨⟨moved.finish, moved.move, moved.admitted, ?_, moved.addresses_eq⟩⟩
    change ((RawType.elaborate target next (type move.rename.index head)).bind fun formed =>
      checkSignature target (next.bind formed) (signature opened.rename.index tail)) = some moved.finish
    exact Option.bind_eq_some_iff.mpr ⟨right, headRechecked, moved.checked⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveSignatureReplay
