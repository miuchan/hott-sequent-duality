import CubicalSignatureSignedGuardReindex

namespace NatCubical.Glue.Sections.SignatureGuardAdditionsReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureAppendedDomainAssembly (DomainPlan JoinedTable companionPlans)
open SignatureAppendedComputationGuards (signedCell)
open SignatureAppendedComputationAssembly (additions)
open SignatureOutputSiteAllocationReindex (SiteAgreement RawTable rawAllocation raw_eq rawOperation rawOp_exact
  address beta_addresses_eq carriedAdditions carriedAdditions_eq_of_fields)
open SignatureSignedGuardReindex (Spellings Upper betaAddress)

universe m u v

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

private theorem function_heq {A B : Type m} (same : A = B)
    {P : A → Type v} {Q : B → Type v} (families : HEq P Q)
    (old : ∀ position, P position) (next : ∀ position, Q position)
    (points : ∀ position, HEq (old position) (next (cast same position))) : HEq old next := by
  cases same
  obtain rfl := eq_of_heq families
  exact heq_of_eq (funext fun position => eq_of_heq (points position))

private def DomainAt (table : RawTable SortLabel VarLabel Token) (op : table.2.RawOperation) :=
  Independent.Domains (J := J) (Table.append earlier.table table.2) (table.2.rawLayout op)

private theorem domain_types {old next : RawTable SortLabel VarLabel Token} (same : old = next) :
    HEq (DomainAt earlier old) (DomainAt earlier next) := by
  cases same
  rfl

private def CellAt (table : RawTable SortLabel VarLabel Token) (Address : Type m) (_ : Address) :=
  Independent.Cell (J := J) (Table.append earlier.table table.2)

private theorem cell_types {old next : RawTable SortLabel VarLabel Token} (same : old = next)
    {A B : Type m} (addresses : A = B) : HEq (CellAt earlier old A) (CellAt earlier next B) := by
  cases same
  cases addresses
  rfl

private theorem empty_indices {old next : RawTable SortLabel VarLabel Token} (same : old = next)
    (before : ∀ {sort : J.Obj} {degree : Nat}, PEmpty.{m + 1} →
      Independent.Equation (Table.append earlier.table old.2) sort degree)
    (after : ∀ {sort : J.Obj} {degree : Nat}, PEmpty.{m + 1} →
      Independent.Equation (Table.append earlier.table next.2) sort degree) : HEq (@before) (@after) := by
  cases same
  apply heq_of_eq
  funext _ _ impossible
  exact PEmpty.elim impossible

private theorem raw_representative (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
    (op : (Allocated.table (Token := Token) sites).RawOperation) :
    Allocated.rawOp sites op.1 = op := by
  let checked := Allocated.checked (Token := Token) sites
  have typed := Allocated.op_complete sites (checked.typedOperation op)
  exact (Allocated.original_address sites op.1).symm.trans
    ((congrArg checked.rawOperation typed).trans (checked.raw_typed_inverse op))

variable (firstSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (same : ∀ position, SiteAgreement (firstSites position) (nextSites position))

set_option hygiene false in
local notation "First" => withCompanions firstSites
set_option hygiene false in
local notation "Next" => withCompanions nextSites

variable (oldPlans : ∀ position,
    DomainPlan (sorts := sorts) (JoinedTable earlier First) (firstSites position).context (firstSites position).parameters)
  (newPlans : ∀ position,
    DomainPlan (sorts := sorts) (JoinedTable earlier Next) (nextSites position).context (nextSites position).parameters)
  (oldSpellings : ∀ position, Spellings (Token := Token) firstSites position)
  (newSpellings : ∀ position, Spellings (Token := Token) nextSites position)
  (oldMethods : ∀ position, Upper earlier firstSites position (oldSpellings position))
  (newMethods : ∀ position, Upper earlier nextSites position (newSpellings position))

set_option hygiene false in
local notation "OldAdditions" => additions earlier firstSites oldPlans oldSpellings oldMethods
set_option hygiene false in
local notation "NewAdditions" => additions earlier nextSites newPlans newSpellings newMethods

/-- Agreement on the emitted declarations at the actual expanded
    sites gives agreement on every raw operation in the allocated table. -/
theorem rawDomains_reindex
    (emits : ∀ position : CompanionAddresses firstSites,
      let moved := address firstSites nextSites same position
      HEq (((companionPlans earlier firstSites oldPlans) position).emit (First position).resultToken
          (First position).degree)
        (((companionPlans earlier nextSites newPlans) moved).emit (Next moved).resultToken (Next moved).degree)) :
    HEq (SignatureAppendedDomainAssembly.rawDomains earlier First (companionPlans earlier firstSites oldPlans))
      (SignatureAppendedDomainAssembly.rawDomains earlier Next (companionPlans earlier nextSites newPlans)) := by
  have allocated := raw_eq (Token := Token) firstSites nextSites same
  refine function_heq (congrArg (fun allocation : RawTable SortLabel VarLabel Token => allocation.2.RawOperation) allocated)
    (domain_types earlier allocated) _ _ ?_
  intro op
  change HEq
    (SignatureAppendedDomainAssembly.rawDomains earlier First (companionPlans earlier firstSites oldPlans) op)
    (SignatureAppendedDomainAssembly.rawDomains earlier Next (companionPlans earlier nextSites newPlans)
      (rawOperation firstSites nextSites same op))
  rw [← raw_representative First op, rawOp_exact]
  rw [SignatureAppendedDomainAssembly.raw_at, SignatureAppendedDomainAssembly.raw_at]
  exact emits op.1

/-- The actual generated additions reindex when their emitted domains
    and signed beta cells agree at the canonical allocated addresses. -/
theorem additions_reindex
    (emits : ∀ position : CompanionAddresses firstSites,
      let moved := address firstSites nextSites same position
      HEq (((companionPlans earlier firstSites oldPlans) position).emit (First position).resultToken
          (First position).degree)
        (((companionPlans earlier nextSites newPlans) moved).emit (Next moved).resultToken (Next moved).degree))
    (cells : ∀ position : BetaSites firstSites,
      let moved := betaAddress firstSites nextSites same position
      HEq (signedCell earlier First (generatedPair firstSites position) (oldSpellings position) (oldMethods position))
        (signedCell earlier Next (generatedPair nextSites moved) (newSpellings moved) (newMethods moved))) :
    carriedAdditions firstSites nextSites same earlier OldAdditions = NewAdditions := by
  have allocated := raw_eq (Token := Token) firstSites nextSites same
  have betas := beta_addresses_eq firstSites nextSites same
  refine carriedAdditions_eq_of_fields firstSites nextSites same earlier OldAdditions NewAdditions
    (rawDomains_reindex earlier firstSites nextSites same oldPlans newPlans emits) rfl ?_ betas ?_
  · exact empty_indices earlier allocated (@(OldAdditions).index) (@(NewAdditions).index)
  · exact function_heq betas (cell_types earlier allocated betas) (OldAdditions).identity (NewAdditions).identity cells

end

end NatCubical.Glue.Sections.SignatureGuardAdditionsReindex
