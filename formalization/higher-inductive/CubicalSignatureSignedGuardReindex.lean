import CubicalSignatureAppendedComputationAssembly
import CubicalSignatureOutputSiteAllocationReindex

namespace NatCubical.Glue.Sections.SignatureSignedGuardReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta generated_companion)
open SignatureGeneratedComputationGuards (NamesAtBeta Pairing)
open SignatureAppendedComputationGuards (variables signedCell lower)
open SignatureAppendedDomainAssembly (JoinedHeader)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureIdentityCompiler (Context)
open SignatureOutputSiteAllocationReindex (Outline outline outline_equal SiteAgreement beta_addresses_eq addresses_eq
  address address_original address_companion)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

/-- Actual variable spellings for a generated beta and its companion. -/
abbrev Spellings (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (position : BetaSites sites) :=
  NamesAtBeta (Token := Token) (withCompanions sites) (generatedPair sites position)

abbrev Upper (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (position : BetaSites sites)
    (names : Spellings (Token := Token) sites position) :=
  Symbolic (JoinedHeader (Token := Token) earlier (withCompanions sites))
    (variables earlier (withCompanions sites) (generatedPair sites position) names)
    (generatedPair sites position).sort (generatedPair sites position).degree

private structure ClauseAt (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) where
  pair : Pairing sites
  names : NamesAtBeta (Token := Token) sites pair
  method : Symbolic (JoinedHeader (Token := Token) earlier sites)
    (variables earlier sites pair names) pair.sort pair.degree

private def ClauseAt.cell {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (clause : ClauseAt earlier sites) := signedCell earlier sites clause.pair clause.names clause.method

private def ClauseAt.matches {A B : Type m}
    {firstSites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    {nextSites : B → Site.{m,u} (VarLabel := VarLabel) sorts registry}
    (first : ClauseAt earlier firstSites) (next : ClauseAt earlier nextSites) : Prop :=
  HEq first.names.names next.names.names ∧
    HEq (fun slot => (first.names.token slot).val) (fun slot => (next.names.token slot).val) ∧
    HEq first.method.term next.method.term

/-- Once the generated subject and raw parameter names agree, the
signed cell has only its two written endpoints to compare. -/
private theorem cell_ext {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    (first next : Independent.Cell (J := J) table)
    (subject : first.subject = next.subject) (degree : first.dimension = next.dimension)
    (names : HEq first.names next.names) (boundary : HEq first.endpoint next.endpoint) : first = next := by
  rcases first with ⟨first, firstDegree, firstNames, firstEnds⟩
  rcases next with ⟨next, nextDegree, nextNames, nextEnds⟩
  dsimp only at subject degree names boundary
  subst next nextDegree
  cases eq_of_heq names
  cases eq_of_heq boundary
  rfl

section CommonOutline

variable (data : Index → Outline sorts registry VarLabel)
  (oldContext nextContext : Index → Context.{u})
  (oldPoint : ∀ i, (oldContext i).At (data i).dimension)
  (nextPoint : ∀ i, (nextContext i).At (data i).dimension)
  (oldSort nextSort : ∀ i, sorts.denotes (data i).token (data i).sort)

set_option hygiene false in
local notation "First" => fun i => (data i).at (oldContext i) (oldPoint i) (oldSort i)
set_option hygiene false in
local notation "Next" => fun i => (data i).at (nextContext i) (nextPoint i) (nextSort i)

variable (oldPair : Pairing (First)) (nextPair : Pairing (Next))
  (oldNames : NamesAtBeta (Token := Token) (First) oldPair)
  (nextNames : NamesAtBeta (Token := Token) (Next) nextPair)
  (oldUpper : Symbolic (JoinedHeader (Token := Token) earlier (First))
    (variables earlier (First) oldPair oldNames) oldPair.sort oldPair.degree)
  (nextUpper : Symbolic (JoinedHeader (Token := Token) earlier (Next))
    (variables earlier (Next) nextPair nextNames) nextPair.sort nextPair.degree)

set_option maxHeartbeats 500000 in
/-- The raw cell depends on the operation and its printed parameter
data. Different native contexts do not alter the generated lower term. -/
private theorem common_cell (beta : oldPair.beta = nextPair.beta) (companion : oldPair.companion = nextPair.companion)
    (names : HEq oldNames.names nextNames.names)
    (tokens : HEq (fun slot => (oldNames.token slot).val) (fun slot => (nextNames.token slot).val))
    (method : HEq oldUpper.term nextUpper.term) :
    HEq (signedCell earlier (First) oldPair oldNames oldUpper)
      (signedCell earlier (Next) nextPair nextNames nextUpper) := by
  rcases oldPair with ⟨oldBeta, oldCompanion, _, _, _, _, _⟩
  rcases nextPair with ⟨newBeta, newCompanion, _, _, _, _, _⟩
  dsimp only at beta companion
  subst newBeta newCompanion
  rcases oldNames with ⟨oldNames, oldTokens⟩
  rcases nextNames with ⟨nextNames, nextTokens⟩
  have sameNames : oldNames = nextNames := eq_of_heq names
  subst nextNames
  have sameTokens : oldTokens = nextTokens := by
    funext slot
    exact Subtype.ext (congrFun (eq_of_heq tokens) slot)
  subst nextTokens
  have sameMethod : oldUpper.term = nextUpper.term := eq_of_heq method
  apply heq_of_eq
  apply cell_ext
  · rfl
  · rfl
  · rfl
  · exact heq_of_eq (funext fun _ => funext fun side => by
      cases side
      · rfl
      · exact sameMethod)

end CommonOutline

section AlignedClauses

variable {A B : Type m}
  {firstSites : A → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  {nextSites : B → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (first : ClauseAt earlier firstSites) (next : ClauseAt earlier nextSites)

set_option maxHeartbeats 600000 in
private theorem aligned_cells (addresses : A = B)
    (sites : ∀ position, SiteAgreement (firstSites position) (nextSites (cast addresses position)))
    (beta : cast addresses first.pair.beta = next.pair.beta)
    (companion : cast addresses first.pair.companion = next.pair.companion)
    (matched : first.matches earlier next) : HEq (first.cell earlier) (next.cell earlier) := by
  cases addresses
  let oldData : A → Outline sorts registry VarLabel := fun index => outline (firstSites index)
  let nextData : A → Outline sorts registry VarLabel := fun index => outline (nextSites index)
  have exactData : oldData = nextData := funext fun index => outline_equal (sites index)
  have compare (oldData nextData : A → Outline sorts registry VarLabel) (same : oldData = nextData)
      (oldContext nextContext : A → Context.{u})
      (oldPoint : ∀ i, (oldContext i).At (oldData i).dimension)
      (nextPoint : ∀ i, (nextContext i).At (nextData i).dimension)
      (oldSort : ∀ i, sorts.denotes (oldData i).token (oldData i).sort)
      (nextSort : ∀ i, sorts.denotes (nextData i).token (nextData i).sort)
      (original : ClauseAt earlier (fun i => (oldData i).at (oldContext i) (oldPoint i) (oldSort i)))
      (shifted : ClauseAt earlier (fun i => (nextData i).at (nextContext i) (nextPoint i) (nextSort i)))
      (beta : original.pair.beta = shifted.pair.beta) (companion : original.pair.companion = shifted.pair.companion)
      (matched : original.matches earlier shifted) : HEq (original.cell earlier) (shifted.cell earlier) := by
    cases same
    exact common_cell earlier oldData oldContext nextContext oldPoint nextPoint oldSort nextSort original.pair shifted.pair
      original.names shifted.names original.method shifted.method beta companion matched.1 matched.2.1 matched.2.2
  exact compare oldData nextData exactData (fun i => (firstSites i).context) (fun i => (nextSites i).context)
    (fun i => (firstSites i).parameter.2) (fun i => (nextSites i).parameter.2)
    (fun i => (firstSites i).sortRead) (fun i => (nextSites i).sortRead) first next beta companion matched

end AlignedClauses

section GeneratedCells

variable (firstSites nextSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (same : ∀ position, SiteAgreement (firstSites position) (nextSites position))

/-- Carry the actual subset of beta addresses, retaining its index. -/
def betaAddress (position : BetaSites firstSites) : BetaSites nextSites :=
  cast (beta_addresses_eq firstSites nextSites same) position

private theorem subtype_base {ϕ ψ : Index → Prop} (agrees : ϕ = ψ) (index : Subtype ϕ) :
    (cast (congrArg Subtype agrees) index).val = index.val := by cases agrees; rfl

theorem betaAddress_val (position : BetaSites firstSites) :
    (betaAddress firstSites nextSites same position).val = position.val :=
  subtype_base (funext fun i => congrArg Occurrence.IsBeta (same i).source) position

private theorem move_companion {first next : Occurrence registry} (same : first = next)
    (firstBeta : first.IsBeta) (nextBeta : next.IsBeta) :
    first.reflexiveCompanion firstBeta = next.reflexiveCompanion nextBeta := by cases same; rfl

theorem expandedSites_agree (position : CompanionAddresses firstSites) :
    SiteAgreement (withCompanions firstSites position)
      (withCompanions nextSites (address firstSites nextSites same position)) := by
  cases position with
  | inl index =>
    rw [address_original]
    exact same index
  | inr index =>
    rw [address_companion]
    exact ⟨move_companion (same index.val).source index.property _,
      (same index.val).parameterGrade, (same index.val).resultToken, (same index.val).resultSort, (same index.val).parameters⟩

variable (position : BetaSites firstSites)

set_option hygiene false in
local notation "Moved" => betaAddress firstSites nextSites same position

variable (oldNames : Spellings (Token := Token) firstSites position) (nextNames : Spellings (Token := Token) nextSites Moved)
  (oldUpper : Upper earlier firstSites position oldNames) (nextUpper : Upper earlier nextSites Moved nextNames)

/-- Only the compared spelling and the upper written method are needed.
The native lower method is the same call at the corresponding
companion address. -/
theorem signedCell_reindex (names : HEq oldNames.names nextNames.names)
    (tokens : HEq (fun slot => (oldNames.token slot).val) (fun slot => (nextNames.token slot).val))
    (upper : HEq oldUpper.term nextUpper.term) :
    HEq (signedCell earlier (withCompanions firstSites) (generatedPair firstSites position) oldNames oldUpper)
      (signedCell earlier (withCompanions nextSites) (generatedPair nextSites Moved) nextNames nextUpper) := by
  refine aligned_cells earlier
    ⟨generatedPair firstSites position, oldNames, oldUpper⟩ ⟨generatedPair nextSites Moved, nextNames, nextUpper⟩
    (addresses_eq firstSites nextSites same) (expandedSites_agree firstSites nextSites same) ?_ ?_ ⟨names, tokens, upper⟩
  · change address firstSites nextSites same (generatedPair firstSites position).beta = (generatedPair nextSites Moved).beta
    rw [generated_beta, generated_beta, address_original, betaAddress_val]
  · change address firstSites nextSites same (generatedPair firstSites position).companion = (generatedPair nextSites Moved).companion
    rw [generated_companion, generated_companion, address_companion]
    exact congrArg Sum.inr (Subtype.ext (betaAddress_val firstSites nextSites same position).symm)

end GeneratedCells

end

end NatCubical.Glue.Sections.SignatureSignedGuardReindex
