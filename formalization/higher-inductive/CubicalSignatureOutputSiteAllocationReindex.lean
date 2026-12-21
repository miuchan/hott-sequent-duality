import CubicalSignatureGeneratedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureOutputSiteAllocationReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureIdentityCompiler (Context)

universe m u v

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj}

/-- Site data used to allocate the original operation and its
companion. The native context and parameter point may change. -/
structure SiteAgreement (first : Site.{m,u} (VarLabel := VarLabel) sorts registry)
    (next : Site.{m,v} (VarLabel := VarLabel) sorts registry) : Prop where
  source : first.source = next.source
  parameterGrade : first.parameter.1 = next.parameter.1
  resultToken : first.resultToken = next.resultToken
  resultSort : first.resultSort = next.resultSort
  parameters : first.parameters = next.parameters

/-- The source and printed operation data that determine allocation. -/
structure Outline (sorts : Names SortLabel J.Obj) (registry : HeadResolution.Registry signature)
    (VarLabel : Type m) where
  source : Occurrence registry
  dimension : Nat
  token : SortLabel
  sort : J.Obj
  parameters : Parameters (VarLabel := VarLabel) sorts (Prefix.empty J)

def outline (site : Site.{m,u} (VarLabel := VarLabel) sorts registry) : Outline sorts registry VarLabel :=
  ⟨site.source, site.parameter.1, site.resultToken, site.resultSort, site.parameters⟩

def Outline.at (data : Outline sorts registry VarLabel) (context : Context.{u}) (point : context.At data.dimension)
    (reads : sorts.denotes data.token data.sort) : Site.{m,u} (VarLabel := VarLabel) sorts registry :=
  ⟨data.source, context, ⟨data.dimension, point⟩, data.token, data.sort, reads, data.parameters⟩

theorem outline_equal {first : Site.{m,u} (VarLabel := VarLabel) sorts registry}
    {next : Site.{m,v} (VarLabel := VarLabel) sorts registry} (same : SiteAgreement first next) :
    outline first = outline next := by
  rcases same with ⟨source, grade, token, sort, params⟩
  unfold outline
  rw [source, grade, token, sort, params]

abbrev RawTable (SortLabel VarLabel Token : Type m) :=
  (Address : Type m) × Table SortLabel VarLabel Token Address Address

/-- Package the raw generated table with its dependent companion
address type. This includes both original and right-tagged sites. -/
def rawAllocation (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) :
    RawTable SortLabel VarLabel Token :=
  ⟨CompanionAddresses sites, Allocated.table (withCompanions sites)⟩

private theorem raw_of_same_outline (data : Index → Outline sorts registry VarLabel)
    (first : Index → Context.{u}) (next : Index → Context.{v})
    (left : ∀ position, (first position).At (data position).dimension)
    (right : ∀ position, (next position).At (data position).dimension)
    (sortRead : ∀ position, sorts.denotes (data position).token (data position).sort) :
    rawAllocation (Token := Token) (fun position => (data position).at (first position) (left position) (sortRead position)) =
      rawAllocation (Token := Token) (fun position => (data position).at (next position) (right position) (sortRead position)) := by
  refine Sigma.ext ?_ ?_
  · rfl
  · let initial := fun position => (data position).at (first position) (left position) (sortRead position)
    let terminal := fun position => (data position).at (next position) (right position) (sortRead position)
    have declares :
        (fun position : CompanionAddresses initial => (withCompanions initial position).emit (Token := Token)) =
          (fun position : CompanionAddresses initial => (withCompanions terminal position).emit (Token := Token)) := by
      funext position
      cases position <;> rfl
    exact heq_of_eq (congrArg (Table.mk Allocated.addressNames) declares)

variable (first : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (next : Index → Site.{m,v} (VarLabel := VarLabel) sorts registry)
  (same : ∀ position, SiteAgreement (first position) (next position))

include same in
/-- Equal allocation data yields the identical raw table after
transporting the dependent address type. -/
theorem raw_eq : rawAllocation (Token := Token) first = rawAllocation (Token := Token) next := by
  let firstData := fun position => outline (first position)
  let nextData := fun position => outline (next position)
  have outlines : firstData = nextData := funext fun position => outline_equal (same position)
  have compare (initial terminal : Index → Outline sorts registry VarLabel) (agrees : initial = terminal)
      (firstContext : Index → Context.{u}) (nextContext : Index → Context.{v})
      (firstPoint : ∀ position, (firstContext position).At (initial position).dimension)
      (nextPoint : ∀ position, (nextContext position).At (terminal position).dimension)
      (firstRead : ∀ position, sorts.denotes (initial position).token (initial position).sort)
      (nextRead : ∀ position, sorts.denotes (terminal position).token (terminal position).sort) :
      rawAllocation (Token := Token) (fun position => (initial position).at (firstContext position) (firstPoint position)
        (firstRead position)) =
        rawAllocation (Token := Token) (fun position => (terminal position).at (nextContext position) (nextPoint position)
          (nextRead position)) := by
    cases agrees
    exact raw_of_same_outline initial firstContext nextContext firstPoint nextPoint firstRead
  exact compare firstData nextData outlines
    (fun position => (first position).context) (fun position => (next position).context)
    (fun position => (first position).parameter.2) (fun position => (next position).parameter.2)
    (fun position => (first position).sortRead) (fun position => (next position).sortRead)

private theorem checked_eq_of_raw_eq (original target : RawTable SortLabel VarLabel Token)
    (agrees : original = target) (old : Table.Checked sorts original.2) (new : Table.Checked sorts target.2) :
    HEq old new := by
  subst target
  have firstRead := Table.check_replay sorts original.2 Assembly.classical Assembly.classical_complete old
  have nextRead := Table.check_replay sorts original.2 Assembly.classical Assembly.classical_complete new
  exact heq_of_eq (Option.some.inj (firstRead.symm.trans nextRead))

def checkedAllocation (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) :
    (raw : RawTable SortLabel VarLabel Token) × Table.Checked sorts raw.2 :=
  ⟨rawAllocation sites, Allocated.checked (withCompanions sites)⟩

include same in
/-- The real deterministic named header checker gives the same checked
table, including all dependent input heads and result grades. -/
theorem checked_eq : checkedAllocation (Token := Token) first = checkedAllocation (Token := Token) next :=
  Sigma.ext (raw_eq first next same) (checked_eq_of_raw_eq _ _ (raw_eq first next same) _ _)

section Addresses

include same in
theorem beta_addresses_eq :
    {position : Index // (first position).source.IsBeta} =
      {position : Index // (next position).source.IsBeta} :=
  congrArg Subtype (funext fun position => congrArg Occurrence.IsBeta (same position).source)

include same in
theorem addresses_eq : CompanionAddresses first = CompanionAddresses next :=
  congrArg (fun beta : Type m => Index ⊕ beta) (beta_addresses_eq first next same)

def address (old : CompanionAddresses first) : CompanionAddresses next :=
  cast (addresses_eq first next same) old

private theorem cast_companion_address {firstBeta nextBeta : Index → Prop}
    (agrees : firstBeta = nextBeta) (position : Index ⊕ Subtype firstBeta) :
    cast (congrArg (fun beta : Index → Prop => Index ⊕ Subtype beta) agrees) position =
      match position with
      | .inl original => .inl original
      | .inr companion => .inr ⟨companion.val, (congrFun agrees companion.val) ▸ companion.property⟩ := by
  cases agrees
  cases position <;> rfl

theorem address_exact (old : CompanionAddresses first) :
    address first next same old =
      match old with
      | .inl original => .inl original
      | .inr companion => .inr ⟨companion.val,
        (congrArg Occurrence.IsBeta (same companion.val).source) ▸ companion.property⟩ := by
  let agrees : (fun position => (first position).source.IsBeta) = (fun position => (next position).source.IsBeta) :=
    funext fun position => congrArg Occurrence.IsBeta (same position).source
  have moved := cast_companion_address agrees old
  cases old <;> exact moved

@[simp] theorem address_original (position : Index) :
    address first next same (.inl position) = .inl position :=
  address_exact first next same (.inl position)

@[simp] theorem address_companion (position : {position : Index // (first position).source.IsBeta}) :
    address first next same (.inr position) = .inr ⟨position.val,
      (congrArg Occurrence.IsBeta (same position.val).source) ▸ position.property⟩ :=
  address_exact first next same (.inr position)

def rawOperation (op : (Allocated.table (Token := Token) (withCompanions first)).RawOperation) :
    (Allocated.table (Token := Token) (withCompanions next)).RawOperation :=
  cast (congrArg (fun package : RawTable SortLabel VarLabel Token => package.2.RawOperation)
    (raw_eq first next same)) op

private theorem raw_lookup_transport {old new : RawTable SortLabel VarLabel Token}
    (agrees : old = new) (position : old.1) (tokens : List Token) :
    (old.2.rawLookup (position, tokens)).map
        (cast (congrArg (fun entry : RawTable SortLabel VarLabel Token => entry.2.RawOperation) agrees)) =
      new.2.rawLookup (cast (congrArg Sigma.fst agrees) position, tokens) := by
  cases agrees
  change (old.2.rawLookup (position, tokens)).map id = old.2.rawLookup (position, tokens)
  cases old.2.rawLookup (position, tokens) <;> rfl

theorem raw_lookup (position : CompanionAddresses first) (tokens : List Token) :
    ((Allocated.table (Token := Token) (withCompanions first)).rawLookup (position, tokens)).map
      (rawOperation first next same) =
    (Allocated.table (Token := Token) (withCompanions next)).rawLookup (address first next same position, tokens) :=
  raw_lookup_transport (raw_eq first next same) position tokens

theorem rawOp_exact (position : CompanionAddresses first) :
    rawOperation first next same (Allocated.rawOp (Token := Token) (withCompanions first) position) =
      Allocated.rawOp (Token := Token) (withCompanions next) (address first next same position) := by
  have names := raw_lookup first next same position ([] : List Token)
  simp only [Allocated.raw_lookup, List.isEmpty_nil, ite_true, Option.map_some] at names
  exact Option.some.inj names

end Addresses

section AppendedHeaders

abbrev CheckedTable (sorts : Names SortLabel J.Obj) :=
  (raw : RawTable SortLabel VarLabel Token) × Table.Checked sorts raw.2

variable {Old Label : Type m} {old : Table SortLabel VarLabel Token Old Label}
  (before : Table.Checked sorts old)

private abbrev appendHeader (allocated : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts) :=
  Table.appendChecked old allocated.1.2 sorts before allocated.2

def appendedOperation (op : (Allocated.appendedHeader (withCompanions first) before).signature.Operation) :
    (Allocated.appendedHeader (withCompanions next) before).signature.Operation :=
  cast (congrArg (fun allocated => (appendHeader before allocated).signature.Operation)
    (checked_eq first next same)) op

private theorem appended_lookup_transport
    {old next : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
    (agrees : old = next) (position : old.1.1) (tokens : List Token) :
    ((appendHeader before old).names.lookup (Sum.inr position, tokens)).map
      (cast (congrArg (fun allocated => (appendHeader before allocated).signature.Operation) agrees)) =
    (appendHeader before next).names.lookup (Sum.inr (cast (congrArg (fun allocated => allocated.1.1) agrees) position), tokens) := by
  cases agrees
  change ((appendHeader before old).names.lookup (Sum.inr position, tokens)).map id =
    (appendHeader before old).names.lookup (Sum.inr position, tokens)
  cases (appendHeader before old).names.lookup (Sum.inr position, tokens) <;> rfl

/-- Checking the actual joined name and its original token tape
commutes with transport, including rejection. -/
theorem appended_lookup (position : CompanionAddresses first) (tokens : List Token) :
    ((Allocated.appendedHeader (withCompanions first) before).names.lookup (Sum.inr position, tokens)).map
      (appendedOperation first next same before) =
    (Allocated.appendedHeader (withCompanions next) before).names.lookup
      (Sum.inr (address first next same position), tokens) :=
  appended_lookup_transport before (checked_eq first next same) position tokens

theorem appendedOp_exact (position : CompanionAddresses first) :
    appendedOperation first next same before (Allocated.appendedOp (withCompanions first) before position) =
      Allocated.appendedOp (withCompanions next) before (address first next same position) := by
  have names := appended_lookup first next same before position ([] : List Token)
  simp only [Allocated.appended_lookup, List.isEmpty_nil, ite_true, Option.map_some] at names
  exact Option.some.inj names

private theorem head_transport {initial terminal : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
    (agrees : initial = terminal) (operation : (appendHeader before initial).signature.Operation) :
    (appendHeader before terminal).signature.head
      (cast (congrArg (fun allocated => (appendHeader before allocated).signature.Operation) agrees) operation) =
    (appendHeader before initial).signature.head operation := by
  cases agrees
  rfl

theorem appended_head_eq (position : CompanionAddresses first) :
    (Allocated.appendedHeader (withCompanions next) before).signature.head
      (Allocated.appendedOp (withCompanions next) before (address first next same position)) =
    (Allocated.appendedHeader (withCompanions first) before).signature.head
      (Allocated.appendedOp (withCompanions first) before position) := by
  rw [← appendedOp_exact first next same before]
  exact head_transport before (checked_eq first next same) _

def appendedRawOperation (op : (Table.append old (Allocated.table (Token := Token) (withCompanions first))).RawOperation) :
    (Table.append old (Allocated.table (Token := Token) (withCompanions next))).RawOperation :=
  cast (congrArg (fun allocated : RawTable SortLabel VarLabel Token => (Table.append old allocated.2).RawOperation)
    (raw_eq first next same)) op

private theorem append_raw_transport (old : Table SortLabel VarLabel Token Old Label)
    {a b : RawTable SortLabel VarLabel Token} (agrees : a = b) (operation : a.2.RawOperation) :
    cast (congrArg (fun allocated : RawTable SortLabel VarLabel Token => (Table.append old allocated.2).RawOperation) agrees)
      (Table.newRaw old a.2 operation) =
    Table.newRaw old b.2 (cast (congrArg (fun allocated : RawTable SortLabel VarLabel Token => allocated.2.RawOperation)
      agrees) operation) := by
  cases agrees
  rfl

theorem appended_address_eq (position : CompanionAddresses first) :
    appendedRawOperation (old := old) first next same
      ((Allocated.appendedHeader (withCompanions first) before).rawOperation
        (Allocated.appendedOp (withCompanions first) before position)) =
    (Allocated.appendedHeader (withCompanions next) before).rawOperation
      (Allocated.appendedOp (withCompanions next) before (address first next same position)) := by
  rw [Allocated.appended_address, Allocated.appended_address]
  exact (append_raw_transport old (raw_eq first next same)
    (Allocated.rawOp (Token := Token) (withCompanions first) position)).trans
      (congrArg (Table.newRaw old _) (rawOp_exact first next same position))

end AppendedHeaders

section NativeAdmission

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

set_option hygiene false in
local notation "FirstTable" => Allocated.table (Token := Token) (withCompanions first)
set_option hygiene false in
local notation "NextTable" => Allocated.table (Token := Token) (withCompanions next)

variable (original : Additions (J := J) earlier.table FirstTable)

/-- Reuse the original written guard data over the equal allocated
table, including both domain clauses and signed cells. -/
def carriedAdditions : Additions (J := J) earlier.table NextTable :=
  cast (congrArg (fun allocated : RawTable SortLabel VarLabel Token => Additions (J := J) earlier.table allocated.2)
    (raw_eq first next same)) original

private def requestOf (allocated : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts)
    (clauses : Additions (J := J) earlier.table allocated.1.2) : AdaptiveSequential.Request earlier :=
  ⟨allocated.1.1, allocated.1.1, allocated.1.2, allocated.2, clauses⟩

private theorem request_transport {initial terminal : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
    (agrees : initial = terminal) (clauses : Additions (J := J) earlier.table initial.1.2) :
    requestOf earlier initial clauses =
    requestOf earlier terminal (cast (congrArg (fun allocated : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts =>
      Additions (J := J) earlier.table allocated.1.2) agrees) clauses) := by
  cases agrees
  rfl

/-- The new request is the actual original request when its additions
are carried along the generated table equality. -/
theorem request_eq :
    Allocated.request (withCompanions first) earlier original =
      Allocated.request (withCompanions next) earlier (carriedAdditions first next same earlier original) :=
  request_transport earlier (checked_eq first next same) original

variable (nextAdditions : Additions (J := J) earlier.table NextTable)
  (reused : carriedAdditions first next same earlier original = nextAdditions)

private theorem additions_transport_eq {initial terminal : RawTable SortLabel VarLabel Token}
    (agrees : initial = terminal) (old : Additions (J := J) earlier.table initial.2)
    (new : Additions (J := J) earlier.table terminal.2)
    (domains : HEq old.arguments new.arguments)
    (indices : old.IndexLaw = new.IndexLaw) (indexRules : HEq (@old.index) (@new.index))
    (cells : old.Identity = new.Identity) (cellRules : HEq old.identity new.identity) :
    cast (congrArg (fun allocated : RawTable SortLabel VarLabel Token => Additions (J := J) earlier.table allocated.2)
      agrees) old = new := by
  cases agrees
  rcases old with ⟨oldDomains, oldIndices, oldRules, oldCells, oldSigned⟩
  rcases new with ⟨newDomains, newIndices, newRules, newCells, newSigned⟩
  dsimp only at domains indices indexRules cells cellRules
  cases indices
  cases cells
  obtain rfl := eq_of_heq domains
  obtain rfl := eq_of_heq indexRules
  obtain rfl := eq_of_heq cellRules
  rfl

/-- Independently prepared additions are reusable when their exact
domain fields, named index laws and named signed cells agree. -/
theorem carriedAdditions_eq_of_fields
    (domains : HEq original.arguments nextAdditions.arguments)
    (indices : original.IndexLaw = nextAdditions.IndexLaw) (indexRules : HEq (@original.index) (@nextAdditions.index))
    (cells : original.Identity = nextAdditions.Identity) (cellRules : HEq original.identity nextAdditions.identity) :
    carriedAdditions first next same earlier original = nextAdditions :=
  additions_transport_eq earlier (raw_eq first next same) original nextAdditions domains indices indexRules cells cellRules

include reused in
theorem request_eq_of_additions :
    Allocated.request (withCompanions first) earlier original =
      Allocated.request (withCompanions next) earlier nextAdditions := by
  rw [← reused]
  exact request_eq first next same earlier original

set_option hygiene false in
local notation "Original" => Allocated.request (withCompanions first) earlier original
set_option hygiene false in
local notation "Target" => Allocated.request (withCompanions next) earlier nextAdditions

def evidence (old : (Original).Evidence) : (Target).Evidence :=
  cast (congrArg AdaptiveSequential.Request.Evidence (request_eq_of_additions first next same earlier
    original nextAdditions reused)) old

private theorem admit_transport {initial terminal : AdaptiveSequential.Request earlier} (agrees : initial = terminal) :
    initial.admit.map (cast (congrArg AdaptiveSequential.Request.Evidence agrees)) = terminal.admit := by
  cases agrees
  change initial.admit.map id = initial.admit
  cases initial.admit <;> rfl

/-- Transport the actual native admission result, including rejection.
No admission result is assumed in this comparison. -/
theorem admit_exact :
    (Original).admit.map (evidence first next same earlier original nextAdditions reused) = (Target).admit :=
  admit_transport earlier (request_eq_of_additions first next same earlier original nextAdditions reused)

include reused in
theorem admits_iff : (Original).admit.isSome ↔ (Target).admit.isSome := by
  rw [← admit_exact first next same earlier original nextAdditions reused, Option.isSome_map]

private theorem next_transport {initial terminal : AdaptiveSequential.Request earlier}
    (agrees : initial = terminal) (accepted : initial.Evidence) :
    terminal.next (cast (congrArg AdaptiveSequential.Request.Evidence agrees) accepted) = initial.next accepted := by
  cases agrees
  rfl

theorem next_exact (accepted : (Original).Evidence) :
    (Target).next (evidence first next same earlier original nextAdditions reused accepted) =
      (Original).next accepted :=
  next_transport earlier (request_eq_of_additions first next same earlier original nextAdditions reused) accepted

end NativeAdmission

end NatCubical.Glue.Sections.SignatureOutputSiteAllocationReindex
