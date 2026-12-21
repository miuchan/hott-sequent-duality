import CubicalSignatureAdaptiveFiniteWindowSemantics

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveInfiniteWindowExample

open Signature LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open ProfileCompiler
open PointwiseCompiler (BodyReading DomainReading)
open AppendConstruction
open GeneratedPrefixes (Address)
open ScopedDependencyAssembly (ScopedRaw Selection Needs)

private abbrev Sorts := UnboundedProfile.sorts
private abbrev ModelChain := UnboundedProfile.chain
private abbrev Root := Nat ⊕ Bool

private def rootNames : Names Root Root where
  lookup := some
  denotes name root := name = root
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def sortNames : Names Unit Sorts.Obj where
  lookup _ := some ()
  denotes _ sort := () = sort
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def noNames {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private abbrev foldRoot : Root := .inr false
private abbrev cellRoot : Root := .inr true

/-- The written declarations have countably many nullary points,
one Nat-ary operation, and a nullary cell of dimension one. -/
private def table : ProfileCompiler.Table Unit Unit Unit Root Root where
  names := rootNames
  declare
    | .inl _ => .result noNames (.literal () 0)
    | .inr false => .product Nat noNames (fun _ => .literal () 0) (.result noNames (.literal () 0))
    | .inr true => .result noNames (.literal () 1)

private def header : table.Checked sortNames where
  declarations
    | .inl _ => ⟨.result () 0,.result,.result (.literal rfl)⟩
    | .inr false => ⟨.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0),.product .result,
      .product (fun _ => .literal rfl) (.result (.literal rfl))⟩
    | .inr true => ⟨.result () 1,.result,.result (.literal rfl)⟩

private def sortEq : DecidableEq Sorts.Obj := inferInstanceAs (DecidableEq Unit)

private abbrev name (root : Root) : Root × List Unit := (root,[])

private def constantRaw (n : Nat) : Term (J := Sorts) table :=
  .call (name (.inl n)) fun actual slot => by

    have lookup : table.rawLookup (name (.inl n)) = some ⟨.inl n,PUnit.unit⟩ := rfl
    have empty : table.rawLayout actual.val = .empty :=
      congrArg table.rawLayout (Option.some.inj (actual.property.symm.trans lookup))
    exact (cast (congrArg Layout.Slot empty) slot).elim

private def rawFoldReference : table.RawReference (name foldRoot) :=
  ⟨⟨foldRoot,PUnit.unit⟩,rfl⟩

private def foldSlot (ref : table.RawReference (name foldRoot))
    (slot : (table.rawLayout ref.val).Slot) : Nat := by
  have same : ref = rawFoldReference :=
    Subtype.ext (Option.some.inj (ref.property.symm.trans rawFoldReference.property))
  subst ref
  exact slot.elim PEmpty.elim id

private def foldRaw : Term (J := Sorts) table :=
  .call (name foldRoot) fun ref slot => constantRaw (foldSlot ref slot)

private def allDomains (op : table.RawOperation) : Domains (J := Sorts) table (table.rawLayout op) :=
  match op with
  | ⟨.inl _,_⟩ => .empty
  | ⟨.inr false,_⟩ => .extend .empty noNames fun _ => none
  | ⟨.inr true,_⟩ => .empty

private def body : Body (J := Sorts) table where
  arguments := allDomains
  IndexLaw _ _ := PEmpty
  index empty := empty.elim
  Identity := Unit
  identity _ := ⟨name cellRoot,0,fun _ => noNames,fun _ _ => foldRaw⟩

private def constantOp (n : Nat) : header.signature.Operation := ⟨.inl n,PUnit.unit⟩
private def foldOp : header.signature.Operation := ⟨foldRoot,PUnit.unit⟩
private def cellOp : header.signature.Operation := ⟨cellRoot,PUnit.unit⟩

private def pointReference (n : Nat) : header.names.Reference (name (.inl n)) :=
  ⟨constantOp n,⟨rfl,rfl⟩⟩

private def foldReference : header.names.Reference (name foldRoot) :=
  ⟨foldOp,⟨rfl,rfl⟩⟩

private def cellReference : header.names.Reference (name cellRoot) :=
  ⟨cellOp,⟨rfl,rfl⟩⟩

private theorem fit_fold : header.inputFit foldOp = Layout.Fits.extend Layout.Fits.empty :=
  Subsingleton.elim _ _

private noncomputable def readDomains (op : header.signature.Operation) :
    DomainReading Sorts table (header.inputFit op) (body.arguments (header.rawOperation op)) := by
  rcases op with ⟨root,choice⟩
  cases root with
  | inl n =>
    have same : header.inputFit (⟨.inl n,choice⟩ : header.signature.Operation) = Layout.Fits.empty :=
      Subsingleton.elim _ _
    rw [same]
    exact .empty
  | inr group =>
    cases group
    · have same : header.inputFit (⟨foldRoot,choice⟩ : header.signature.Operation) =
          Layout.Fits.extend Layout.Fits.empty := Subsingleton.elim _ _
      rw [same]
      exact .extend .empty fun _ => PUnit.unit
    · have same : header.inputFit (⟨cellRoot,choice⟩ : header.signature.Operation) = Layout.Fits.empty :=
        Subsingleton.elim _ _
      rw [same]
      exact .empty

private noncomputable def reading : BodyReading header body :=
  ⟨readDomains, fun address => address.2.2.elim⟩

private def constantCode (n : Nat) : Code header.signature (header.signature.head cellOp).inputs.scope () 0 :=
  .apply (constantOp n) fun empty => empty.elim

private def foldCode : Code header.signature (header.signature.head cellOp).inputs.scope () 0 :=

  .apply foldOp fun slot => by
    rcases slot with impossible | n
    · exact impossible.elim
    · exact constantCode n

private theorem foldSlot_calculates (ref : table.RawReference (name foldRoot))
    (layout : table.rawLayout ref.val = .extend .empty Nat) (n : Nat) :
    foldSlot ref (cast (congrArg Layout.Slot layout.symm) (.inr n)) = n := by
  have same : ref = rawFoldReference :=
    Subtype.ext (Option.some.inj (ref.property.symm.trans rawFoldReference.property))
  subst ref
  rfl

private theorem fold_reads {vars : Names Unit (header.signature.head cellOp).inputs.scope.Variable} :
    DeclarativeRaw.Named.Reads vars (foldRaw.lower header) foldCode := by
  change DeclarativeRaw.Named.Reads vars (DeclarativeRaw.Named.Raw.call (name foldRoot) _) foldCode
  apply DeclarativeRaw.Named.Reads.call foldReference
  intro slot

  cases slot with
  | inl empty => exact empty.elim
  | inr n =>
    have readSlot : foldSlot (header.rawReference foldReference)
      ((header.inputFit foldOp).decode (.inr n)) = n := by
      rw [fit_fold]
      exact foldSlot_calculates (header.rawReference foldReference) rfl n
    change DeclarativeRaw.Named.Reads vars
      ((constantRaw (foldSlot (header.rawReference foldReference) ((header.inputFit foldOp).decode (.inr n)))).lower header)
      (constantCode n)
    rw [readSlot]
    apply DeclarativeRaw.Named.Reads.call (pointReference n)
    intro impossible
    exact impossible.elim

private structure NoGuards {arity : Arity Sorts} (ctx : Context header.signature arity) : Prop where
  absent : ctx.Guard → False
  prefixes : ∀ domains : Signature.Domains header.signature,
    AdaptiveGuards.PrefixReads (C := ModelChain) domains ctx

private noncomputable def checkEmpty {arity : Arity Sorts} {fit : Layout.Fits Sorts .empty arity}
    (entry : DomainReading Sorts table fit (.empty : Domains (J := Sorts) table .empty)) :
    { check : DeclarativeRaw.Named.Telescope.Checked (entry.print header) // NoGuards check.context } := by
  cases entry
  exact ⟨⟨.empty,.empty⟩,⟨PEmpty.elim,fun _ => True.intro⟩⟩

private noncomputable def checkFold {arity : Arity Sorts} {fit : Layout.Fits Sorts (.extend .empty Nat) arity}
    (entry : DomainReading Sorts table fit (.extend .empty noNames (fun _ => none))) :
    { check : DeclarativeRaw.Named.Telescope.Checked (entry.print header) // NoGuards check.context } := by
  cases entry with
  | extend earlier fields =>
    cases earlier
    refine ⟨⟨.extend .empty (fun _ => none),.extend .empty (fun _ => .absent)⟩,⟨?_,?_⟩⟩
    · rintro (absent | present)
      · exact absent.elim
      · exact Bool.noConfusion present.property
    · intro domains
      exact ⟨True.intro,fun index => Bool.noConfusion index.property⟩

private noncomputable def domainScope (op : header.signature.Operation) :
    { check : DeclarativeRaw.Named.Telescope.Checked (reading.named.arguments op) // NoGuards check.context } := by
  rcases op with ⟨root,choice⟩
  cases root with
  | inl n => exact checkEmpty (readDomains ⟨.inl n,choice⟩)
  | inr branch =>
    cases branch
    · exact checkFold (readDomains ⟨foldRoot,choice⟩)
    · exact checkEmpty (readDomains ⟨cellRoot,choice⟩)

private noncomputable def resolvedScope : reading.named.Scoped where
  arguments op := (domainScope op).val
  indices name := name.2.2.elim
  cells _ := ⟨cellReference,fun _ => ⟨foldCode,fold_reads⟩⟩

private noncomputable def source : ScopedRaw header body where
  reads := reading
  scope := resolvedScope
  dimensions _ := rfl

private theorem guards : AdaptiveGuards.Scoped.Conditions resolvedScope.directShape ModelChain := by
  refine ⟨fun op => (domainScope op).property.prefixes _,fun law => law.2.2.elim,
    source.dimensions,?_⟩
  intro endpoint
  change foldCode.Licensed resolvedScope.directShape.domains ModelChain
    (AdaptiveGuards.Writer (resolvedScope.directShape.domains.context cellOp))
  apply Code.Licensed.apply
  · rintro (absent | n)
    · exact absent.elim
    · change (constantCode n).Licensed _ _ _
      apply Code.Licensed.apply
      · intro absent
        exact absent.elim
      · exact fun guard => False.elim ((domainScope (constantOp n)).property.absent guard)
  · exact fun guard => False.elim ((domainScope foldOp).property.absent guard)

/-- The unmodified adaptive checker accepts the given raw syntax
using an actual pointwise guard proof for its Nat-indexed endpoint. -/
noncomputable def accepted : AdaptiveSequential.Compiled ModelChain sortNames sortEq body :=
  ⟨header,reading.named,BodyReading.lower header sortEq body reading,resolvedScope,guards⟩

theorem checker_accepts : AdaptiveSequential.check body ModelChain sortNames sortEq = some accepted :=
  AdaptiveSequential.check_replay body accepted

private def rawCellReference : table.RawReference (name cellRoot) :=
  ⟨⟨cellRoot,PUnit.unit⟩,rfl⟩

private def rawPointReference (n : Nat) : table.RawReference (name (.inl n)) :=
  ⟨⟨.inl n,PUnit.unit⟩,rfl⟩

/-- Every nullary root is read by each actual written endpoint,
at its own argument position in the Nat-ary operation. -/
theorem point_occurs (n : Nat) (side : Bool) :
    DependencyProvenance.rawCellEndpoint (.inl n) (body.identity ()) side := by
  refine ⟨rawCellReference,.inr ?_⟩
  refine ⟨rawFoldReference,.inr ⟨.inr n,?_⟩⟩
  change DependencyProvenance.term (.inl n) (constantRaw n)
  exact ⟨rawPointReference n,.inl rfl⟩

theorem point_required (n : Nat) :
    Needs header body (.root (.inl n)) (.cell ()) :=
  Needs.cell (header := header) (body := body) (root := .inl n) () false (point_occurs n false)

private def keyIndex : Address body → Nat
  | .root (.inl n) => n
  | _ => 0

private theorem bounded_index (entries : List (Address body)) (key : Address body) (present : key ∈ entries) :
    keyIndex key ≤ entries.foldr (fun address upper => Nat.max (keyIndex address) upper) 0 := by
  induction entries with
  | nil => cases present
  | cons head tail ih =>
    rcases List.mem_cons.mp present with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

/-- The checked cell has no finite dependency-closed window, for this actual compiler-accepted raw source. -/
theorem no_finite_cell_window (window : Selection header body) (here : window.keeps (.cell ())) :
    ¬ AdaptiveFiniteWindows.FiniteSelection header body window := by
  rintro ⟨entries,lists⟩
  let upper := entries.foldr (fun address bound => Nat.max (keyIndex address) bound) 0
  let point : Address body := .root (.inl (upper+1))
  have present : point ∈ entries := (lists point).mp (window.closed (point_required (upper+1)) here)
  exact Nat.not_succ_le_self upper (bounded_index entries point present)

theorem no_finite_checked_cover :
    ¬ Nonempty (AdaptiveFiniteWindows.FiniteWindows header body source (C := ModelChain) (sortEq := sortEq)) := by
  rintro ⟨data⟩
  obtain ⟨level,checked⟩ := data.covered (.cell ())
  exact no_finite_cell_window (data.windows level) checked (data.finite level)

/-- The least window at an original address uses its whole transitive
dependency closure. The index type stays small for this infinite source. -/
def principalWindow (key : Address body) : Selection header body :=
  AdaptiveFiniteWindows.requested header body [key]

private theorem principal_guards (key : Address body) :
    AdaptiveGuards.Scoped.Conditions
      (ScopedDependencyAssembly.scopedSource source (principalWindow key) sortEq).checked.directShape ModelChain :=
  ScopedDependencyAssembly.conditions_restrict source ModelChain sortEq (principalWindow key) guards

theorem principal_compiler_accepts (key : Address body) :
    (AdaptiveSequential.check (ScopedDependencyAssembly.scopedSource source (principalWindow key) sortEq).raw
      ModelChain sortNames sortEq).isSome :=
  (AdaptiveFiniteWindows.window_accepts_iff header body source (principalWindow key)).mpr (principal_guards key)

noncomputable def principalPrefix (key : Address body) : PrefixLimits.Prefix (C := ModelChain) header body :=
  AdaptiveFiniteWindows.asPrefix header body source (principalWindow key) (principal_guards key)

/-- The ordinary prefix assembly sees all original roots and the
actual one-dimensional cell, even in the absence of a finite cover. -/
theorem principalCover : PrefixLimits.Cover header body principalPrefix :=
  AdaptiveFiniteWindows.actual_cover header body source principalWindow principal_guards
    (fun key => ⟨key,AdaptiveFiniteWindows.requested_contains header body (List.mem_singleton_self _)⟩)

theorem principal_replays_original :
    PrefixLimits.compile (sortEq := sortEq) principalCover = accepted :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) principalCover).symm.trans checker_accepts)

private theorem no_dependency_of_point {child parent : Address body}
    (dependency : Needs header body child parent) (n : Nat) (equal : parent = .root (.inl n)) : False := by
  cases dependency with
  | domain op uses =>
    rcases op with ⟨root,choice⟩
    have same : root = .inl n := Address.root.inj equal
    subst root
    exact uses
  | index _ _ => cases equal
  | cell _ _ _ => cases equal

/-- The point windows are genuinely proper pieces of the compiled
union. They retain just their own name among the nullary roots. -/
theorem point_window_exact (n k : Nat) :
    (principalWindow (.root (.inl n))).keeps (.root (.inl k)) ↔ k = n := by
  constructor
  · rintro ⟨parent,atParent,already⟩
    have anchor := List.mem_singleton.mp atParent
    subst parent
    rcases already with same | path
    · cases same
      rfl
    · cases path with
      | single one => exact (no_dependency_of_point one n rfl).elim
      | tail _ last => exact (no_dependency_of_point last n rfl).elim
  · intro same
    subst k
    exact AdaptiveFiniteWindows.requested_contains header body (List.mem_singleton_self _)

private noncomputable def acceptedStage : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) ModelChain sortNames sortEq :=
  ⟨Root,Root,table,body,accepted⟩

private abbrev endpointLaw (side : Bool) : acceptedStage.written.Law () 0 := .endpoint () side

/-- Both signed endpoint observations compute the actual Nat-indexed
application on every canonical cell row. -/
theorem endpoint_computes (base : Diagram.{0,0,0} Sorts) (side : Bool)
    (row : (acceptedStage.written.model ModelChain base).Row (acceptedStage.written.equation (endpointLaw side)).op) :
    let eq := acceptedStage.written.equation (endpointLaw side)
    let table := acceptedStage.written.model ModelChain base
    DemandTerm.Eval table (fun slot => table.input row slot) (foldCode.lower ModelChain)
      ((eq.lower ModelChain).observe (table.output row)) :=
  ConsequentLaws.canonical_computes acceptedStage.written base acceptedStage.certificate.typed (endpointLaw side) row

section Derived

open PrefixLimits.CoverModels

variable {X : Diagram.{0,0,0} Sorts} (seed : MatchingRows (parts := principalPrefix) X)

noncomputable def freeMappingContraction (target :
    (AdaptiveCoverDerivedElimination.separatedCategory (sortEq := sortEq) principalCover seed).Obj) :=
  AdaptiveCoverDerivedElimination.mappingContraction principalCover seed target

variable (display : AdaptiveCoverRelativeElimination.Displayed principalCover (sortEq := sortEq) seed)

/-- The guarded derived section theorem applies to the original
infinite-window example with arbitrary actual assigned seed rows. -/
noncomputable def derivedSectionContraction :=
  AdaptiveCoverDerivedElimination.displayedSectionContraction principalCover seed display

theorem center_reads_eliminator :
    (AdaptiveCoverDerivedElimination.initialMap principalCover seed
      (AdaptiveCoverDerivedElimination.displayedSeparated principalCover seed display)).val.carrier = display.sectionMap :=
  AdaptiveCoverDerivedElimination.center_is_local_elimination principalCover seed display

end Derived

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.AdaptiveInfiniteWindowExample
