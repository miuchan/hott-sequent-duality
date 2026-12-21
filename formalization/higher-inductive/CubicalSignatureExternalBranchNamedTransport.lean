import CubicalSignatureExternalBranchTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation

open DeclarativeRaw.Named (Names)

universe m
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {oldHeader : Table.Checked sorts old} {newHeader : Table.Checked sorts new}

/-- An exact typed counterpart to a raw address translation. The head
    comparison determines the transports of all dependent slots. -/
structure CheckedAlignment (addresses : Addresses old new)
    (oldHeader : Table.Checked sorts old) (newHeader : Table.Checked sorts new) where
  operation : newHeader.signature.Operation → oldHeader.signature.Operation
  head : ∀ op, oldHeader.signature.head (operation op) = newHeader.signature.head op
  raw : ∀ op, oldHeader.rawOperation (operation op) = addresses.operation (newHeader.rawOperation op)
  lookup : ∀ label, oldHeader.names.lookup label = (newHeader.names.lookup (addresses.name label)).map operation

namespace CheckedAlignment

variable {addresses : Addresses old new} (alignment : CheckedAlignment addresses oldHeader newHeader)

def leftCheckedReference {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : newHeader.names.Reference (addresses.name label)) : oldHeader.names.Reference label := by
  refine ⟨alignment.operation ref.val, (oldHeader.names.exact _ _).mp ?_⟩
  have known := alignment.lookup label
  exact known.trans (congrArg (fun table => table.map alignment.operation) ((newHeader.names.exact _ _).mpr ref.property))

theorem rawOperation_checked (op : newHeader.signature.Operation) :
    oldHeader.rawOperation (alignment.operation op) = addresses.operation (newHeader.rawOperation op) := alignment.raw op

theorem raw_checked_reference {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : newHeader.names.Reference (addresses.name label)) :
    oldHeader.rawReference (leftCheckedReference alignment ref) =
      addresses.pull (newHeader.rawReference ref) :=
  Subtype.ext (rawOperation_checked alignment ref.val)

private theorem layout_from_checked (op : newHeader.signature.Operation) :
    old.rawLayout (oldHeader.rawOperation (alignment.operation op)) = new.rawLayout (newHeader.rawOperation op) :=
  (congrArg old.rawLayout (rawOperation_checked alignment op)).trans
    (addresses.layout (newHeader.rawOperation op))

def leftCheckedSlot (op : newHeader.signature.Operation) (slot : (newHeader.signature.head op).inputs.scope.Variable) :
    (oldHeader.signature.head (alignment.operation op)).inputs.scope.Variable :=
  cast (congrArg (fun head => head.inputs.scope.Variable)
    (alignment.head op).symm) slot

private theorem decode_same {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (layout : L₁ = L₂) (arity : A₁ = A₂)
    (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂) (slot : A₂.scope.Variable) :
    HEq (first.decode (cast (congrArg (fun arity => arity.scope.Variable) arity.symm) slot)) (next.decode slot) := by
  cases layout
  cases arity
  have exactFit : first = next := Subsingleton.elim _ _
  cases exactFit
  rfl

theorem checked_slots (op : newHeader.signature.Operation) (slot : (newHeader.signature.head op).inputs.scope.Variable) :
    HEq ((oldHeader.inputFit (alignment.operation op)).decode (leftCheckedSlot alignment op slot))
      ((newHeader.inputFit op).decode slot) :=
  decode_same (layout_from_checked alignment op)
    (congrArg (fun head => head.inputs) (alignment.head op))
    (oldHeader.inputFit (alignment.operation op)) (newHeader.inputFit op) slot

def namedTerm : DeclarativeRaw.Named.Raw VarLabel oldHeader.names → DeclarativeRaw.Named.Raw VarLabel newHeader.names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (namedTerm body)
  | .project i k arrow body => .project i k arrow (namedTerm body)
  | .call name children => .call (addresses.name name) fun ref slot =>
    namedTerm (children (leftCheckedReference alignment ref)
      (leftCheckedSlot alignment ref.val slot))

private theorem same_argument {Index : Type m} {Slots : Index → Type m} {Value : Type (m+1)}
    (args : ∀ ref, Slots ref → Value) {first next : Index} {u : Slots first} {v : Slots next}
    (addresses : first = next) (slots : HEq u v) : args first u = args next v := by
  cases addresses
  cases slots
  rfl

/-- The printed term can be renamed before or after actual profile
    lowering. The equality uses checked name and slot resolution. -/
theorem lower_term (value : Term (J := J) old) :
    (addresses.term value).lower newHeader =
      namedTerm alignment (value.lower oldHeader) := by
  induction value with
  | var _ => rfl
  | restrict d e face _ ih => exact congrArg (DeclarativeRaw.Named.Raw.restrict d e face) ih
  | project i k arrow _ ih => exact congrArg (DeclarativeRaw.Named.Raw.project i k arrow) ih
  | @call name children ih =>
    apply congrArg (DeclarativeRaw.Named.Raw.call (addresses.name name))
    funext ref slot
    let before := leftCheckedReference alignment ref
    let original := oldHeader.rawReference before
    let next := newHeader.rawReference ref
    let position := (newHeader.inputFit ref.val).decode slot
    let pulled := addresses.slot next position
    let earlier := (oldHeader.inputFit before.val).decode (leftCheckedSlot alignment ref.val slot)
    have coords : HEq pulled earlier :=
      (cast_heq _ position).trans (checked_slots alignment ref.val slot).symm
    have argEq : children (addresses.pull next) pulled = children original earlier :=
      same_argument children (raw_checked_reference alignment ref).symm coords
    exact (congrArg (fun child => (addresses.term child).lower newHeader) argEq).trans
      (ih original earlier)

section Telescopes

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named.Assembly (collect collect_exact collect_of_exact)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

def namedIndex {arity : Arity J} {sort : J.Obj} {cube : Nat}
    (written : DeclarativeRaw.Named.IndexDecl VarLabel oldHeader.names arity sort cube) :
    DeclarativeRaw.Named.IndexDecl VarLabel newHeader.names arity sort cube :=
  ⟨written.parent, written.dimension, written.arrow, written.face,
    namedTerm alignment written.expected⟩

def namedTelescope : ∀ {arity : Arity J}, DeclarativeRaw.Named.Telescope VarLabel oldHeader.names arity →
    DeclarativeRaw.Named.Telescope VarLabel newHeader.names arity
  | _, .empty => .empty
  | _, .extend earlier names fields => .extend (namedTelescope earlier) names fun place =>
    (fields place).map (namedIndex alignment)

theorem lower_index {arity : Arity J} (sort : J.Obj) (cube : Nat) (written : Index (J := J) old) :
    (addresses.index written).lower (arity := arity) newHeader sortEq sort cube =
      (written.lower (arity := arity) oldHeader sortEq sort cube).map (namedIndex alignment) := by
  unfold Index.lower
  dsimp only [Addresses.index]
  rw [lower_term]
  cases written.observe.check sortEq sort cube <;> rfl

/-- A successfully lowered dependent table replays every computed
    index and every unoccupied field under the translated headers. -/
theorem lower_telescope_replay (complete : solver.Complete) {layout : Layout.{m}} {arity : Arity J}
    (fits : Layout.Fits J layout arity) (body : Domains (J := J) old layout)
    (read : DeclarativeRaw.Named.Telescope VarLabel oldHeader.names arity)
    (accepted : Domains.lower oldHeader sortEq solver fits body = some read) :
    Domains.lower newHeader sortEq solver fits (addresses.domains body) =
      some (namedTelescope alignment read) := by
  induction fits with
  | empty =>
    cases body
    cases Option.some.inj accepted
    rfl
  | @extend layout arity I sort cube earlier ih =>
    cases body with
    | extend before names fields =>
      rw [Domains.lower] at accepted
      change (Domains.lower oldHeader sortEq solver earlier before).bind _ = some read at accepted
      obtain ⟨beforeRead, beforeAccepted, outer⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨values, supplied, output⟩ := Option.bind_eq_some_iff.mp outer
      have exactIndex := collect_exact solver supplied
      have acceptedShape : read = .extend beforeRead (earlier.bindings names) values := (Option.some.inj output).symm
      subst read
      apply Domains.lower_extend_replay newHeader sortEq solver complete earlier _ names _ _
        (ih before beforeRead beforeAccepted)
        (fun slot => (values slot).map (namedIndex alignment))
      intro slot
      have selected := exactIndex slot
      cases field : fields slot with
      | none =>
        have agreement : values slot = none := (Option.some.inj (by simpa only [field] using selected)).symm
        simp only [agreement, Option.map_none]
      | some index =>
        have observed : ((index.lower oldHeader sortEq (sort slot) (cube slot)).map some) = some (values slot) := by
          simpa only [field] using selected
        obtain ⟨typed, observed, valuesEq⟩ := Option.map_eq_some_iff.mp observed
        rw [← valuesEq]
        simp only [Option.map_some]
        rw [lower_index alignment, observed]
        rfl

end Telescopes

section Laws

def namedBindings {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (old : ∀ ref : oldHeader.names.Reference label, Names VarLabel (oldHeader.signature.head ref.val).inputs.scope.Variable)
    (ref : newHeader.names.Reference (addresses.name label)) : Names VarLabel (newHeader.signature.head ref.val).inputs.scope.Variable :=
  cast (congrArg (fun head => Names VarLabel head.inputs.scope.Variable) (alignment.head ref.val))
    (old (leftCheckedReference alignment ref))

private theorem bindings_agree {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (layout : L₁ = L₂) (arity : A₁ = A₂)
    (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂)
    {old : Names VarLabel L₁.Slot} {new : Names VarLabel L₂.Slot} (agree : HEq old new) :
    next.bindings new = cast (congrArg (fun shape => Names VarLabel shape.scope.Variable) arity) (first.bindings old) := by
  cases layout
  cases arity
  cases agree
  cases Subsingleton.elim first next
  rfl

private theorem dependent_heq {A : Type m} {B : A → Type m} (value : ∀ x, B x)
    {old new : A} (same : old = new) : HEq (value old) (value new) := by
  cases same
  rfl

private theorem transported_bindings {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (names : ∀ ref : old.RawReference label, Names VarLabel (old.rawLayout ref.val).Slot)
    (ref : newHeader.names.Reference (addresses.name label)) :
    (newHeader.inputFit ref.val).bindings (addresses.names names (newHeader.rawReference ref)) =
      namedBindings alignment
        (fun ref => (oldHeader.inputFit ref.val).bindings (names (oldHeader.rawReference ref))) ref := by
  let found := newHeader.rawReference ref
  have sameRef := raw_checked_reference alignment ref
  have sameNames : HEq (names (oldHeader.rawReference (leftCheckedReference alignment ref)))
      (names (addresses.pull found)) := dependent_heq names sameRef
  have retained := sameNames.trans (cast_heq
    (congrArg (fun layout => Names VarLabel layout.Slot) (addresses.layout found.val))
    (names (addresses.pull found))).symm
  exact bindings_agree (layout_from_checked alignment ref.val)
    (congrArg (fun head => head.inputs) (alignment.head ref.val))
    (oldHeader.inputFit (alignment.operation ref.val)) (newHeader.inputFit ref.val) retained

def namedCell {dimension : Nat} (written : DeclarativeRaw.Named.Cell VarLabel oldHeader.names dimension) :
    DeclarativeRaw.Named.Cell VarLabel newHeader.names dimension where
  subject := addresses.name written.subject
  names := namedBindings alignment written.names
  endpoint ref side := namedTerm alignment
    (written.endpoint (leftCheckedReference alignment ref) side)

/-- Both endpoints of each written cell lower at the same retained
    reference and with the same variable names. -/
theorem lower_cell (written : Cell (J := J) old) :
    (addresses.cell written).lower newHeader =
      namedCell alignment (written.lower oldHeader) := by
  have namesEq := funext (transported_bindings alignment written.names)
  have endsEq : ∀ ref : newHeader.names.Reference (addresses.name written.subject), ∀ side,
      ((addresses.term (written.endpoint (addresses.pull (newHeader.rawReference ref)) side))).lower newHeader =
        namedTerm alignment
          ((written.endpoint (oldHeader.rawReference (leftCheckedReference alignment ref)) side).lower oldHeader) := by
    intro ref side
    rw [lower_term]
    exact congrArg (fun reference => namedTerm alignment ((written.endpoint reference side).lower oldHeader))
      (raw_checked_reference alignment ref).symm
  exact (congrArg (fun names => DeclarativeRaw.Named.Cell.mk (addresses.name written.subject) names _) namesEq).trans
    (congrArg (DeclarativeRaw.Named.Cell.mk (addresses.name written.subject) _) (funext fun ref => funext (endsEq ref)))

open BoundSides (CubeSub)

def namedEquation {i e} (written : DeclarativeRaw.Named.Equation VarLabel oldHeader.names i e) :
    DeclarativeRaw.Named.Equation VarLabel newHeader.names i e where
  subject := addresses.name written.subject
  face ref := cast (congrArg (fun head => CubeSub head.cube e) (alignment.head ref.val))
    (written.face (leftCheckedReference alignment ref))
  arrow ref := cast (congrArg (fun head => J.Hom head.sort i) (alignment.head ref.val))
    (written.arrow (leftCheckedReference alignment ref))
  names := namedBindings alignment written.names
  rhs ref := namedTerm alignment
    (written.rhs (leftCheckedReference alignment ref))

private theorem unique_reference {Label Op : Type m} (lookup : Names Label Op) {label}
    (first next : lookup.Reference label) : first = next :=
  Subtype.ext (Option.some.inj (((lookup.exact _ _).mpr first.property).symm.trans
    ((lookup.exact _ _).mpr next.property)))

private noncomputable def observedEquation {Root RootLabel : Type m}
    {table : Table SortLabel VarLabel Token Root RootLabel} {i e} (header : Table.Checked sorts table)
    (raw : Equation (J := J) table i e) (chosen : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head chosen.val).sort (header.signature.head chosen.val).cube) :
    DeclarativeRaw.Named.Equation VarLabel header.names i e where
  subject := raw.subject
  face ref := congrArg (fun op => (header.signature.head op).cube)
    (congrArg Subtype.val (unique_reference header.names chosen ref)) ▸ fits.restrict
  arrow ref := congrArg (fun op => (header.signature.head op).sort)
    (congrArg Subtype.val (unique_reference header.names chosen ref)) ▸ fits.project
  names ref := (header.inputFit ref.val).bindings (raw.names (header.rawReference ref))
  rhs ref := (raw.rhs (header.rawReference ref)).lower header

private theorem observedEquation_lower {Root RootLabel : Type m}
    {table : Table SortLabel VarLabel Token Root RootLabel} {i e} (header : Table.Checked sorts table)
    (raw : Equation (J := J) table i e) (chosen : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head chosen.val).sort (header.signature.head chosen.val).cube)
    (sortEq : DecidableEq J.Obj) : raw.lower header sortEq = some (observedEquation header raw chosen fits) := by
  unfold Equation.lower
  rw [header.names.read_exact chosen]
  change (raw.observe.check sortEq _ _).map _ = _
  rw [raw.observe.check_replay sortEq fits]
  rfl

private theorem face_agree {i e} {observation : Observation J i e} {si sj ci cj}
    (left : observation.Checked si ci) (right : observation.Checked sj cj) (same : ci = cj) :
    cast (congrArg (fun cube => CubeSub cube e) same) left.restrict = right.restrict := by
  cases same
  rfl

private theorem arrow_agree {i e} {observation : Observation J i e} {si sj ci cj}
    (left : observation.Checked si ci) (right : observation.Checked sj cj) (same : si = sj) :
    cast (congrArg (fun sort => J.Hom sort i) same) left.project = right.project := by
  cases same
  rfl

private theorem equation_fields {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation}
    {label : Label} {i : J.Obj} {e : Nat}
    {ft gt : ∀ ref : heads.Reference label, CubeSub (sig.head ref.val).cube e}
    {fa ga : ∀ ref : heads.Reference label, J.Hom (sig.head ref.val).sort i}
    {fn gn : ∀ ref : heads.Reference label, Names VarLabel (sig.head ref.val).inputs.scope.Variable}
    {fb gb : heads.Reference label → DeclarativeRaw.Named.Raw VarLabel heads}
    (face : ft = gt) (arrow : fa = ga) (names : fn = gn) (rhs : fb = gb) :
    (DeclarativeRaw.Named.Equation.mk label ft fa fn fb) = DeclarativeRaw.Named.Equation.mk label gt ga gn gb := by
  cases face
  cases arrow
  cases names
  cases rhs
  rfl

/-- Successful law lowering replays on the translated subject with
    the exact face, projection and bound right-hand expression. -/
theorem lower_equation_replay (sortEq : DecidableEq J.Obj) {i e} (raw : Equation (J := J) old i e)
    (found : DeclarativeRaw.Named.Equation VarLabel oldHeader.names i e) (read : raw.lower oldHeader sortEq = some found) :
    (addresses.equation raw).lower newHeader sortEq = some (namedEquation alignment found) := by
  have extract := read
  unfold Equation.lower at extract
  cases picked : oldHeader.names.read raw.subject with
  | none => rw [picked] at extract; cases extract
  | some first =>
    rw [picked] at extract
    obtain ⟨fit, _, result⟩ := Option.map_eq_some_iff.mp extract
    have located := alignment.lookup raw.subject
    rw [(oldHeader.names.exact _ _).mpr first.property] at located
    obtain ⟨laterOp, hasName, _⟩ := Option.map_eq_some_iff.mp located.symm
    let later : newHeader.names.Reference (addresses.name raw.subject) := ⟨laterOp, (newHeader.names.exact _ _).mp hasName⟩
    let earlier := leftCheckedReference alignment later
    have same : first = earlier := unique_reference oldHeader.names first earlier
    subst first
    have exactFound := Option.some.inj (read.symm.trans (observedEquation_lower oldHeader raw earlier fit sortEq))
    let hHead := alignment.head later.val
    let fitsAfter : raw.observe.Checked (newHeader.signature.head later.val).sort (newHeader.signature.head later.val).cube :=
      ⟨fit.originEq.trans (congrArg (fun head => head.sort) hHead), fit.degreeEq.trans (congrArg (fun head => head.cube) hHead)⟩
    refine (observedEquation_lower newHeader (addresses.equation raw) later fitsAfter sortEq).trans ?_
    rw [exactFound]
    apply congrArg some
    apply equation_fields
    · funext ref
      have same := unique_reference newHeader.names later ref
      cases same
      exact (face_agree fit fitsAfter (congrArg (fun head => head.cube) hHead)).symm
    · funext ref
      have same := unique_reference newHeader.names later ref
      cases same
      exact (arrow_agree fit fitsAfter (congrArg (fun head => head.sort) hHead)).symm
    · exact funext (transported_bindings alignment raw.names)
    · funext ref
      refine (lower_term alignment _).trans ?_
      exact congrArg (fun read => namedTerm alignment ((raw.rhs read).lower oldHeader))
        (raw_checked_reference alignment ref).symm

end Laws

section WholeBody

open DeclarativeRaw (Assembly)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

def namedSource (source : DeclarativeRaw.Named.Source VarLabel oldHeader.names) :
    DeclarativeRaw.Named.Source VarLabel newHeader.names where
  arguments op := cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel newHeader.names)
    (congrArg (fun head => head.inputs) (alignment.head op)))
    (namedTelescope alignment (source.arguments (alignment.operation op)))
  IndexLaw := source.IndexLaw
  index rule := namedEquation alignment (source.index rule)
  Identity := source.Identity
  dimension := source.dimension
  identity name := namedCell alignment (source.identity name)

private theorem align_domain_transports (body : Body (J := J) old) {first next : old.RawOperation}
    (same : first = next) {layout : Layout.{m}}
    (leftLayout : old.rawLayout first = layout) (rightLayout : old.rawLayout next = layout) :
    cast (congrArg (Domains (J := J) new) leftLayout) (addresses.domains (body.arguments first)) =
      cast (congrArg (Domains (J := J) new) rightLayout) (addresses.domains (body.arguments next)) := by
  cases same
  rfl

private theorem lower_telescope_retag (complete : solver.Complete) {L₁ L₂ : Layout.{m}} {A₁ A₂ : Arity J}
    (sameLayout : L₁ = L₂) (sameArity : A₁ = A₂) (first : Layout.Fits J L₁ A₁) (next : Layout.Fits J L₂ A₂)
    (body : Domains (J := J) old L₁) (read : DeclarativeRaw.Named.Telescope VarLabel oldHeader.names A₁)
    (checked : Domains.lower oldHeader sortEq solver first body = some read) :
    Domains.lower newHeader sortEq solver next
      (cast (congrArg (Domains (J := J) new) sameLayout) (addresses.domains body)) =
      some (cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel newHeader.names) sameArity)
        (namedTelescope alignment read)) := by
  cases sameLayout
  cases sameArity
  cases Subsingleton.elim first next
  exact lower_telescope_replay alignment sortEq solver complete first body read checked

private theorem lower_body_argument (complete : solver.Complete) (body : Body (J := J) old)
    (op : newHeader.signature.Operation)
    (read : DeclarativeRaw.Named.Telescope VarLabel oldHeader.names (oldHeader.signature.head (alignment.operation op)).inputs)
    (checked : Domains.lower oldHeader sortEq solver (oldHeader.inputFit (alignment.operation op))
      (body.arguments (oldHeader.rawOperation (alignment.operation op))) = some read) :
    Domains.lower newHeader sortEq solver (newHeader.inputFit op)
      ((addresses.body body).arguments (newHeader.rawOperation op)) =
      some (cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel newHeader.names)
        (congrArg (fun head => head.inputs) (alignment.head op)))
        (namedTelescope alignment read)) := by
  have agrees := align_domain_transports (addresses := addresses) body (rawOperation_checked alignment op).symm
    (addresses.layout (newHeader.rawOperation op)) (layout_from_checked alignment op)
  refine (congrArg (Domains.lower newHeader sortEq solver (newHeader.inputFit op)) agrees).trans ?_
  exact lower_telescope_retag alignment sortEq solver complete
    (layout_from_checked alignment op)
    (congrArg (fun head => head.inputs) (alignment.head op))
    (oldHeader.inputFit (alignment.operation op)) (newHeader.inputFit op) _ read checked

/-- The whole successful independent body lowering commutes with
    address transport, including the complete telescope and law tables. -/
theorem lower_body_replay (complete : solver.Complete) (body : Body (J := J) old)
    (found : DeclarativeRaw.Named.Source VarLabel oldHeader.names)
    (accepted : body.lower oldHeader sortEq solver = some found) :
    (addresses.body body).lower newHeader sortEq solver = some (namedSource alignment found) := by
  obtain ⟨args, laws, argsRead, lawsRead, exactSource⟩ := body.lower_exact oldHeader sortEq solver accepted
  subst found
  let newArgs := fun op : newHeader.signature.Operation =>
    cast (congrArg (DeclarativeRaw.Named.Telescope VarLabel newHeader.names)
      (congrArg (fun head => head.inputs) (alignment.head op)))
      (namedTelescope alignment (args (alignment.operation op)))
  let newLaws := fun address : (i : J.Obj) × (e : Nat) × body.IndexLaw i e =>
    namedEquation alignment (laws address)
  refine ((addresses.body body).lower_replay newHeader sortEq solver complete newArgs newLaws
    (fun op => lower_body_argument alignment sortEq solver complete body op _ (argsRead (alignment.operation op)))
    (fun address => lower_equation_replay alignment sortEq (body.index address.2.2) _
      (lawsRead address))).trans ?_
  apply congrArg some
  have cells := funext fun name : body.Identity => lower_cell alignment (body.identity name)
  exact congrArg (fun identities => DeclarativeRaw.Named.Source.mk newArgs body.IndexLaw (fun {i e} law => newLaws ⟨i,e,law⟩)
    body.Identity (fun name => (body.identity name).dimension) identities) cells

end WholeBody


end CheckedAlignment

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.CheckedAlignment

open DeclarativeRaw.Named (Names)
universe m
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {oldHeader : Table.Checked sorts old} {newHeader : Table.Checked sorts new}
  {addresses : Addresses old new}

/-- Raw lookup comparison gives exact lookup of typed references because
    forgetting the typed profile has an inverse at every actual address. -/
noncomputable def ofRawLookup
    (operation : newHeader.signature.Operation → oldHeader.signature.Operation)
    (head : ∀ op, oldHeader.signature.head (operation op) = newHeader.signature.head op)
    (raw : ∀ op, oldHeader.rawOperation (operation op) = addresses.operation (newHeader.rawOperation op))
    (lookup : ∀ label, (new.rawLookup (addresses.name label)).map addresses.operation = old.rawLookup label) :
    CheckedAlignment addresses oldHeader newHeader where
  operation := operation
  head := head
  raw := raw
  lookup label := by
    have composition : oldHeader.rawOperation ∘ operation = addresses.operation ∘ newHeader.rawOperation :=
      funext raw
    have same : (oldHeader.names.lookup label).map oldHeader.rawOperation =
        ((newHeader.names.lookup (addresses.name label)).map operation).map oldHeader.rawOperation := by
      rw [oldHeader.raw_lookup_iff label, Option.map_map, composition, ← Option.map_map,
        newHeader.raw_lookup_iff (addresses.name label), lookup]
    have restore : oldHeader.typedOperation ∘ oldHeader.rawOperation = id :=
      funext oldHeader.typed_raw_inverse
    have restoreMoved : oldHeader.typedOperation ∘ oldHeader.rawOperation ∘ operation = operation :=
      funext (fun op => oldHeader.typed_raw_inverse (operation op))
    simpa only [Option.map_map, restore, restoreMoved, Option.map_id, id_eq] using
      congrArg (Option.map oldHeader.typedOperation) same

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.CheckedAlignment

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Independent
open Independent.BodyReassociation (CheckedAlignment)

universe m
variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  (moves : ∀ root, Change (table.declare root)) (header : Table.Checked sorts table)

noncomputable def forwardTyped (op : header.signature.Operation) : (checkedHeader moves header).signature.Operation :=
  Classical.choose (typed_backward_onto moves header op)

theorem backward_forward_typed (op : header.signature.Operation) :
    backwardTyped moves header (forwardTyped moves header op) = op :=
  Classical.choose_spec (typed_backward_onto moves header op)

theorem forward_backward_typed (op : (checkedHeader moves header).signature.Operation) :
    forwardTyped moves header (backwardTyped moves header op) = op :=
  typed_backward_injective moves header (backward_forward_typed moves header (backwardTyped moves header op))

/-- Forward lowering uses the actual typed counterpart of the new
    selected operation, with equal typed heads and exactly the old raw address. -/
noncomputable def forwardAlignment :
    CheckedAlignment (forwardAddresses moves) header (checkedHeader moves header) :=
  CheckedAlignment.ofRawLookup (backwardTyped moves header)
    (fun op => (typed_head_exact moves header op).symm) (typed_raw_exact moves header) (raw_lookup moves)

noncomputable def backwardAlignment :
    CheckedAlignment (backwardAddresses moves) (checkedHeader moves header) header :=
  CheckedAlignment.ofRawLookup (forwardTyped moves header) (by
    intro op
    rw [typed_head_exact, backward_forward_typed]) (by
    intro op
    let selected := (checkedHeader moves header).rawOperation (forwardTyped moves header op)
    have comparable : header.rawOperation op = backwardOperation moves selected := by
      simpa only [backward_forward_typed] using typed_raw_exact moves header (forwardTyped moves header op)
    exact (forward_backward_operation moves selected).symm.trans
      (congrArg (forwardOperation moves) comparable.symm)) (raw_lookup_forward moves)

theorem forward_body_lower_replay (body : Body (J := J) table) {found : DeclarativeRaw.Named.Source VarLabel header.names}
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (accepted : body.lower header sortEq solver = some found) :
    (forwardBody moves body).lower (checkedHeader moves header) sortEq solver =
      some ((forwardAlignment moves header).namedSource found) :=
  (forwardAlignment moves header).lower_body_replay sortEq solver complete body found accepted

theorem backward_body_lower_replay (body : Body (J := J) (rebranch moves))
    {found : DeclarativeRaw.Named.Source VarLabel (checkedHeader moves header).names}
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (accepted : body.lower (checkedHeader moves header) sortEq solver = some found) :
    (backwardBody moves body).lower header sortEq solver = some ((backwardAlignment moves header).namedSource found) :=
  (backwardAlignment moves header).lower_body_replay sortEq solver complete body found accepted

/-- The complete independent body reader, with every dependent argument,
    index law, and signed endpoint, succeeds in either representation. -/
theorem body_lower_iff (body : Body (J := J) table)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    ((forwardBody moves body).lower (checkedHeader moves header) sortEq solver).isSome ↔
      (body.lower header sortEq solver).isSome := by
  constructor
  · intro found
    have replay := backward_body_lower_replay moves header (forwardBody moves body) sortEq solver complete
      (Option.some_get found).symm
    rw [backward_forward_body] at replay
    exact Option.isSome_of_eq_some replay
  · intro found
    exact Option.isSome_of_eq_some (forward_body_lower_replay moves header body sortEq solver complete
      (Option.some_get found).symm)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport
