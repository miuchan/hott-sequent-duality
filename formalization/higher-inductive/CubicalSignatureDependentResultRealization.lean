import CubicalSignatureInferredResultRealizationDriver

namespace NatCubical.Glue.Sections.SignatureDependentResultRealization

open BoundSides (CubeSub)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler SignatureSurface
open SignatureInferredResultSorts (Candidate)

universe m

section NativeArrow

variable {A B : Presheaf.{m}} (over : Map A B)

private theorem fibre_congr {d : Nat} {first next : B.At d}
    {x : {a : A.At d // over.apply a = first}} {y : {a : A.At d // over.apply a = next}}
    (base : first = next) (same : x.val = y.val) : HEq x y := by
  subst next
  exact heq_of_eq (Subtype.ext same)

/-- A declared structural arrow uses its actual inverse images as
    displayed fibres. The total space retains precisely the original
    cubes and the arrow records where each of them lies. -/
def display : Displayed.{m,m} B where
  fibre {d} parameter := {value : A.At d // over.apply value = parameter}
  restrict value sub := ⟨A.restrict value.val sub,
    (over.natural value.val sub).symm.trans (congrArg (fun point => B.restrict point sub) value.property)⟩
  identity value := fibre_congr over (B.identity _) (A.identity value.val)
  compose value first next := fibre_congr over (B.compose _ first next) (A.compose value.val first next)
  congruent := by
    intro d e parameter value first next same
    exact fibre_congr over (B.congruent parameter same) (A.congruent value.val same)

def unpack : Map (display over).total A := ⟨fun value => value.2.val, fun _ _ => rfl⟩

def pack : Map A (display over).total where
  apply value := ⟨over.apply value, ⟨value, rfl⟩⟩
  natural value sub := Sigma.ext (over.natural value sub) (fibre_congr over (over.natural value sub) rfl)

theorem pack_unpack {d : Nat} (value : (display over).total.At d) :
    (pack over).apply ((unpack over).apply value) = value :=
  Sigma.ext value.2.property (fibre_congr over value.2.property rfl)

def ambient (kan : Kan Cofibrations.original over) : Fibrant.{m,m} B :=
  ⟨display over, kan.transfer (unpack over) (pack over) (fun value => value.2.property)
    (fun _ => rfl) (pack_unpack over)⟩

def ambientProjection : FamilyMap (display over).projection over (Map.identityMap B) :=
  ⟨unpack over, fun value => value.2.property⟩

theorem ambient_preserves (kan : Kan Cofibrations.original over) :
    (ambientProjection over).Preserves (ambient over kan).kan kan := by
  intro d box allowed
  rfl

end NativeArrow

section ResultFamily

variable {A B : Presheaf.{m}} {over : Map A B} (kan : Kan Cofibrations.original over)
  {Γ : Context.{m}} (index : Map Γ B)

def pullback : Fibrant.{m+1,m} Γ := (ambient over kan).reindex index

def code : Map Γ russellUniverse.{m} := (pullback kan index).classify

theorem pullback_base_change {Δ : Context.{m}} (change : Map Δ Γ) :
    (pullback kan index).reindex change = pullback kan (change.thenMap index) :=
  (ambient over kan).reindex_compose index change

theorem code_base_change {Δ : Context.{m}} (change : Map Δ Γ) :
    change.thenMap (code kan index) = code kan (change.thenMap index) := by
  apply Map.equal_of_apply_eq
  intro d point
  change ((ambient over kan).reindex index).reindex (nameMap (change.apply point)) =
    ((ambient over kan).reindex (change.thenMap index)).reindex (nameMap point)
  rw [(ambient over kan).reindex_compose, (ambient over kan).reindex_compose]
  apply congrArg (ambient over kan).reindex
  exact (congrArg (fun named => named.thenMap index) (nameMap_natural change point)).symm.trans
    (Map.equal_of_apply_eq fun _ => rfl)

private theorem decoded_family :
    (ambient over kan).family.reindex index = (Russell.decodeFibrant (code kan index)).family :=
  congrArg Fibrant.family (Russell.decodeFibrant_classify (pullback kan index)).symm

private def realized : FamilyMap (Russell.decodeFibrant (code kan index)).family.projection
    (ambient over kan).family.projection index :=
  (ambient over kan).family.realizedMap index (decoded_family kan index)

/-- The projection is synthesized from the model arrow and the actual
    index map. Its image lies over the index at every cube. -/
def projection : FamilyMap (Russell.decodeFibrant (code kan index)).family.projection over index :=
  ⟨(realized kan index).value.thenMap (unpack over),
    fun value => ((ambientProjection over).over ((realized kan index).value.apply value)).trans
      ((realized kan index).over value)⟩

def lifts : (projection kan index).Lift where
  lift parameter value overIndex :=
    ((ambient over kan).family.realizedLift index (decoded_family kan index)).lift parameter
      ((pack over).apply value) overIndex
  lift_parameter parameter value overIndex :=
    ((ambient over kan).family.realizedLift index (decoded_family kan index)).lift_parameter parameter
      ((pack over).apply value) overIndex
  lift_value parameter value overIndex :=
    congrArg (unpack over).apply
      (((ambient over kan).family.realizedLift index (decoded_family kan index)).lift_value parameter
        ((pack over).apply value) overIndex)
  ext base same := by
    apply ((ambient over kan).family.realizedLift index (decoded_family kan index)).ext base
    exact (pack_unpack over _).symm.trans ((congrArg (pack over).apply same).trans (pack_unpack over _))

private theorem realized_preserves {actual : Fibrant.{m+1,m} Γ}
    (same : pullback kan index = actual) :
    ((ambient over kan).family.realizedMap index (congrArg Fibrant.family same)).Preserves actual.kan
      (ambient over kan).kan := by
  subst actual
  exact (ambient over kan).reindex_preserves index

theorem projection_preserves :
    (projection kan index).Preserves (Russell.decodeFibrant (code kan index)).kan kan := by
  intro d box allowed
  let first := realized kan index
  have preserves : first.Preserves (Russell.decodeFibrant (code kan index)).kan (ambient over kan).kan :=
    realized_preserves kan index (Russell.decodeFibrant_classify (pullback kan index)).symm
  have sameBox : (ambientProjection over).mapBox (first.mapBox box) = (projection kan index).mapBox box := by
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  exact ((congrArg (unpack over).apply (preserves box allowed)).trans
    (ambient_preserves over kan (first.mapBox box) allowed)).trans (kan.compose_equal sameBox _ _)

/-- Read a section of the actual decoded motive in the original
    indexed model, retaining its value over the actual index. -/
def read (value : MemberAt (code kan index)) : Map Γ A :=
  value.term.name.thenMap (projection kan index).value

theorem read_over (value : MemberAt (code kan index)) : (read kan index value).thenMap over = index :=
  Map.equal_of_apply_eq fun point => ((projection kan index).over (value.term.name.apply point)).trans
    (congrArg index.apply (value.atParameter point))

/-- Name an actual constructor-valued section that lies over the
    declared index. The same fibre and chosen composition are used. -/
def name (member : Map Γ A) (atIndex : member.thenMap over = index) : MemberAt (code kan index) := by
  let lift := lifts kan index
  let lifted := fun {d} (point : Γ.At d) => lift.lift point (member.apply point)
    (congrArg (fun map => map.apply point) atIndex)
  have atBase {d : Nat} (point : Γ.At d) : (lifted point).1 = point :=
    lift.lift_parameter point _ _
  have realizedAt {d : Nat} (point : Γ.At d) : (projection kan index).value.apply (lifted point) = member.apply point :=
    lift.lift_value point _ _
  refine ⟨Term.named ⟨lifted, ?_⟩, atBase⟩
  intro d e point sub
  apply lift.ext
  · exact (((Russell.decodeFibrant (code kan index)).family.projection.natural _ sub).symm.trans
      (congrArg (fun value => Γ.restrict value sub) (atBase point))).trans
      (atBase (Γ.restrict point sub)).symm
  · exact (((projection kan index).value.natural _ sub).symm.trans
      (congrArg (fun value => A.restrict value sub) (realizedAt point))).trans
      ((member.natural point sub).trans (realizedAt (Γ.restrict point sub)).symm)

theorem read_name (member : Map Γ A) (atIndex : member.thenMap over = index) :
    read kan index (name kan index member atIndex) = member :=
  Map.equal_of_apply_eq fun point => (lifts kan index).lift_value point _ _

theorem name_read (value : MemberAt (code kan index)) :
    (name kan index (read kan index value) (read_over kan index value)).term.name = value.term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (lifts kan index).ext
  · exact ((name kan index (read kan index value) (read_over kan index value)).atParameter point).trans
      (value.atParameter point).symm
  · exact congrArg (fun map : Map Γ A => map.apply point)
      (read_name kan index (read kan index value) (read_over kan index value))

section ChangingIndex

variable {Δ : Context.{m}} (change : Map Δ Γ)

set_option hygiene false in
local notation "Old" => Fibrant.family (Russell.decodeFibrant (code kan index))
set_option hygiene false in
local notation "New" => Fibrant.family (Russell.decodeFibrant (code kan (Map.thenMap change index)))

/-- The map from the reindexed decoded family preserves the actual
    original cube and changes only its parameter. -/
def changeMap : FamilyMap (New).projection (Old).projection change := by
  let lift := lifts kan index
  let original := (projection kan (change.thenMap index)).value
  let captured := fun {d} (value : (New).total.At d) => lift.lift (change.apply value.1)
    (original.apply value) ((projection kan (change.thenMap index)).over value)
  have capturedBase {d : Nat} (value : (New).total.At d) : (captured value).1 = change.apply value.1 :=
    lift.lift_parameter _ _ _
  have capturedValue {d : Nat} (value : (New).total.At d) :
      (projection kan index).value.apply (captured value) = original.apply value := lift.lift_value _ _ _
  refine ⟨⟨captured, ?_⟩, capturedBase⟩
  intro d e value sub
  apply lift.ext
  · exact (((Old).projection.natural _ sub).symm.trans
      (congrArg (fun point => Γ.restrict point sub) (capturedBase value))).trans
      ((change.natural value.1 sub).trans (capturedBase ((New).total.restrict value sub)).symm)
  · exact (((projection kan index).value.natural _ sub).symm.trans
      (congrArg (fun point => A.restrict point sub) (capturedValue value))).trans
      ((original.natural value sub).trans (capturedValue ((New).total.restrict value sub)).symm)

theorem projection_base_change :
    (changeMap kan index change).value.thenMap (projection kan index).value =
      (projection kan (change.thenMap index)).value :=
  Map.equal_of_apply_eq fun _ => (lifts kan index).lift_value _ _ _

def changeLift : (changeMap kan index change).Lift where
  lift point value agrees := (lifts kan (change.thenMap index)).lift point
    ((projection kan index).value.apply value)
    (((projection kan index).over value).trans (congrArg index.apply agrees))
  lift_parameter point value agrees := (lifts kan (change.thenMap index)).lift_parameter point _ _
  lift_value point value agrees := by
    apply (lifts kan index).ext
    · exact ((changeMap kan index change).over _).trans
        ((congrArg change.apply ((lifts kan (change.thenMap index)).lift_parameter point _ _)).trans agrees.symm)
    · have equality := congrArg (fun map : Map (New).total A => map.apply
        ((lifts kan (change.thenMap index)).lift point ((projection kan index).value.apply value)
          (((projection kan index).over value).trans (congrArg index.apply agrees))))
        (projection_base_change kan index change)
      exact equality.trans ((lifts kan (change.thenMap index)).lift_value point _ _)
  ext base same := by
    apply (lifts kan (change.thenMap index)).ext base
    have agree := congrArg (projection kan index).value.apply same
    change ((changeMap kan index change).value.thenMap (projection kan index).value).apply _ =
      ((changeMap kan index change).value.thenMap (projection kan index).value).apply _ at agree
    rw [projection_base_change] at agree
    exact agree

theorem changeMap_preserves :
    (changeMap kan index change).Preserves (Russell.decodeFibrant (code kan (change.thenMap index))).kan
      (Russell.decodeFibrant (code kan index)).kan := by
  intro d box allowed
  let earlier := (Russell.decodeFibrant (code kan index)).kan
  let current := (Russell.decodeFibrant (code kan (change.thenMap index))).kan
  let map := changeMap kan index change
  let firstProjection := projection kan index
  let nextProjection := projection kan (change.thenMap index)
  apply (lifts kan index).ext
  · exact ((map.over _).trans ((congrArg change.apply (current.atUpper box allowed)).trans
      (map.mapBox_upper box))).trans (earlier.atUpper (map.mapBox box) allowed).symm
  · have compares {n : Nat} (value : (New).total.At n) :
        firstProjection.value.apply (map.value.apply value) = nextProjection.value.apply value :=
      congrArg (fun natural : Map (New).total A => natural.apply value) (projection_base_change kan index change)
    have sameBox : nextProjection.mapBox box = firstProjection.mapBox (map.mapBox box) := by
      apply Box.ext_components (left := nextProjection.mapBox box) (right := firstProjection.mapBox (map.mapBox box))
        rfl rfl (compares box.cap).symm
      intro e sub old new
      exact (compares (box.side.value sub old)).symm
    exact ((compares (current.compose box allowed)).trans
      ((projection_preserves kan (change.thenMap index) box allowed).trans (kan.compose_equal sameBox _ _))).trans
      (projection_preserves kan index (map.mapBox box) allowed).symm

end ChangingIndex

end ResultFamily

section ModelSort

variable {J : SortCategory.{m,m}} {model : Diagram.{m,m,m} J}
  {SortLabel : Type m} {sorts : Names SortLabel J.Obj} {Γ : Context.{m}}
  {label : SortLabel} (named : sorts.Reference label) {base : J.Obj}
  (arrow : J.Hom named.val base) (kan : Kan Cofibrations.original (model.arrow arrow))
  (index : Map Γ (model.carrier base))

/-- The declaration supplies a nominal name and a structural diagram
    arrow. Both parts of the candidate's semantic data are inferred
    from that arrow and the evaluated index. -/
def indexedCandidate : Candidate sorts model Γ :=
  ⟨label, named.val, named.property, code kan index, (projection kan index).value⟩

theorem indexedCandidate_resolves (host : Host.{m}) (listSorts : DecidableEq J.Obj)
    {motive : Map Γ russellUniverse.{m}} (converts : host.converts motive (code kan index)) :
    SignatureInferredResultSorts.resolve host motive listSorts [indexedCandidate named arrow kan index] =
      some ⟨indexedCandidate named arrow kan index, converts⟩ :=
  SignatureInferredResultSorts.resolve_singleton host motive listSorts _ converts

end ModelSort

section ModelRows

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : Signature J} {model : Diagram.{m,m,m} J} {Γ : Context.{m}} {base : J.Obj}
  (records : DemandInterpretation (signature.profile C) model) (operation : signature.Operation)
  (entry : records.Row operation) (parameter : Map Γ (representable (signature.head operation).cube))
  (arrow : J.Hom (signature.head operation).sort base)
  (kan : Kan Cofibrations.original (model.arrow arrow))

def rowValue : Map Γ (model.carrier (signature.head operation).sort) :=
  parameter.thenMap (nameMap (records.output entry))

def rowIndex : Map Γ (model.carrier base) :=
  (rowValue records operation entry parameter).thenMap (model.arrow arrow)

/-- A native row determines its own result index by applying the
    declared projection to the same computed output. -/
def nameRow : MemberAt (code kan (rowIndex records operation entry parameter arrow)) :=
  name kan _ (rowValue records operation entry parameter) rfl

theorem read_named_row :
    read kan (rowIndex records operation entry parameter arrow)
      (nameRow records operation entry parameter arrow kan) = rowValue records operation entry parameter :=
  read_name kan _ _ rfl

theorem named_row_index {d : Nat} (point : Γ.At d) :
    (model.arrow arrow).apply ((read kan (rowIndex records operation entry parameter arrow)
      (nameRow records operation entry parameter arrow kan)).apply point) =
      (rowIndex records operation entry parameter arrow).apply point :=
  congrArg (fun index : Map Γ (model.carrier base) => index.apply point)
    (read_over kan _ (nameRow records operation entry parameter arrow kan))

end ModelRows

namespace GrowingFibres

inductive Kind where
  | index
  | value
  deriving DecidableEq

inductive Arrow : Kind → Kind → Type
  | identity (sort : Kind) : Arrow sort sort
  | project : Arrow .value .index

private def compose : Arrow i j → Arrow j k → Arrow i k
  | .identity _, next => next
  | .project, .identity _ => .project

private def sorts : SortCategory where
  Obj := Kind
  Hom := Arrow
  id := Arrow.identity
  thenDo := compose
  id_then _ := rfl
  then_id arrow := by cases arrow <;> rfl
  assoc first next last := by cases first <;> cases next <;> cases last <;> rfl

private def original := PresheafNat.discreteMotive (fun index => Fin (index + 1))

private def carrier : Kind → Presheaf.{0}
  | .index => PresheafNat.naturals
  | .value => original.family.total

private def model : Diagram sorts where
  carrier := carrier
  arrow
    | .identity sort => Map.identityMap (carrier sort)
    | .project => original.family.projection
  identity _ := rfl
  compose first next value := by cases first <;> cases next <;> rfl

private abbrev project : sorts.Hom .value .index := Arrow.project
private abbrev chosen := original.kan

private def context : Context.{0} where
  At _ := ULift Nat
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def actualIndex : Map context (model.carrier .index) := ⟨ULift.down, fun _ _ => rfl⟩

private abbrev varyingCode := code chosen actualIndex
private abbrev recovered := (Russell.decodeFibrant varyingCode).family
private abbrev observation (n : Nat) : context.At 0 := ULift.up n

private theorem fibre_exact (n : Nat) :
    recovered.fibre (observation n) = {entry : (n : Nat) × Fin (n+1) // entry.1 = n} :=
  congrArg (fun data : Fibrant.{1,0} context => data.family.fibre (observation n))
    (Russell.decodeFibrant_classify (pullback chosen actualIndex))

private theorem zero_unique : Subsingleton (recovered.fibre (observation 0)) := by
  rw [fibre_exact]
  constructor
  rintro ⟨⟨n, first⟩, atZero⟩ ⟨⟨k, next⟩, alsoZero⟩
  change n = 0 at atZero
  change k = 0 at alsoZero
  subst n
  subst k
  have same : first = next := Fin.ext (by
    have firstBound := first.isLt
    have lastBound := next.isLt
    omega)
  subst next
  rfl

private theorem one_multiple : ¬ Subsingleton (recovered.fibre (observation 1)) := by
  rw [fibre_exact]
  intro unique
  let first : {entry : (n : Nat) × Fin (n+1) // entry.1 = 1} := ⟨⟨1, 0⟩, rfl⟩
  let next : {entry : (n : Nat) × Fin (n+1) // entry.1 = 1} := ⟨⟨1, 1⟩, rfl⟩
  have impossible : (0 : Nat) = 1 := congrArg (fun entry => entry.val.2.val) (unique.allEq first next)
  cases impossible

/-- Two closed parameters of the same model projection have different
    Russell codes. The first fibre has one element and the second two. -/
theorem changing_index_changes_the_code : varyingCode.apply (observation 0) ≠ varyingCode.apply (observation 1) := by
  intro same
  have fibres : recovered.fibre (observation 0) = recovered.fibre (observation 1) :=
    congrArg (fun entry : RussellCode.{0} 0 => entry.family.fibre (genericCube 0)) same
  exact one_multiple (fibres ▸ zero_unique)

theorem cannot_be_constant :
    ¬ ∃ uniform : Map Russell.terminalContext russellUniverse.{0},
      varyingCode = (ConstructorIdentityIntegration.MemberInput.terminalMap context).thenMap uniform := by
  rintro ⟨uniform, same⟩
  have atZero := congrArg (fun map : Map context russellUniverse.{0} => map.apply (observation 0)) same
  have atOne := congrArg (fun map : Map context russellUniverse.{0} => map.apply (observation 1)) same
  exact changing_index_changes_the_code (atZero.trans atOne.symm)

private def namedSorts : Names Kind sorts.Obj where
  lookup := some
  denotes := Eq
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def declaredResult : namedSorts.Reference Kind.value := ⟨Kind.value, rfl⟩

private def nativeCandidate : Candidate namedSorts model context :=
  indexedCandidate declaredResult project chosen actualIndex

theorem varying_sort_selected (host : Host.{0}) (reflexive : host.converts varyingCode varyingCode) :
    SignatureInferredResultSorts.resolve host varyingCode (inferInstanceAs (DecidableEq Kind))
      [nativeCandidate] = some ⟨nativeCandidate, reflexive⟩ :=
  SignatureInferredResultSorts.resolve_singleton host varyingCode _ nativeCandidate reflexive

private def chain : DiagramChain DirectedStages.natural sorts where
  stage _ := model
  advance _ := ⟨fun _ => Map.identityMap _, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def signature : Signature sorts where
  Constructor := Nat
  declare _ := .decoded ⟨.empty, .value, 0⟩

private def operation (n : Nat) : signature.Operation := ⟨n, PUnit.unit⟩

private def records : DemandInterpretation (signature.profile chain) model where
  Row _ := (PUnit : Type)
  input _ slot := slot.elim
  output {op} _ := (⟨op.1, Fin.last op.1⟩ : (n : Nat) × Fin (n+1))

private abbrev chart := SignatureInferredResultRealization.pointParameter context
private abbrev branchIndex (n : Nat) := rowIndex records (operation n) PUnit.unit chart project
private abbrev branchName (n : Nat) := nameRow records (operation n) PUnit.unit chart project chosen

theorem actual_row_readback (n : Nat) (point : context.At 0) :
    (read chosen (branchIndex n) (branchName n)).apply point = ⟨n, Fin.last n⟩ := by
  have lookup := read_named_row records (operation n) PUnit.unit chart project chosen
  exact congrArg (fun mapped : Map context original.family.total => mapped.apply point) lookup

theorem actual_row_index (n : Nat) (point : context.At 0) :
    (branchIndex n).apply point = (n : Nat) := rfl

end GrowingFibres

end NatCubical.Glue.Sections.SignatureDependentResultRealization
