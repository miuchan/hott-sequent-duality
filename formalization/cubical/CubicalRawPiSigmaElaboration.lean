import CubicalRawGlueJudgements
import CubicalRawRussellJudgements
import CubicalRawKanJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)

/-- A declared Path family is formed in the actual extended dimension
context. Its two endpoint operands and body are checked recursively. -/
structure WrittenPathAbstraction (context : Presheaf.{0}) where
  ambient : DependentPaths.Ambient context
  formation : Derivation _ ambient
  boundary : DependentPaths.BoundaryCheck ambient

namespace WrittenPathAbstraction

variable {context : Presheaf.{0}} (written : WrittenPathAbstraction context)

abbrev endpointType (side : Bool) :=
  written.ambient.reindex (DependentPaths.endpointSite context side)

def endpointFormation (side : Bool) : Derivation context (written.endpointType side) :=
  .pull written.formation (DependentPaths.endpointSite context side)

def endpoints (lower : Section (written.endpointType false)) (upper : Section (written.endpointType true)) :
    DependentPaths.Endpoints written.ambient
  | false => lower
  | true => upper

end WrittenPathAbstraction

/-- Annotation for a finite dependent composition. The face formulas
are scoped in the actual mixed telescope. The entire family formation
lives under the new composition dimension. -/
structure WrittenComposition {context : Presheaf.{0}} (scope : Telescope context count) (arity : Nat) where
  ambient : DependentPaths.Ambient context
  formed : Derivation _ ambient
  guard : Fin arity → BoundSides.Dimension scope.dimensionCount
  boundary : DependentKan.BoundaryCheck (fun index => DependentKan.Exterior.scoped scope (guard index)) ambient

namespace WrittenComposition

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
variable (written : WrittenComposition scope arity)

abbrev faces (index : Fin arity) := DependentKan.Exterior.scoped scope (written.guard index)

abbrev sideScope (index : Fin arity) :=
  Telescope.dimension (Telescope.face scope (written.faces index).face)

abbrev capType := written.ambient.reindex (DependentPaths.endpointSite context false)

abbrev sideType (index : Fin arity) := written.ambient.reindex (written.faces index).includeInterval

abbrev resultType := written.ambient.reindex (DependentPaths.endpointSite context true)

def capFormation : Derivation context written.capType :=
  .pull written.formed (DependentPaths.endpointSite context false)

def sideFormation (index : Fin arity) : Derivation _ (written.sideType index) :=
  .pull written.formed (written.faces index).includeInterval

def resultFormation : Derivation context written.resultType :=
  .pull written.formed (DependentPaths.endpointSite context true)

end WrittenComposition

/-- Finite syntax with Church formation annotations at the elimination
heads. Its operands remain unelaborated. The result of an application
or a second projection is computed during elaboration. -/
inductive Raw : {context : Presheaf.{0}} → {count : Nat} → Telescope context count → Type 1
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) : Raw scope
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) : Raw scope
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (domainForm : Derivation context domain) (body : Raw (.term scope domain)) : Raw scope
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (function argument : Raw scope) : Raw scope
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (first second : Raw scope) : Raw scope
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (pair : Raw scope) : Raw scope
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (pair : Raw scope) : Raw scope
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context}
      (written : Code new scope change) (term : Raw scope) : Raw newScope
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (term : Raw scope) : Raw scope

  | pathAbstract {context : Presheaf.{0}} {scope : Telescope context count}
      (body : Raw (.dimension scope)) : Raw scope
  | pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : Raw scope)
      (body : Raw (.dimension scope)) : Raw scope
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      (path : Raw scope) (position : BoundSides.Dimension scope.dimensionCount) : Raw scope

  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : Raw scope) (part : Raw (.face scope formed.input.face)) : Raw scope
  | unglue {context : Presheaf.{0}} {scope : Telescope context count} (term : Raw scope) : Raw scope
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (code value : Raw scope) : Raw scope

  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) (cap : Raw scope)
      (walls : (index : Fin arity) → Raw (written.sideScope index)) : Raw scope

/-- Type conversion evidence is checked at the two actual formation
premises. Each successful conversion preserves the chosen Kan data.
The interface allows finite native registries with different domains. -/
structure Conversions where
  query : ∀ {context : Presheaf.{0}} {before after : Small context},
    Derivation context before → Derivation context after → Option (FibrantIso before after)

structure TypedAt {context : Presheaf.{0}} (scope : Telescope context count) (type : Small context) where
  member : Section type
  derivation : Judgement scope member

structure Typed {context : Presheaf.{0}} (scope : Telescope context count) where
  type : Small context
  checked : TypedAt scope type

namespace Typed

def coerceTo {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (old : Typed scope) (registry : Conversions) (expected : Derivation context type) :
    Option (TypedAt scope type) :=
  (registry.query old.checked.derivation.formation expected).map fun iso =>
    ⟨convert iso old.checked.member, .convert expected iso old.checked.derivation⟩

theorem coerceTo_exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (old : Typed scope) (registry : Conversions) (expected : Derivation context type) (new : TypedAt scope type) :
    old.coerceTo registry expected = some new ↔
      ∃ iso, registry.query old.checked.derivation.formation expected = some iso ∧
        new = ⟨convert iso old.checked.member, .convert expected iso old.checked.derivation⟩ := by
  unfold coerceTo
  constructor
  · intro found
    obtain ⟨iso, selected, same⟩ := Option.map_eq_some_iff.mp found
    exact ⟨iso, selected, same.symm⟩
  · rintro ⟨iso, selected, rfl⟩
    rw [selected, Option.map_some]

def given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (form : Derivation context type) (member : Section type) : Typed scope :=
  ⟨type, ⟨member, .supplied form member⟩⟩

def reference {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) : Typed scope :=
  ⟨_, ⟨_, .variable scope index⟩⟩

def lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (head : Derivation context domain) (body : Typed (.term scope domain)) : Typed scope :=
  ⟨_, ⟨_, .lambda head body.checked.derivation⟩⟩

def apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (tail : Derivation domain.family.total bodyType)
    (function : TypedAt scope (domain.pi bodyType)) (argument : TypedAt scope domain) : Typed scope :=
  ⟨_, ⟨_, .apply tail function.derivation argument.derivation⟩⟩

def pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (tail : Derivation domain.family.total bodyType)
    (first : TypedAt scope domain) (second : TypedAt scope (bodyType.reindex first.member.member)) : Typed scope :=
  ⟨_, ⟨_, .pair tail first.derivation second.derivation⟩⟩

def first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (pair : TypedAt scope (domain.sigma bodyType)) : Typed scope :=
  ⟨_, ⟨_, .first head pair.derivation⟩⟩

def second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (tail : Derivation domain.family.total bodyType)
    (pair : TypedAt scope (domain.sigma bodyType)) : Typed scope :=
  ⟨_, ⟨_, .second tail pair.derivation⟩⟩

def substitute {context new : Presheaf.{0}} {scope : Telescope context count}
    (newScope : Telescope new newCount) {change : Map new context}
    (written : Code new scope change) (term : Typed scope) : Typed newScope :=
  ⟨_, ⟨_, .substitute (newScope := newScope) written term.checked.derivation⟩⟩

def pathAbstract {context : Presheaf.{0}} {scope : Telescope context count}
    (body : Typed (.dimension scope)) : Typed scope :=
  .given (DependentPaths.formPath body.checked.derivation.formation
    (DependentPaths.computedEndpoints body.checked.member)) (DependentPaths.abstract body.checked.member)

def pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count}
    (written : WrittenPathAbstraction context) (lower : TypedAt scope (written.endpointType false))
    (upper : TypedAt scope (written.endpointType true)) (body : TypedAt (.dimension scope) written.ambient)
    (fit : written.boundary.test body.member (written.endpoints lower.member upper.member) = true) :
    Typed scope :=
  let ends := written.endpoints lower.member upper.member
  .given (DependentPaths.formPath written.formation ends)
    (DependentPaths.abstractAt body.member ends ((written.boundary.exact _ _).mp fit))

def readPathHead {context : Presheaf.{0}} (scope : Telescope context count)
    (position : BoundSides.Dimension scope.dimensionCount) :
    {type : Small context} → Derivation context type → Section type → Option (Typed scope)
  | _, .path ambient declared, path =>
    let coordinate := DependentPaths.scopedPosition scope position
    some (.given (.pull ambient (DependentPaths.evaluationSite declared coordinate))
      (DependentPaths.applyHead declared path coordinate))
  | _, _, _ => none

/-- Read the formed Path head directly when it is visible. Otherwise
rebuild the formation to remove structural substitutions at the head
and lift the supplied member along that actual comparison. -/
def pathApply {context : Presheaf.{0}} {scope : Telescope context count}
    (path : Typed scope) (position : BoundSides.Dimension scope.dimensionCount) : Option (Typed scope) :=
  let form := path.checked.derivation.formation
  let fallback := fun _ : Unit =>
    let change := Map.identityMap context
    let rebuilt := form.rebuild change
    readPathHead scope position rebuilt.tree (path.checked.member.rebuilt form change)
  match readPathHead scope position form path.checked.member with
  | some result => some result
  | none => fallback ()

/-- Expose the actual path member and the formed ambient line that
selected the inferred result type. -/
structure PathReading {context : Presheaf.{0}} (scope : Telescope context count)
    (position : BoundSides.Dimension scope.dimensionCount) (result : Typed scope) where
  ambientContext : Presheaf.{0}
  family : Small ambientContext
  declared : PathLine context family.family.projection
  formation : Derivation ambientContext family
  member : Section (declared.fibrant family.kan)
  exact : result = Typed.given
    (.pull formation (DependentPaths.evaluationSite declared (DependentPaths.scopedPosition scope position)))
    (DependentPaths.applyHead declared member (DependentPaths.scopedPosition scope position))

private theorem readPathHead_witness {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} (formation : Derivation context type) (member : Section type)
    (position : BoundSides.Dimension scope.dimensionCount) (result : Typed scope)
    (read : readPathHead scope position formation member = some result) :
    Nonempty (PathReading scope position result) := by
  cases formation with
  | path ambient declared =>
    have exact := Option.some.inj read
    exact ⟨⟨_, _, declared, ambient, member, exact.symm⟩⟩
  | given _ => cases read
  | universeTerm _ => cases read
  | pi _ _ => cases read
  | sigma _ _ => cases read
  | glue _ _ _ => cases read
  | pull _ _ => cases read

theorem pathApply_witness {context : Presheaf.{0}} {scope : Telescope context count}
    (member : Typed scope) (position : BoundSides.Dimension scope.dimensionCount) (result : Typed scope)
    (read : member.pathApply position = some result) : Nonempty (PathReading scope position result) := by
  unfold pathApply at read
  dsimp only at read
  split at read
  · rename_i direct observed
    exact readPathHead_witness _ _ _ _ (observed.trans read)
  · exact readPathHead_witness _ _ _ _ read

/-- Inversion of declared abstraction retains the independently
checked endpoints and the checked section in the bound dimension. -/
structure AbstractionReading {context : Presheaf.{0}} (written : WrittenPathAbstraction context)
    (scope : Telescope context count) (result : Typed scope) where
  lower : TypedAt scope (written.endpointType false)
  upper : TypedAt scope (written.endpointType true)
  body : TypedAt (.dimension scope) written.ambient
  fit : written.boundary.test body.member (written.endpoints lower.member upper.member) = true
  emitted : result = pathAbstractAt written lower upper body fit

namespace AbstractionReading

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {written : WrittenPathAbstraction context} {result : Typed scope}
variable (read : AbstractionReading written scope result)

abbrev ends := written.endpoints read.lower.member read.upper.member

theorem boundaryMatches : DependentPaths.BoundaryMatches read.body.member read.ends :=
  (written.boundary.exact _ _).mp read.fit

abbrev positionMap (position : BoundSides.Dimension scope.dimensionCount) :=
  DependentPaths.scopedPosition scope position

abbrev evaluation (position : BoundSides.Dimension scope.dimensionCount) :=
  DependentPaths.evaluationSite (DependentPaths.line read.ends) (positionMap position)

def applied (position : BoundSides.Dimension scope.dimensionCount) : Typed scope :=
  .given (.pull written.formation (read.evaluation position))
    (DependentPaths.applyHead (DependentPaths.line read.ends)
      (DependentPaths.abstractAt read.body.member read.ends read.boundaryMatches) (positionMap position))

theorem application_reads (position : BoundSides.Dimension scope.dimensionCount) :
    result.pathApply position = some (read.applied position) :=
  (congrArg (fun typed => typed.pathApply position) read.emitted).trans rfl

theorem application_type (position : BoundSides.Dimension scope.dimensionCount) :
    (read.applied position).type =
      written.ambient.reindex (DependentPaths.siteMap (positionMap position)) :=
  congrArg written.ambient.reindex (DependentPaths.expectedSite (endpoints := read.ends) (positionMap position))

/-- The inferred application evaluates the original checked bound
body at the actual scoped dimension, even for a signed connection. -/
theorem application_beta (position : BoundSides.Dimension scope.dimensionCount) (site : context.At d) :
    (written.ambient.family.reindexFamilyMap (read.evaluation position)).value.apply
      ((read.applied position).checked.member.member.apply site) =
      read.body.member.member.apply ((DependentPaths.siteMap (positionMap position)).apply site) :=
  DependentPaths.abstractAt_apply_value _ _ _ _ site

end AbstractionReading

def glueValue {context : Presheaf.{0}} {scope : Telescope context count}
    (formed : DependentGlue.Formation context)
    (base : TypedAt scope formed.input.base) (part : TypedAt (.face scope formed.input.face) formed.input.part)
    (fit : DependentGlue.Compatible formed.input base.member part.member) : Typed scope :=
  .given formed.tree (DependentGlue.introduce formed.input formed.extension base.member part.member fit)

def readGlueHead {context : Presheaf.{0}} (scope : Telescope context count) :
    {type : Small context} → Derivation context type → Section type → Option (Typed scope)
  | _, .glue (input := data) baseForm _ _, term => some (.given baseForm (DependentGlue.unglue data term))
  | _, _, _ => none

/-- Unglue exposes the actual formed base. Formation rebuilding can
expose a Glue head that lies under an explicit mixed substitution. -/
def unglueValue {context : Presheaf.{0}} {scope : Telescope context count} (term : Typed scope) :
    Option (Typed scope) :=
  let form := term.checked.derivation.formation
  match readGlueHead scope form term.checked.member with
  | some result => some result
  | none =>
    let change := Map.identityMap context
    let rebuilt := form.rebuild change
    readGlueHead scope rebuilt.tree (term.checked.member.rebuilt form change)

def ascribeDecoded {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (value : Typed scope) (registry : Conversions) (code : TypedAt scope carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) : Option (Typed scope) :=
  (value.coerceTo registry (DependentRussell.selectedFormation code.member meaning)).map
    fun typed => ⟨_, typed⟩

def nativeCompose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (written : WrittenComposition scope arity) (cap : TypedAt scope written.capType)
    (walls : (index : Fin arity) → TypedAt (written.sideScope index) (written.sideType index))
    (fits : written.boundary.test cap.member (fun index => (walls index).member) = true) : Typed scope :=
  .given written.resultFormation (DependentKan.compose ((written.boundary.exact _ _).mp fits))

end Typed

/-- Traverse a finite dependent table without replacing the
index-dependent row type by an untyped array. -/
def allTable : {n : Nat} → {V : Fin n → Type u} →
    ((index : Fin n) → Option (V index)) → Option ((index : Fin n) → V index)
  | 0, _, _ => some (fun index => index.elim0)
  | _+1, _, check => do
    let first ← check 0
    let tail ← allTable (fun index => check index.succ)
    return Fin.cases first tail

theorem allTable_complete {n : Nat} {V : Fin n → Type u} (check : (index : Fin n) → Option (V index))
    (values : (index : Fin n) → V index) (found : ∀ index, check index = some (values index)) :
    allTable check = some values := by
  induction n with
  | zero =>
    apply congrArg some
    funext index
    exact index.elim0
  | succ count ih =>
    simp only [allTable, found 0, Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun index => check index.succ) (fun index => values index.succ) (fun index => found index.succ)]
    apply congrArg some
    funext index
    exact Fin.cases rfl (fun _ => rfl) index

private theorem allTable_sound {n : Nat} {V : Fin n → Type u} {check : (index : Fin n) → Option (V index)}
    {values : (index : Fin n) → V index} (found : allTable check = some values) (index : Fin n) :
    check index = some (values index) := by
  induction n with
  | zero => exact index.elim0
  | succ count ih =>
    unfold allTable at found
    change (check 0).bind (fun first =>
      (allTable (fun index => check index.succ)).bind (fun tail => some (Fin.cases first tail))) = some values at found
    obtain ⟨first, readFirst, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, readTail, exact⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj exact
    refine Fin.cases readFirst (fun i => ?_) index
    exact ih readTail i

theorem allTable_get {n : Nat} {V : Fin n → Type u} {check : (index : Fin n) → Option (V index)}
    {values : (index : Fin n) → V index} (found : allTable check = some values) (index : Fin n) :
    check index = some (values index) :=
  allTable_sound found index

/-- The local elaboration rules independently specify the premises
checked by the finite compiler. Matching a type is an explicit
conversion premise, including when its index has just been computed. -/
inductive Elaborates (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → Raw scope → Typed scope → Prop
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) :
      Elaborates registry (.given (scope := scope) form member) (.given form member)
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      Elaborates registry (.variable scope index) (.reference scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (head : Derivation context domain) {body : Raw (.term scope domain)} {found : Typed (.term scope domain)}
      (read : Elaborates registry body found) : Elaborates registry (.lambda head body) (.lambda head found)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {fn arg : Raw scope} {rawFn rawArg : Typed scope} {function : TypedAt scope (domain.pi bodyType)}
      {argument : TypedAt scope domain}
      (fnRead : Elaborates registry fn rawFn) (argRead : Elaborates registry arg rawArg)
      (fnFits : rawFn.coerceTo registry (.pi head tail) = some function)
      (argFits : rawArg.coerceTo registry head = some argument) :
      Elaborates registry (.apply head tail fn arg) (.apply tail function argument)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {left right : Raw scope} {rawFirst rawSecond : Typed scope} {first : TypedAt scope domain}
      {second : TypedAt scope (bodyType.reindex first.member.member)}
      (leftRead : Elaborates registry left rawFirst) (rightRead : Elaborates registry right rawSecond)
      (leftFits : rawFirst.coerceTo registry head = some first)
      (rightFits : rawSecond.coerceTo registry (.pull tail first.member.member) = some second) :
      Elaborates registry (.pair head tail left right) (.pair tail first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {raw : Raw scope} {input : Typed scope} {pair : TypedAt scope (domain.sigma bodyType)}
      (read : Elaborates registry raw input) (fits : input.coerceTo registry (.sigma head tail) = some pair) :
      Elaborates registry (.first head tail raw) (.first head pair)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {raw : Raw scope} {input : Typed scope} {pair : TypedAt scope (domain.sigma bodyType)}
      (read : Elaborates registry raw input) (fits : input.coerceTo registry (.sigma head tail) = some pair) :
      Elaborates registry (.second head tail raw) (.second tail pair)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new newCount)
      {change : Map new context} (written : Code new scope change) {term : Raw scope} {input : Typed scope}
      (checked : Elaborates registry term input) :
      Elaborates registry (.substitute newScope written term) (.substitute newScope written input)
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) {raw : Raw scope} {input : Typed scope} {output : TypedAt scope type}
      (read : Elaborates registry raw input) (fits : input.coerceTo registry form = some output) :
      Elaborates registry (.ascribe form raw) ⟨type, output⟩

  | pathAbstract {context : Presheaf.{0}} {scope : Telescope context count}
      {body : Raw (.dimension scope)} {found : Typed (.dimension scope)}
      (read : Elaborates registry body found) :
      Elaborates registry (.pathAbstract body) (.pathAbstract found)
  | pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) {lower upper : Raw scope} {body : Raw (.dimension scope)}
      {rawLower rawUpper : Typed scope} {rawBody : Typed (.dimension scope)}
      {lowerChecked : TypedAt scope (written.endpointType false)}
      {upperChecked : TypedAt scope (written.endpointType true)}
      {bodyChecked : TypedAt (.dimension scope) written.ambient}
      (lowerRead : Elaborates registry lower rawLower) (upperRead : Elaborates registry upper rawUpper)
      (bodyRead : Elaborates registry body rawBody)
      (lowerFits : rawLower.coerceTo registry (written.endpointFormation false) = some lowerChecked)
      (upperFits : rawUpper.coerceTo registry (written.endpointFormation true) = some upperChecked)
      (bodyFits : rawBody.coerceTo registry written.formation = some bodyChecked)
      (boundary : written.boundary.test bodyChecked.member
        (written.endpoints lowerChecked.member upperChecked.member) = true) :
      Elaborates registry (.pathAbstractAt written lower upper body)
        (.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary)
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      {path : Raw scope} (position : BoundSides.Dimension scope.dimensionCount)
      {input output : Typed scope} (read : Elaborates registry path input)
      (head : input.pathApply position = some output) :
      Elaborates registry (.pathApply path position) output

  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      {base : Raw scope} {part : Raw (.face scope formed.input.face)}
      {rawBase : Typed scope} {rawPart : Typed (.face scope formed.input.face)}
      {baseChecked : TypedAt scope formed.input.base}
      {partChecked : TypedAt (.face scope formed.input.face) formed.input.part}
      (baseRead : Elaborates registry base rawBase) (partRead : Elaborates registry part rawPart)
      (baseFits : rawBase.coerceTo registry formed.base = some baseChecked)
      (partFits : rawPart.coerceTo registry formed.part = some partChecked)
      (agrees : agreement.test baseChecked.member partChecked.member = true) :
      Elaborates registry (.glue formed agreement base part)
        (Typed.glueValue formed baseChecked partChecked ((agreement.exact _ _).mp agrees))
  | unglue {context : Presheaf.{0}} {scope : Telescope context count}
      {term : Raw scope} {input output : Typed scope} (read : Elaborates registry term input)
      (selected : input.unglueValue = some output) : Elaborates registry (.unglue term) output
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      {code value : Raw scope} {rawCode rawValue output : Typed scope} {checkedCode : TypedAt scope carrier}
      (codeRead : Elaborates registry code rawCode) (valueRead : Elaborates registry value rawValue)
      (codeFits : rawCode.coerceTo registry formed = some checkedCode)
      (selected : rawValue.ascribeDecoded registry checkedCode meaning = some output) :
      Elaborates registry (.ascribeRussell formed meaning code value) output

  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) {cap : Raw scope}
      {walls : (index : Fin arity) → Raw (written.sideScope index)} {rawCap : Typed scope}
      {capChecked : TypedAt scope written.capType}
      {rawWalls : (index : Fin arity) → Typed (written.sideScope index)}
      {wallChecks : (index : Fin arity) → TypedAt (written.sideScope index) (written.sideType index)}
      (capRead : Elaborates registry cap rawCap)
      (sideReads : ∀ index, Elaborates registry (walls index) (rawWalls index))
      (capFits : rawCap.coerceTo registry written.capFormation = some capChecked)
      (sidesFit : ∀ index, (rawWalls index).coerceTo registry (written.sideFormation index) = some (wallChecks index))
      (boundary : written.boundary.test capChecked.member (fun index => (wallChecks index).member) = true) :
      Elaborates registry (.compose written cap walls) (Typed.nativeCompose written capChecked wallChecks boundary)

private abbrev Checked {context : Presheaf.{0}} {scope : Telescope context count} (raw : Raw scope)
    (registry : Conversions) := {actual : Typed scope // Elaborates registry raw actual}

namespace Raw

/-- Every successful recursive call returns its derivation. A second
operand is checked only in the fibre selected by the compiled first. -/
def certify (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    (raw : Raw scope) → Option (Checked raw registry)
  | _, _, _, .given form member => some ⟨_, .given form member⟩
  | _, _, _, .variable scope index => some ⟨_, .variable scope index⟩
  | _, _, _, .lambda head body => do
    let found ← certify registry body
    return ⟨_, .lambda head found.property⟩
  | _, _, _, .apply head tail fn arg => do
    let f ← certify registry fn
    let a ← certify registry arg
    match fnFits : f.val.coerceTo registry (.pi head tail) with
    | none => none
    | some _function =>
      match argFits : a.val.coerceTo registry head with
      | none => none
      | some _argument => some ⟨_, .apply head tail f.property a.property fnFits argFits⟩
  | _, _, _, .pair head tail left right => do
    let a ← certify registry left
    let b ← certify registry right
    match firstFits : a.val.coerceTo registry head with
    | none => none
    | some checkedHead =>
      match secondFits : b.val.coerceTo registry (.pull tail checkedHead.member.member) with
      | none => none
      | some _checkedTail => some ⟨_, .pair head tail a.property b.property firstFits secondFits⟩
  | _, _, _, .first head tail input => do
    let found ← certify registry input
    match exact : found.val.coerceTo registry (.sigma head tail) with
    | none => none
    | some _operand => some ⟨_, .first head tail found.property exact⟩
  | _, _, _, .second head tail input => do
    let found ← certify registry input
    match exact : found.val.coerceTo registry (.sigma head tail) with
    | none => none
    | some _operand => some ⟨_, .second head tail found.property exact⟩
  | _, _, _, .substitute newScope written raw => do
    let found ← certify registry raw
    return ⟨_, .substitute newScope written found.property⟩
  | _, _, _, .ascribe form term => do
    let found ← certify registry term
    match exact : found.val.coerceTo registry form with
    | none => none
    | some _operand => some ⟨_, .ascribe form found.property exact⟩

  | _, _, _, .pathAbstract body => do
    let found ← certify registry body
    return ⟨_, .pathAbstract found.property⟩
  | _, _, _, .pathAbstractAt written lower upper body => do
    let lowerRead ← certify registry lower
    let upperRead ← certify registry upper
    let bodyRead ← certify registry body
    match lowerFits : lowerRead.val.coerceTo registry (written.endpointFormation false) with
    | none => none
    | some lowerChecked =>
      match upperFits : upperRead.val.coerceTo registry (written.endpointFormation true) with
      | none => none
      | some upperChecked =>
        match bodyFits : bodyRead.val.coerceTo registry written.formation with
        | none => none
        | some bodyChecked =>
          if boundary : written.boundary.test bodyChecked.member
              (written.endpoints lowerChecked.member upperChecked.member) = true then
            some ⟨_, .pathAbstractAt written lowerRead.property upperRead.property bodyRead.property
              lowerFits upperFits bodyFits boundary⟩
          else none
  | _, _, _, .pathApply path position => do
    let found ← certify registry path
    match selected : found.val.pathApply position with
    | none => none
    | some _result => some ⟨_, .pathApply position found.property selected⟩

  | _, _, _, .glue formed agreement base part => do
    let baseRead ← certify registry base
    let partRead ← certify registry part
    match baseFits : baseRead.val.coerceTo registry formed.base with
    | none => none
    | some baseChecked =>
      match partFits : partRead.val.coerceTo registry formed.part with
      | none => none
      | some partChecked =>
        if agrees : agreement.test baseChecked.member partChecked.member = true then
          some ⟨_, .glue formed agreement baseRead.property partRead.property baseFits partFits agrees⟩
        else none
  | _, _, _, .unglue term => do
    let read ← certify registry term
    match selected : read.val.unglueValue with
    | none => none
    | some _result => some ⟨_, .unglue read.property selected⟩
  | _, _, _, .ascribeRussell formed meaning code term => do
    let codeRead ← certify registry code
    let valueRead ← certify registry term
    match codeFits : codeRead.val.coerceTo registry formed with
    | none => none
    | some checkedCode =>
      match selected : valueRead.val.ascribeDecoded registry checkedCode meaning with
      | none => none
      | some _result => some ⟨_, .ascribeRussell formed meaning codeRead.property valueRead.property codeFits selected⟩

  | _, _, _, .compose written cap walls => do
    let current ← certify registry cap
    let sides ← allTable (fun index => certify registry (walls index))
    match capFits : current.val.coerceTo registry written.capFormation with
    | none => none
    | some capChecked =>
      let tests := fun index => (sides index).val.coerceTo registry (written.sideFormation index)
      match sidesFound : allTable tests with
      | none => none
      | some wallChecks =>
        if boundary : written.boundary.test capChecked.member (fun index => (wallChecks index).member) = true then
          some ⟨_, .compose written current.property (fun i => (sides i).property) capFits
            (allTable_sound sidesFound) boundary⟩
        else none

theorem certify_complete {registry : Conversions} {raw : Raw scope} {result : Typed scope}
    (read : Elaborates registry raw result) :
    raw.certify registry = some ⟨result, read⟩ := by
  induction read with
  | given => rfl
  | «variable» => rfl
  | lambda head read child =>
    simp [certify, child]
  | apply head tail fnRead argRead fnFits argFits fnIH argIH =>
    simp only [certify, fnIH, argIH, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [fnFits] at missing
      contradiction
    · rename_i function checkedFn
      cases Option.some.inj (checkedFn.symm.trans fnFits)
      split
      · rename_i missing
        rw [argFits] at missing
        contradiction
      · rename_i argument checkedArg
        cases Option.some.inj (checkedArg.symm.trans argFits)
        rfl
  | pair head tail leftRead rightRead leftFits rightFits leftIH rightIH =>
    simp only [certify, leftIH, rightIH, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [leftFits] at missing
      contradiction
    · rename_i first checkedFirst
      cases Option.some.inj (checkedFirst.symm.trans leftFits)
      split
      · rename_i missing
        rw [rightFits] at missing
        contradiction
      · rename_i second checkedSecond
        cases Option.some.inj (checkedSecond.symm.trans rightFits)
        rfl
  | first head tail read fits child =>
    simp only [certify, child, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [fits] at missing
      contradiction
    · rename_i actual checked
      cases Option.some.inj (checked.symm.trans fits)
      rfl
  | second head tail read fits child =>
    simp only [certify, child, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [fits] at missing
      contradiction
    · rename_i actual checked
      cases Option.some.inj (checked.symm.trans fits)
      rfl
  | substitute newScope written checked child => simp [certify, child]
  | ascribe form read fits child =>
    simp only [certify, child, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [fits] at missing
      contradiction
    · rename_i actual checked
      cases Option.some.inj (checked.symm.trans fits)
      rfl

  | pathAbstract read child => simp [certify, child]
  | pathAbstractAt written _ _ _ lowerFits upperFits bodyFits boundary lowerIH upperIH bodyIH =>
    simp only [certify, lowerIH, upperIH, bodyIH, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [lowerFits] at missing
      contradiction
    · rename_i actual found
      cases Option.some.inj (found.symm.trans lowerFits)
      split
      · rename_i missing
        rw [upperFits] at missing
        contradiction
      · rename_i actual found
        cases Option.some.inj (found.symm.trans upperFits)
        split
        · rename_i missing
          rw [bodyFits] at missing
          contradiction
        · rename_i actual found
          cases Option.some.inj (found.symm.trans bodyFits)
          rw [dite_eq_left boundary]
  | pathApply position read selected child =>
    simp only [certify, child, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [selected] at missing
      contradiction
    · rename_i actual checked
      cases Option.some.inj (checked.symm.trans selected)
      rfl

  | glue formed agreement baseRead partRead baseFits partFits agrees baseIH partIH =>
    simp only [certify, baseIH, partIH, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [baseFits] at missing
      contradiction
    · rename_i baseSelected foundBase
      cases Option.some.inj (foundBase.symm.trans baseFits)
      split
      · rename_i missing
        rw [partFits] at missing
        contradiction
      · rename_i partSelected foundPart
        cases Option.some.inj (foundPart.symm.trans partFits)
        rw [dite_eq_left agrees]
  | unglue read selected child =>
    simp only [certify, child, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [selected] at missing
      contradiction
    · rename_i actual found
      cases Option.some.inj (found.symm.trans selected)
      rfl
  | ascribeRussell formed meaning codeRead valueRead codeFits selected codeIH valueIH =>
    simp only [certify, codeIH, valueIH, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [codeFits] at missing
      contradiction
    · rename_i codeSelected foundCode
      cases Option.some.inj (foundCode.symm.trans codeFits)
      split
      · rename_i missing
        rw [selected] at missing
        contradiction
      · rename_i actual foundValue
        cases Option.some.inj (foundValue.symm.trans selected)
        rfl

  | compose written capRead sideReads capFits sidesFit boundary capIH sideIH =>
    have table := allTable_complete _ _ sideIH
    simp only [certify, capIH, table, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i missing
      rw [capFits] at missing
      contradiction
    · rename_i actual found
      cases Option.some.inj (found.symm.trans capFits)
      have tests := allTable_complete _ _ sidesFit
      split
      · rename_i missing
        rw [tests] at missing
        contradiction
      · rename_i actual found
        cases Option.some.inj (found.symm.trans tests)
        rw [dite_eq_left boundary]

def infer (registry : Conversions) (term : Raw scope) : Option (Typed scope) :=
  (term.certify registry).map Subtype.val

theorem infer_sound {registry : Conversions} {raw : Raw scope} {out : Typed scope}
    (found : raw.infer registry = some out) : Elaborates registry raw out := by
  obtain ⟨proof, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact proof.property

theorem infer_iff (registry : Conversions) (raw : Raw scope) (result : Typed scope) :
    raw.infer registry = some result ↔ Elaborates registry raw result := by
  refine ⟨infer_sound, fun checked => ?_⟩
  unfold infer
  rw [certify_complete checked]
  rfl

theorem infer_none_iff (registry : Conversions) (raw : Raw scope) :
    raw.infer registry = none ↔ ∀ found, ¬Elaborates registry raw found := by
  constructor
  · intro failure result derived
    have success := (raw.infer_iff registry result).mpr derived
    rw [failure] at success
    contradiction
  · intro impossible
    cases found : raw.infer registry with
    | none => rfl
    | some typed =>
      exact (impossible typed (infer_sound found)).elim

theorem infer_substitute {context new : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (newScope : Telescope new newCount) {change : Map new context}
    (written : Code new scope change) (term : Raw scope) :
    (Raw.substitute newScope written term).infer registry =
      (term.infer registry).map (Typed.substitute newScope written) := by
  simp only [infer, certify]
  cases term.certify registry <;> rfl

theorem infer_application_type {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {bodyType : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total bodyType}
    {function argument : Raw scope} {output : Typed scope}
    (accepted : (Raw.apply head tail function argument).infer registry = some output) :
    ∃ actual : TypedAt scope domain, output.type = bodyType.reindex actual.member.member := by
  have checked := infer_sound accepted
  cases checked with
  | apply _ _ _ _ _ _ => exact ⟨_, rfl⟩

theorem infer_second_type {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {domain : Small context} {bodyType : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation domain.family.total bodyType}
    {pair : Raw scope} {output : Typed scope}
    (accepted : (Raw.second head tail pair).infer registry = some output) :
    ∃ actual : TypedAt scope (domain.sigma bodyType),
      output.type = bodyType.reindex (sigmaFirst actual.member).member := by
  have checked := infer_sound accepted
  cases checked with
  | second _ _ _ _ => exact ⟨_, rfl⟩

theorem infer_pathApply_witness {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {path : Raw scope} {position : BoundSides.Dimension scope.dimensionCount}
    {output : Typed scope} (accepted : (Raw.pathApply path position).infer registry = some output) :
    Nonempty (Typed.PathReading scope position output) := by
  have checked := infer_sound accepted
  cases checked with
  | pathApply _ _ read => exact Typed.pathApply_witness _ _ _ read

theorem infer_pathApply {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (path : Raw scope) (position : BoundSides.Dimension scope.dimensionCount) :
    (Raw.pathApply path position).infer registry =
      (path.infer registry).bind (fun input => input.pathApply position) := by
  unfold infer
  simp only [certify]
  cases selected : path.certify registry with
  | none => rfl
  | some checked =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
    split
    · rename_i missing
      exact missing.symm
    · rename_i result found
      exact found.symm

theorem infer_pathAbstractAt_witness {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : Raw scope} {body : Raw (.dimension scope)} {output : Typed scope}
    (accepted : (Raw.pathAbstractAt written lower upper body).infer registry = some output) :
    Nonempty (Typed.AbstractionReading written scope output) := by
  have checked := infer_sound accepted
  cases checked with
  | pathAbstractAt _ _ _ _ _ _ _ boundary => exact ⟨⟨_, _, _, boundary, rfl⟩⟩

theorem infer_pathAbstractAt_apply {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : Raw scope} {body : Raw (.dimension scope)} {output : Typed scope}
    (accepted : (Raw.pathAbstractAt written lower upper body).infer registry = some output)
    (position : BoundSides.Dimension scope.dimensionCount) :
    ∃ read : Typed.AbstractionReading written scope output,
      (Raw.pathApply (Raw.pathAbstractAt written lower upper body) position).infer registry =
        some (read.applied position) := by
  obtain ⟨read⟩ := infer_pathAbstractAt_witness accepted
  refine ⟨read, ?_⟩
  rw [infer_pathApply, accepted, Option.bind_some, read.application_reads]

theorem infer_glue_type {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {formed : DependentGlue.Formation context} {agreement : DependentGlue.BoundaryCheck formed.input}
    {base : Raw scope} {part : Raw (.face scope formed.input.face)} {output : Typed scope}
    (accepted : (Raw.glue formed agreement base part).infer registry = some output) :
    output.type = formed.type := by
  have checked := infer_sound accepted
  cases checked
  rfl

theorem infer_russell_type {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {carrier : Small context} {formed : Derivation context carrier} {meaning : Map carrier.family.total russellUniverse.{0}}
    {code value : Raw scope} {output : Typed scope}
    (accepted : (Raw.ascribeRussell formed meaning code value).infer registry = some output) :
    ∃ actual : TypedAt scope carrier, output.type = DependentRussell.selected actual.member meaning := by
  have checked := infer_sound accepted
  cases checked with
  | ascribeRussell _ _ _ _ _ observed =>
    unfold Typed.ascribeDecoded at observed
    obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp observed
    exact ⟨_, rfl⟩

theorem infer_compose_type {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {arity : Nat} {written : WrittenComposition scope arity} {cap : Raw scope}
    {walls : (index : Fin arity) → Raw (written.sideScope index)} {output : Typed scope}
    (accepted : (Raw.compose written cap walls).infer registry = some output) :
    output.type = written.resultType := by
  have checked := infer_sound accepted
  cases checked
  rfl

end Raw

/-- Raw endpoints of a dependent Path formation live in the base
telescope, while its annotated family lives under a fresh dimension. -/
structure WrittenPathType {context : Presheaf.{0}} (scope : Telescope context count) where
  ambient : DependentPaths.Ambient context
  formation : Derivation _ ambient
  endpoint : Bool → Raw scope

namespace WrittenPathType

variable {context : Presheaf.{0}} {scope : Telescope context count} (written : WrittenPathType scope)

abbrev endpointType (side : Bool) :=
  written.ambient.reindex (DependentPaths.endpointSite context side)

def checkEndpoint (registry : Conversions) (side : Bool) : Option (TypedAt scope (written.endpointType side)) :=
  ((written.endpoint side).infer registry).bind (fun actual =>
    actual.coerceTo registry (.pull written.formation (DependentPaths.endpointSite context side)))

structure Result where
  boundary : DependentPaths.Endpoints written.ambient
  type : Small context
  formed : Derivation context type
  exact : type = DependentPaths.pathType boundary

private def endpoints (lower : TypedAt scope (written.endpointType false))
    (upper : TypedAt scope (written.endpointType true)) : DependentPaths.Endpoints written.ambient
  | false => lower.member
  | true => upper.member

def infer (registry : Conversions) : Option written.Result := do
  let lower ← written.checkEndpoint registry false
  let upper ← written.checkEndpoint registry true
  let boundary := written.endpoints lower upper
  return ⟨boundary, _, DependentPaths.formPath written.formation boundary, rfl⟩

theorem accepted (registry : Conversions) :
    (written.infer registry).isSome = true ↔ ∀ side, (written.checkEndpoint registry side).isSome = true := by
  unfold infer
  cases first : written.checkEndpoint registry false <;> cases second : written.checkEndpoint registry true <;>
    simp [first, second, Bool.forall_bool]

theorem endpoint_exact (registry : Conversions) (side : Bool) {found : TypedAt scope (written.endpointType side)} :
    written.checkEndpoint registry side = some found ↔
      ∃ raw, Elaborates registry (written.endpoint side) raw ∧
        raw.coerceTo registry (.pull written.formation (DependentPaths.endpointSite context side)) = some found := by
  unfold checkEndpoint
  rw [Option.bind_eq_some_iff]
  exact exists_congr (fun raw => and_congr_left' ((written.endpoint side).infer_iff registry raw))

end WrittenPathType

/-- A code judgement ranges over natural Russell sections. Its
syntax can quote the inferred small type of a nested raw term, read a
checked carrier by an interpretation, or substitute at the actual
mixed context. -/
inductive WrittenRussell : {context : Presheaf.{0}} → {count : Nat} → Telescope context count → Type 1
  | code {context : Presheaf.{0}} {scope : Telescope context count} :
      Map context russellUniverse.{0} → WrittenRussell scope
  | quoteType {context : Presheaf.{0}} {scope : Telescope context count} :
      Raw scope → WrittenRussell scope
  | interpret {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (value : Raw scope) : WrittenRussell scope
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count} {newScope : Telescope new newCount}
      {change : Map new context} (written : Code new scope change) :
      WrittenRussell scope → WrittenRussell newScope

namespace WrittenRussell

def infer (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      WrittenRussell scope → Option (Map context russellUniverse.{0})
  | _, _, _, .code selected => some selected
  | _, _, _, .quoteType raw =>
    (raw.infer registry).map (fun typed => DependentRussell.quote typed.checked.derivation.formation)
  | _, _, _, .interpret formed meaning raw => do
    let typed ← raw.infer registry
    let carrier ← typed.coerceTo registry formed
    return DependentRussell.observe carrier.member meaning
  | _, _, _, .substitute (change := change) _ term =>
    (infer registry term).map (fun code => change.thenMap code)

theorem interpret_exact {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
    (registry : Conversions) (formation : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
    (raw : Raw scope) (codes : Map context russellUniverse.{0}) :
    (WrittenRussell.interpret formation meaning raw).infer registry = some codes ↔
      ∃ inferred, Elaborates registry raw inferred ∧
        ∃ checked, inferred.coerceTo registry formation = some checked ∧ DependentRussell.observe checked.member meaning = codes := by
  simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff, ← raw.infer_iff registry, Pure.pure,
    Option.some.injEq]

structure Formed {context : Presheaf.{0}} where
  code : Map context russellUniverse.{0}
  formation : Derivation context (Russell.decodeFibrant code)

def reuse {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (written : WrittenRussell scope) :
    Option (Formed (context := context)) :=
  (written.infer registry).map (fun code => ⟨code, DependentRussell.form code⟩)

theorem reuse_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (written : WrittenRussell scope)
    (code : Map context russellUniverse.{0}) :
    reuse registry written = some ⟨code, DependentRussell.form code⟩ ↔ written.infer registry = some code := by
  unfold reuse
  constructor
  · intro formed
    obtain ⟨actual, accepted, same⟩ := Option.map_eq_some_iff.mp formed
    exact accepted.trans (congrArg some (congrArg Formed.code same))
  · intro accepted
    rw [accepted, Option.map_some]

theorem infer_substitute {context new : Presheaf.{0}} {scope : Telescope context count}
    {newScope : Telescope new newCount} {change : Map new context} (registry : Conversions)
    (written : Code new scope change) (code : WrittenRussell scope) :
    (WrittenRussell.substitute (newScope := newScope) written code).infer registry =
      (code.infer registry).map (fun inferred => change.thenMap inferred) := rfl

theorem quote_reuse_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {raw : Raw scope} {typed : Typed scope}
    (read : raw.infer registry = some typed) :
    ∃ selected : Formed (context := context), reuse registry (.quoteType raw) = some selected ∧
      Russell.decodeFibrant selected.code = typed.type := by
  let code := DependentRussell.quote typed.checked.derivation.formation
  refine ⟨⟨code, DependentRussell.form code⟩, ?_, DependentRussell.reuse_quote typed.checked.derivation.formation⟩
  unfold reuse
  rw [infer, read, Option.map_some, Option.map_some]

end WrittenRussell

namespace RawExample

open PresheafNat (terminal fibrantNat)

private abbrev scope := Telescope.empty terminal
private abbrev underNat := Telescope.term scope fibrantNat
private def head : Derivation terminal fibrantNat := .given fibrantNat
private def variableForm : Derivation fibrantNat.family.total (variableType underNat 0) := variableFormation underNat 0
private def abstraction : Raw scope := .lambda head (.variable underNat 0)
private def noConversions : Conversions := ⟨fun _ _ => none⟩
private def input : Section fibrantNat := ⟨⟨fun site => ⟨site, (3 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def rejected : Raw scope := .apply head variableForm (.given head input) (.given head input)

#guard (abstraction.infer noConversions).isSome
#guard (rejected.infer noConversions).isNone

private def inFunction : Raw scope :=
  .lambda head (.pathAbstract (.variable (.dimension underNat) 0))

private def aroundFunction : Raw scope :=
  .pathAbstract (.lambda (.given (fibrantNat.reindex (forgetDimension terminal)))
    (.variable (.term (.dimension scope) (fibrantNat.reindex (forgetDimension terminal))) 0))

private def atFunctionEndpoint : Raw scope := .pathApply aroundFunction .top

private abbrev exterior := Russell.UATransport.intervalProduct terminal
private abbrev outerScope := Telescope.dimension scope
private abbrev innerScope := Telescope.dimension outerScope

private def turnDirection : Map exterior exterior :=
  ⟨fun point => (point.1, (cubeMap (fun i : Fin 1 => .literal i false)).apply point.2),
    fun point sub => Prod.ext rfl ((cubeMap (fun i : Fin 1 => .literal i false)).natural point.2 sub)⟩

private def exposedBody : Raw innerScope :=
  let constantNat := fibrantNat.reindex
    ((forgetDimension exterior).thenMap (forgetDimension terminal))
  .given (.given constantNat) ⟨⟨fun site => ⟨site, (5 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def reversedPath : Raw outerScope :=
  .pathApply (.substitute outerScope (Code.factor outerScope turnDirection) (.pathAbstract exposedBody))
    (.literal (0 : Fin 1) true)

private def invalidPath : Raw scope := .pathApply (.given head input) .bottom

#guard (inFunction.infer noConversions).isSome
#guard (aroundFunction.infer noConversions).isSome
#guard (atFunctionEndpoint.infer noConversions).isSome
#guard (reversedPath.infer noConversions).isSome
#guard (invalidPath.infer noConversions).isNone

private def fullNatGlue : DependentGlue.Formation terminal :=
  DependentGlue.FullIdentity.formation fibrantNat head

private def nativeGlue : Section fullNatGlue.type :=
  DependentGlue.introduce fullNatGlue.input fullNatGlue.extension input
    (DependentGlue.FullIdentity.part fibrantNat input)
    (DependentGlue.FullIdentity.compatible fibrantNat input)

private def underType : Small fibrantNat.family.total := variableType underNat 0
private def underMember : Section underType := variableSection underNat 0
private def underGlue : DependentGlue.Formation fibrantNat.family.total :=
  DependentGlue.FullIdentity.formation underType variableForm
private def nestedGlue : Raw scope :=
  .lambda head (.unglue (.given underGlue.tree
    (DependentGlue.introduce underGlue.input underGlue.extension underMember
      (DependentGlue.FullIdentity.part underType underMember)
      (DependentGlue.FullIdentity.compatible underType underMember))))

private def constructThenUnglue : Raw scope := .unglue (.given fullNatGlue.tree nativeGlue)
private def invalidGlue : Raw scope := .unglue (.given head input)

#guard (constructThenUnglue.infer noConversions).isSome
#guard (nestedGlue.infer noConversions).isSome
#guard (invalidGlue.infer noConversions).isNone
#guard (WrittenRussell.reuse noConversions (.quoteType nestedGlue)).isSome
#guard (WrittenRussell.reuse noConversions (.quoteType atFunctionEndpoint)).isSome

private def ungluedNat : Nat :=
  let read := DependentGlue.unglue fullNatGlue.input nativeGlue
  (read.member.apply (d := 0) ()).2

#guard ungluedNat == 3

private def activePieceNat : Nat :=
  let saved := fullNatGlue.input.normalizedGlueEncode.apply (nativeGlue.member.apply (d := 0) ())
  (saved.2.pieces BoundSides.CubeSub.identity True.intro).2

#guard activePieceNat == 3

end RawExample
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
