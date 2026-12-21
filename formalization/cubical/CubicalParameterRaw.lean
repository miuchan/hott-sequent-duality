import CubicalRawGeometryElaboration
import CubicalRawNativeCutBridge

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open NativeJudgement (RuleTree)

/-- Finite annotated syntax with chart-coded geometry at arbitrary depth.
Each operand is syntax in its own actual telescope, including the scope
under a dependent wall and its composition dimension. -/
inductive ParameterRaw : {context : Presheaf.{0}} → {count : Nat} → Telescope context count → Type 1
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) : ParameterRaw scope
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) : ParameterRaw scope
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (domainForm : Derivation context domain) (body : ParameterRaw (.term scope domain)) : ParameterRaw scope
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (function argument : ParameterRaw scope) : ParameterRaw scope
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (first second : ParameterRaw scope) : ParameterRaw scope
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (pair : ParameterRaw scope) : ParameterRaw scope
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (domainForm : Derivation context domain)
      (bodyForm : Derivation domain.family.total bodyType) (pair : ParameterRaw scope) : ParameterRaw scope
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context}
      (written : Code new scope change) (term : ParameterRaw scope) : ParameterRaw newScope
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (term : ParameterRaw scope) : ParameterRaw scope

  | pathAbstract {context : Presheaf.{0}} {scope : Telescope context count}
      (body : ParameterRaw (.dimension scope)) : ParameterRaw scope
  | pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : ParameterRaw scope)
      (body : ParameterRaw (.dimension scope)) : ParameterRaw scope
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      (path : ParameterRaw scope) (position : WrittenPosition scope) : ParameterRaw scope

  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : ParameterRaw scope) (part : ParameterRaw (.face scope formed.input.face)) : ParameterRaw scope
  | unglue {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) : ParameterRaw scope
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (code value : ParameterRaw scope) : ParameterRaw scope

  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : CodedComposition scope arity) (cap : ParameterRaw scope)
      (walls : (index : Fin arity) → ParameterRaw (written.sideScope index)) : ParameterRaw scope

namespace CodedComposition

def result {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (written : CodedComposition scope arity) (cap : TypedAt scope written.capType)
    (walls : (i : Fin arity) → TypedAt (written.sideScope i) (written.sideType i))
    (fits : written.boundary.test cap.member (fun i => (walls i).member) = true) : Typed scope :=
  .given written.resultFormation (DependentKan.compose ((written.boundary.exact _ _).mp fits))

end CodedComposition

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

/-- The recursive reading retains the same local conversions and tested
boundary premises as the scoped checker, at the denoted geometry. -/
inductive ParameterElaborates (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → ParameterRaw scope → Typed scope → Prop
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) :
      ParameterElaborates registry (.given (scope := scope) form member) (.given form member)
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      ParameterElaborates registry (.variable scope index) (.reference scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (head : Derivation context domain) {body : ParameterRaw (.term scope domain)} {found : Typed (.term scope domain)}
      (read : ParameterElaborates registry body found) : ParameterElaborates registry (.lambda head body) (.lambda head found)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {fn arg : ParameterRaw scope} {rawFn rawArg : Typed scope} {function : TypedAt scope (domain.pi bodyType)}
      {argument : TypedAt scope domain}
      (fnRead : ParameterElaborates registry fn rawFn) (argRead : ParameterElaborates registry arg rawArg)
      (fnFits : rawFn.coerceTo registry (.pi head tail) = some function)
      (argFits : rawArg.coerceTo registry head = some argument) :
      ParameterElaborates registry (.apply head tail fn arg) (.apply tail function argument)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {left right : ParameterRaw scope} {rawFirst rawSecond : Typed scope} {first : TypedAt scope domain}
      {second : TypedAt scope (bodyType.reindex first.member.member)}
      (leftRead : ParameterElaborates registry left rawFirst) (rightRead : ParameterElaborates registry right rawSecond)
      (leftFits : rawFirst.coerceTo registry head = some first)
      (rightFits : rawSecond.coerceTo registry (.pull tail first.member.member) = some second) :
      ParameterElaborates registry (.pair head tail left right) (.pair tail first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {raw : ParameterRaw scope} {input : Typed scope} {pair : TypedAt scope (domain.sigma bodyType)}
      (read : ParameterElaborates registry raw input) (fits : input.coerceTo registry (.sigma head tail) = some pair) :
      ParameterElaborates registry (.first head tail raw) (.first head pair)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {raw : ParameterRaw scope} {input : Typed scope} {pair : TypedAt scope (domain.sigma bodyType)}
      (read : ParameterElaborates registry raw input) (fits : input.coerceTo registry (.sigma head tail) = some pair) :
      ParameterElaborates registry (.second head tail raw) (.second tail pair)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count} (newScope : Telescope new newCount)
      {change : Map new context} (written : Code new scope change) {term : ParameterRaw scope} {input : Typed scope}
      (checked : ParameterElaborates registry term input) :
      ParameterElaborates registry (.substitute newScope written term) (.substitute newScope written input)
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) {raw : ParameterRaw scope} {input : Typed scope} {output : TypedAt scope type}
      (read : ParameterElaborates registry raw input) (fits : input.coerceTo registry form = some output) :
      ParameterElaborates registry (.ascribe form raw) ⟨type, output⟩

  | pathAbstract {context : Presheaf.{0}} {scope : Telescope context count}
      {body : ParameterRaw (.dimension scope)} {found : Typed (.dimension scope)}
      (read : ParameterElaborates registry body found) :
      ParameterElaborates registry (.pathAbstract body) (.pathAbstract found)
  | pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
      {rawLower rawUpper : Typed scope} {rawBody : Typed (.dimension scope)}
      {lowerChecked : TypedAt scope (written.endpointType false)}
      {upperChecked : TypedAt scope (written.endpointType true)}
      {bodyChecked : TypedAt (.dimension scope) written.ambient}
      (lowerRead : ParameterElaborates registry lower rawLower) (upperRead : ParameterElaborates registry upper rawUpper)
      (bodyRead : ParameterElaborates registry body rawBody)
      (lowerFits : rawLower.coerceTo registry (written.endpointFormation false) = some lowerChecked)
      (upperFits : rawUpper.coerceTo registry (written.endpointFormation true) = some upperChecked)
      (bodyFits : rawBody.coerceTo registry written.formation = some bodyChecked)
      (boundary : written.boundary.test bodyChecked.member
        (written.endpoints lowerChecked.member upperChecked.member) = true) :
      ParameterElaborates registry (.pathAbstractAt written lower upper body)
        (.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary)
  | pathApply {context : Presheaf.{0}} {scope : Telescope context count}
      {path : ParameterRaw scope} (position : WrittenPosition scope)
      {input output : Typed scope} (read : ParameterElaborates registry path input)
      (head : input.pathApplyWritten position = some output) :
      ParameterElaborates registry (.pathApply path position) output

  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      {base : ParameterRaw scope} {part : ParameterRaw (.face scope formed.input.face)}
      {rawBase : Typed scope} {rawPart : Typed (.face scope formed.input.face)}
      {baseChecked : TypedAt scope formed.input.base}
      {partChecked : TypedAt (.face scope formed.input.face) formed.input.part}
      (baseRead : ParameterElaborates registry base rawBase) (partRead : ParameterElaborates registry part rawPart)
      (baseFits : rawBase.coerceTo registry formed.base = some baseChecked)
      (partFits : rawPart.coerceTo registry formed.part = some partChecked)
      (agrees : agreement.test baseChecked.member partChecked.member = true) :
      ParameterElaborates registry (.glue formed agreement base part)
        (Typed.glueValue formed baseChecked partChecked ((agreement.exact _ _).mp agrees))
  | unglue {context : Presheaf.{0}} {scope : Telescope context count}
      {term : ParameterRaw scope} {input output : Typed scope} (read : ParameterElaborates registry term input)
      (selected : input.unglueValue = some output) : ParameterElaborates registry (.unglue term) output
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      {code value : ParameterRaw scope} {rawCode rawValue output : Typed scope} {checkedCode : TypedAt scope carrier}
      (codeRead : ParameterElaborates registry code rawCode) (valueRead : ParameterElaborates registry value rawValue)
      (codeFits : rawCode.coerceTo registry formed = some checkedCode)
      (selected : rawValue.ascribeDecoded registry checkedCode meaning = some output) :
      ParameterElaborates registry (.ascribeRussell formed meaning code value) output

  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : CodedComposition scope arity) {cap : ParameterRaw scope}
      {walls : (index : Fin arity) → ParameterRaw (written.sideScope index)} {rawCap : Typed scope}
      {capChecked : TypedAt scope written.capType}
      {rawWalls : (index : Fin arity) → Typed (written.sideScope index)}
      {wallChecks : (index : Fin arity) → TypedAt (written.sideScope index) (written.sideType index)}
      (capRead : ParameterElaborates registry cap rawCap)
      (sideReads : ∀ index, ParameterElaborates registry (walls index) (rawWalls index))
      (capFits : rawCap.coerceTo registry written.capFormation = some capChecked)
      (sidesFit : ∀ index, (rawWalls index).coerceTo registry (written.sideFormation index) = some (wallChecks index))
      (boundary : written.boundary.test capChecked.member (fun index => (wallChecks index).member) = true) :
      ParameterElaborates registry (.compose written cap walls) (written.result capChecked wallChecks boundary)

private abbrev CertifiedParameter {context : Presheaf.{0}} {scope : Telescope context count} (raw : ParameterRaw scope)
    (registry : Conversions) := {actual : Typed scope // ParameterElaborates registry raw actual}

namespace ParameterRaw

/-- Every successful recursive call returns its derivation. A second
operand is checked only in the fibre selected by the compiled first. -/
def certify (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    (raw : ParameterRaw scope) → Option (CertifiedParameter raw registry)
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
    match selected : found.val.pathApplyWritten position with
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

theorem certify_complete {registry : Conversions} {raw : ParameterRaw scope} {result : Typed scope}
    (read : ParameterElaborates registry raw result) :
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

def infer (registry : Conversions) (term : ParameterRaw scope) : Option (Typed scope) :=
  (term.certify registry).map Subtype.val

theorem infer_sound {registry : Conversions} {raw : ParameterRaw scope} {out : Typed scope}
    (found : raw.infer registry = some out) : ParameterElaborates registry raw out := by
  obtain ⟨proof, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact proof.property

theorem infer_iff (registry : Conversions) (raw : ParameterRaw scope) (result : Typed scope) :
    raw.infer registry = some result ↔ ParameterElaborates registry raw result := by
  refine ⟨infer_sound, fun checked => ?_⟩
  unfold infer
  rw [certify_complete checked]
  rfl

end ParameterRaw

namespace ParameterRaw

def CutFreeSyntax : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → ParameterRaw scope → Prop
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => True
  | _, _, _, .lambda _ body | _, _, _, .pathAbstract body => body.CutFreeSyntax
  | _, _, _, .apply _ _ left right | _, _, _, .pair _ _ left right => left.CutFreeSyntax ∧ right.CutFreeSyntax
  | _, _, _, .first _ _ target | _, _, _, .second _ _ target | _, _, _, .ascribe _ target
    | _, _, _, .unglue target | _, _, _, .pathApply target _ => target.CutFreeSyntax
  | _, _, _, .pathAbstractAt _ low high body => low.CutFreeSyntax ∧ high.CutFreeSyntax ∧ body.CutFreeSyntax
  | _, _, _, .glue _ _ base onFace => base.CutFreeSyntax ∧ onFace.CutFreeSyntax
  | _, _, _, .ascribeRussell _ _ code value => code.CutFreeSyntax ∧ value.CutFreeSyntax
  | _, _, _, .compose _ cap walls => cap.CutFreeSyntax ∧ ∀ i, (walls i).CutFreeSyntax
  | _, _, _, .substitute _ _ _ => False

def ruleTree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → ParameterRaw scope → RuleTree
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => .node .leaf []
  | _, _, _, .lambda _ body => .node .lambda [body.ruleTree]
  | _, _, _, .apply _ _ fn arg => .node .apply [fn.ruleTree, arg.ruleTree]
  | _, _, _, .pair _ _ left right => .node .pair [left.ruleTree, right.ruleTree]
  | _, _, _, .first _ _ q => .node .first [q.ruleTree]
  | _, _, _, .second _ _ q => .node .second [q.ruleTree]
  | _, _, _, .substitute _ _ q | _, _, _, .ascribe _ q => q.ruleTree
  | _, _, _, .pathAbstract body => .node .path [body.ruleTree]
  | _, _, _, .pathAbstractAt _ lower upper body => .node .pathAt [lower.ruleTree, upper.ruleTree, body.ruleTree]
  | _, _, _, .pathApply path _ => .node .pathApply [path.ruleTree]
  | _, _, _, .glue _ _ base part => .node .glue [base.ruleTree, part.ruleTree]
  | _, _, _, .unglue value => .node .unglue [value.ruleTree]
  | _, _, _, .ascribeRussell _ _ code value => .node .russell [code.ruleTree, value.ruleTree]
  | _, _, _, .compose _ cap walls => .node .kan (cap.ruleTree :: List.ofFn (fun i => (walls i).ruleTree))

end ParameterRaw

private theorem chosen_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {input : Typed scope} {type : Small context}
    {form : Derivation context type} {output : TypedAt scope type}
    (choice : input.coerceTo registry form = some output) :
    output.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form output).mp choice
  rfl

private theorem finiteWitnessTable {n : Nat} {Item : Fin n → Type u}
    (holds : (i : Fin n) → Item i → Prop)
    (available : ∀ i, ∃ value, holds i value) : ∃ values : (i : Fin n) → Item i, ∀ i, holds i (values i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨first, firstValid⟩ := available 0
    obtain ⟨rest, restValid⟩ := ih (fun i => holds i.succ) (fun i => available i.succ)
    exact ⟨Fin.cases first rest, fun i => Fin.cases firstValid restValid i⟩

namespace ParameterElaborates

/-- The existing accepted annotated syntax supplies a native checked
derivation, with every cubical root and its typed premises retained. -/
theorem nativeReading {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope}
    (checked : ParameterElaborates registry term typed) :
    ∃ result : NativeReading typed, result.proof.tree = term.ruleTree := by
  induction checked with
  | given form member => exact ⟨⟨.supplied form member, rfl⟩, rfl⟩
  | «variable» scope index => exact ⟨⟨.variable scope index, rfl⟩, rfl⟩
  | lambda form checked child =>
    obtain ⟨body, same⟩ := child
    exact ⟨⟨.lambda form body.proof, congrArg (Derivation.pi form) body.formation⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, same]⟩
  | apply head tail _ _ fnFits argFits fnIH argIH =>
    obtain ⟨fn, fnTree⟩ := fnIH
    obtain ⟨arg, argTree⟩ := argIH
    obtain ⟨fnActual, fnCast⟩ := fn.coerce fnFits
    obtain ⟨argActual, argCast⟩ := arg.coerce argFits
    exact ⟨⟨.apply tail fnActual.proof argActual.proof, rfl⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, fnCast, argCast, fnTree, argTree]⟩
  | pair head tail _ _ leftFits rightFits leftIH rightIH =>
    obtain ⟨left, leftTree⟩ := leftIH
    obtain ⟨right, rightTree⟩ := rightIH
    obtain ⟨leftActual, leftCast⟩ := left.coerce leftFits
    obtain ⟨rightActual, rightCast⟩ := right.coerce rightFits
    exact ⟨⟨.pair tail leftActual.proof rightActual.proof,
      congrArg (fun form => Derivation.sigma form tail) leftActual.formation⟩, by
        simp only [NativeJudgement.tree, ParameterRaw.ruleTree, leftCast, rightCast, leftTree, rightTree]⟩
  | first head tail _ fits ih =>
    obtain ⟨pair, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := pair.coerce fits
    exact ⟨⟨.first head actual.proof, rfl⟩,
      congrArg (fun prior => RuleTree.node .first [prior]) (castTree.trans tree)⟩
  | second head tail _ fits ih =>
    obtain ⟨pair, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := pair.coerce fits
    exact ⟨⟨.second tail actual.proof, rfl⟩, by simp only [NativeJudgement.tree, ParameterRaw.ruleTree, castTree, tree]⟩
  | substitute target written _ ih =>
    obtain ⟨body, tree⟩ := ih
    exact ⟨⟨.substitute rfl written body.proof, congrArg (fun form => Derivation.pull form _) body.formation⟩, tree⟩
  | ascribe form _ fits ih =>
    obtain ⟨member, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := member.coerce fits
    exact ⟨actual, castTree.trans tree⟩
  | pathAbstract _ ih =>
    obtain ⟨body, same⟩ := ih
    exact ⟨⟨.path body.proof, congrArg (fun form => DependentPaths.formPath form _) body.formation⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, same]⟩
  | pathAbstractAt written lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary lowerIH upperIH bodyIH =>
    rename_i lowerRaw upperRaw bodyRaw rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
    obtain ⟨lower, lowerTree⟩ := lowerIH
    obtain ⟨upper, upperTree⟩ := upperIH
    obtain ⟨body, bodyTree⟩ := bodyIH
    obtain ⟨lowerActual, lowerCast⟩ := lower.coerce lowerFits
    obtain ⟨upperActual, upperCast⟩ := upper.coerce upperFits
    obtain ⟨bodyActual, bodyCast⟩ := body.coerce bodyFits
    let ends := written.endpoints lowerChecked.member upperChecked.member
    have fit := (written.boundary.exact _ _).mp boundary
    let assembled := NativeJudgement.pathAt (ends := ends)
      (fun side => match side with | false => lowerActual.proof | true => upperActual.proof)
      bodyActual.proof fit
    exact ⟨⟨assembled,
      congrArg (fun form => DependentPaths.formPath form ends)
        (bodyActual.formation.trans (chosen_formation bodyFits))⟩, by
      change RuleTree.node .pathAt [lowerActual.proof.tree, upperActual.proof.tree, bodyActual.proof.tree] =
        RuleTree.node .pathAt [lowerRaw.ruleTree, upperRaw.ruleTree, bodyRaw.ruleTree]
      rw [lowerCast.trans lowerTree, upperCast.trans upperTree, bodyCast.trans bodyTree]⟩
  | pathApply position _ selected ih =>
    obtain ⟨operand, same⟩ := ih
    obtain ⟨result, rebuilt⟩ := operand.pathApplyWritten position selected
    exact ⟨result, rebuilt.trans (congrArg (fun prior => RuleTree.node .pathApply [prior]) same)⟩
  | glue formed agreement _ _ baseFits partFits agrees baseIH partIH =>
    obtain ⟨base, baseTree⟩ := baseIH
    obtain ⟨part, partTree⟩ := partIH
    obtain ⟨baseActual, baseCast⟩ := base.coerce baseFits
    obtain ⟨partActual, partCast⟩ := part.coerce partFits
    exact ⟨⟨.glue formed baseActual.proof partActual.proof ((agreement.exact _ _).mp agrees), rfl⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, baseCast, partCast, baseTree, partTree]⟩
  | unglue _ selected ih =>
    obtain ⟨operand, same⟩ := ih
    obtain ⟨result, rebuilt⟩ := operand.unglue selected
    exact ⟨result, rebuilt.trans (congrArg (fun prior => RuleTree.node .unglue [prior]) same)⟩
  | ascribeRussell form meaning _ _ codeFits selected codeIH valueIH =>
    obtain ⟨code, codeTree⟩ := codeIH
    obtain ⟨value, valueTree⟩ := valueIH
    obtain ⟨codeActual, codeCast⟩ := code.coerce codeFits
    unfold Typed.ascribeDecoded at selected
    obtain ⟨actual, valueFits, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨valueActual, valueCast⟩ := value.coerce valueFits
    exact ⟨⟨.russell meaning codeActual.proof valueActual.proof, (chosen_formation valueFits).symm⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, codeCast, valueCast, codeTree, valueTree]⟩
  | compose written capRead wallReads capFits wallFits boundary capIH wallIH =>
    rename_i capTerm walls rawCap capChecked rawWalls wallChecks
    obtain ⟨cap, capTree⟩ := capIH
    obtain ⟨capActual, capCast⟩ := cap.coerce capFits
    have each : ∀ i, ∃ row : NativeReading (⟨written.sideType i, wallChecks i⟩ : Typed (written.sideScope i)),
        row.proof.tree = (walls i).ruleTree := by
      intro i
      obtain ⟨source, rule⟩ := wallIH i
      obtain ⟨checked, same⟩ := source.coerce (wallFits i)
      exact ⟨checked, same.trans rule⟩
    obtain ⟨wallProofs, wallTree⟩ := finiteWitnessTable _ each
    let fitted := (written.boundary.exact _ _).mp boundary
    exact ⟨⟨.kan written.faces written.formed capActual.proof (fun i => (wallProofs i).proof) fitted, rfl⟩, by
      simp only [NativeJudgement.tree, ParameterRaw.ruleTree, capCast, capTree]
      exact congrArg (fun rows => RuleTree.node .kan (capTerm.ruleTree :: List.ofFn rows))
        (funext wallTree)⟩

end ParameterElaborates

namespace ParameterRaw

/-- Successful inference in the parameter-coded raw grammar gives a native
cut-free judgement at the identical section and formation. -/
theorem infer_cutFree {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope}
    (accepted : term.infer registry = some typed) :
    ∃ result : NativeJudgement false scope typed.checked.member,
      result.formation = typed.checked.derivation.formation ∧ result.tree = term.ruleTree := by
  obtain ⟨source, tree⟩ := (infer_sound accepted).nativeReading
  exact ⟨source.proof.eliminate, source.proof.eliminate_formation.trans source.formation,
    source.proof.eliminate_tree.trans tree⟩

/-- The same checked source can be rebuilt over an arbitrary mixed map.
The original rule tree survives, even at positions and faces that
need parameters beyond the new telescope's written names. -/
theorem infer_cutFreeAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope} (accepted : term.infer registry = some typed)
    (target : Telescope new newCount) (change : Map new context) :
    ∃ result : NativeJudgement false target (typed.checked.member.pull change),
      result.formation = .pull typed.checked.derivation.formation change ∧ result.tree = term.ruleTree := by
  obtain ⟨source, tree⟩ := (infer_sound accepted).nativeReading
  exact ⟨source.proof.eliminateAlong target change,
    (source.proof.eliminateAlong_formation target change).trans
      (congrArg (fun form => Derivation.pull form change) source.formation),
    (source.proof.eliminateAlong_tree target change).trans tree⟩

end ParameterRaw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
