import CubicalSignatureKaposiKovacsDisplayedTermApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)

universe u

noncomputable section

section Arguments

variable {Γ Δ : Context.{u}} {domain : Fibrant.{u+1,u} Γ} {body : Formed domain.family.total}
  {change : Map Δ Γ} {fn : Term Δ (Formed.product domain body).total}

theorem relativeArgument (fnOver : Over (Formed.product domain body).projection change fn)
    (argument : Term Δ domain.family.total)
    (atChange : Over domain.family.projection change argument) :
    Over domain.family.projection (PositiveData.parameter fn) argument :=
  fun point => (atChange point).trans (fnOver point).symm

theorem relativeApplication (fnOver : Over (Formed.product domain body).projection change fn)
    (argument : Term Δ domain.family.total)
    (atChange : Over domain.family.projection change argument) :
    (SignatureLargeApplication.apply (PositiveData.parameter fn) body fn (fun _ => rfl) argument
      (relativeArgument fnOver argument atChange)).name =
    (SignatureLargeApplication.apply change body fn fnOver argument atChange).name := by
  cases body <;> rfl

end Arguments

private abbrev checkedExternal {scope : Scope.{u}} {external : Fibrant.{u+1,u} scope.base}
    {Γ : Context.{u}} {domain : Fibrant.{u+1,u} Γ} {change : Map scope.total Γ}
    (argument : Argument external) (same : external.reindex scope.parameters = domain.reindex change) :=
  SignatureLargeApplication.externalArgument change domain
    (same ▸ ExternalTheory.pullArgument scope.parameters argument)

private theorem checked_external_at {scope : Scope.{u}} {external : Fibrant.{u+1,u} scope.base}
    {Γ : Context.{u}} {domain : Fibrant.{u+1,u} Γ} {change : Map scope.total Γ}
    (argument : Argument external) (same : external.reindex scope.parameters = domain.reindex change) :
    Over domain.family.projection change (checkedExternal argument same) :=
  SignatureLargeApplication.externalArgument_at change domain
    (same ▸ ExternalTheory.pullArgument scope.parameters argument)

private abbrev checkedSmall {scope : Scope.{u}} {external : Fibrant.{u+1,u} scope.base}
    {product : Product scope.total} (argument : Argument external)
    (same : external.reindex scope.parameters = product.domain) : Argument product.domain :=
  same ▸ ExternalTheory.pullArgument scope.parameters argument

section Replay

variable (host : Host.{u}) (scope : Scope.{u}) {P : Context.{u}} (over : Map P scope.total)

/-- The application fragment replays bottom-up. Only a variable carries
a supplied witness. Each application node stores the same domain
conversion inspected by the source checker and the body predicate used
by its native displayed product. -/
inductive Replay : {D O : Context.{u}} → Map D O → Map P O → RawTerm → Value scope.total → Type (u+2)
  | lookup {D O : Context.{u}} {erase : Map D O} {value : Map P O}
      {index : Nat} {entry : Value scope.total} (found : scope.locals[index]? = some entry)
      (witness : Witness erase value) : Replay erase value (.variable index) entry
  | positive {Γ : Context.{u}} {change : Map scope.total Γ}
      {code : Term Γ russellUniverse.{u}} {body : TypeForm (Russell.decodeFibrant code.name).family.total}
      {function : Term scope.total (TypeForm.inductiveProduct code body).formed.total}
      (fnOver : Over (TypeForm.inductiveProduct code body).formed.projection change function)
      (data : ContextualData function) {writtenFn writtenArg : RawTerm} {entry : Value scope.total}
      {argCode : Map scope.total russellUniverse.{u}} {seen : MemberAt argCode}
      (read : entry.eraseCore = some (.member argCode seen))
      (checked : MemberAt (change.thenMap code.name)) (converted : host.identity.member seen = some checked)
      (fn : Replay data.displayed.family.projection over writtenFn
        (.bound ⟨Γ, .inductiveProduct code body, change⟩ function fnOver))
      (arg : Replay data.argument.projection
        (argumentOrdinary (fn := function) (over := over) (SignatureLargeApplication.decodedArgument change code checked)
          (relativeArgument fnOver _ (SignatureLargeApplication.decodedArgument_at change code checked))).name
        writtenArg entry) :
      Replay data.ordinaryResult
        (over.thenMap (SignatureLargeApplication.apply change body.formed function fnOver
          (SignatureLargeApplication.decodedArgument change code checked)
          (SignatureLargeApplication.decodedArgument_at change code checked)).name)
        (.positiveApply writtenFn writtenArg)
        (Value.applyAt change body function fnOver (SignatureLargeApplication.decodedArgument change code checked)
          (SignatureLargeApplication.decodedArgument_at change code checked))
  | external {Γ : Context.{u}} {change : Map scope.total Γ}
      {domain : Fibrant.{u+1,u} Γ} {body : TypeForm domain.family.total}
      {function : Term scope.total (TypeForm.externalProduct domain body).formed.total}
      (fnOver : Over (TypeForm.externalProduct domain body).formed.projection change function)
      (predicate : Fibrant.{u+1,u+1} (ExternalFrame.Site
        (b := body.formed.projection.pullbackProjection (PositiveData.ordinaryValue function))))
      {token : Nat} {writtenFn : RawTerm} {external : Fibrant.{u+1,u} scope.base} (argument : Argument external)
      (found : host.external.term scope.base token = some ⟨external, argument⟩)
      (same : external.reindex scope.parameters = domain.reindex change)
      (fn : Replay (DependentProduct.displayed (largeArgument function).family.projection
        ((largeFrame function).pulled predicate).family.projection).projection over writtenFn
        (.bound ⟨Γ, .externalProduct domain body, change⟩ function fnOver)) :
      Replay (largeResult function predicate)
        (over.thenMap (SignatureLargeApplication.apply change body.formed function fnOver
          (checkedExternal argument same) (checked_external_at argument same)).name)
        (.externalApply writtenFn token)
        (Value.applyAt change body function fnOver (checkedExternal argument same) (checked_external_at argument same))
  | infinitary {token : Nat} {writtenFn : RawTerm} {entry : Value scope.total}
      {external : Fibrant.{u+1,u} scope.base} (argument : Argument external)
      (found : host.external.term scope.base token = some ⟨external, argument⟩)
      {code : Map scope.total russellUniverse.{u}} {rawMember : MemberAt code}
      (read : entry.eraseCore = some (.member code rawMember))
      (head : ProductHead code) (headAt : host.smallProduct scope.total code = some head)
      (same : external.reindex scope.parameters = head.product.domain)
      (predicate : Fibrant.{u+1,u} (ExternalFrame.Site (b := head.product.codomain.family.projection)))
      (fn : Replay (SmallDisplay (function := head.formed.symm ▸ rawMember) predicate).family.projection
        over writtenFn entry) :
      Replay (smallResult (function := head.formed.symm ▸ rawMember) predicate)
        (over.thenMap ((head.product.apply (head.formed.symm ▸ rawMember) (checkedSmall (product := head.product) argument same)).term.name.thenMap
          (smallMemberRead head.product (checkedSmall (product := head.product) argument same))))
        (.infinitaryApply writtenFn token) (.core (head.apply rawMember (checkedSmall (product := head.product) argument same)))
  | transport {D D' O : Context.{u}} {erase : Map D O} {erase' : Map D' O} {value : Map P O}
      {written : RawTerm} {entry : Value scope.total}
      (comparison : Map D D') (commutes : comparison.thenMap erase' = erase)
      (input : Replay erase value written entry) : Replay erase' value written entry

  | observe {D O O' : Context.{u}} {erase : Map D O} {value : Map P O} {target : Map P O'}
      {written : RawTerm} {entry : Value scope.total} (observation : Map O O')
      (commutes : value.thenMap observation = target) (input : Replay erase value written entry) :
      Replay (erase.thenMap observation) target written entry

namespace Replay

variable {host scope over} {D O : Context.{u}} {erase : Map D O} {value : Map P O} {written : RawTerm}
  {entry : Value scope.total}

theorem accepted (trace : Replay host scope over erase value written entry) :
    RawTerm.elaborate host scope written = some entry := by
  induction trace with
  | lookup found _ => exact found
  | positive fnOver _ read checked converted _ _ fnReplay argReplay =>
    exact (RawTerm.positive_apply_iff host scope _ _ _).mpr
      ⟨_, _, fnReplay, argReplay, (Value.positiveApply_product_iff host.identity _ _ _ _ fnOver _ _).mpr
        ⟨_, _, checked, read, converted, rfl⟩⟩
  | external fnOver _ argument found same _ fnReplay =>
    rw [RawTerm.elaborate, fnReplay]
    exact (host.largeApply_iff scope _ _ _ _ fnOver _ _).mpr ⟨_, argument, same, found, rfl⟩
  | infinitary argument found read head headAt same _ _ fnReplay =>
    exact RawTerm.infinitary_apply_of_current host scope fnReplay
      ((host.smallApply_iff scope _ _ _).mpr ⟨_, argument, _, _, head, same, found, read, headAt, rfl⟩)
  | transport _ _ _ ih => exact ih
  | observe _ _ _ ih => exact ih

def witness (trace : Replay host scope over erase value written entry) : Witness erase value := by
  induction trace with
  | lookup _ found => exact found
  | positive fnOver data _ checked _ _ _ ihFn ihArg =>
    let actual := SignatureLargeApplication.decodedArgument _ _ checked
    let agrees {d : Nat} (point : scope.total.At d) := SignatureLargeApplication.decodedArgument_at _ _ checked point
    let applied := SignatureKaposiKovacsDisplayedTermApplications.positive data ihFn actual (relativeArgument fnOver actual agrees) ihArg
    exact ⟨applied.name, applied.reads.trans (congrArg over.thenMap (relativeApplication fnOver actual agrees))⟩
  | external fnOver predicate argument _ same _ ihFn =>
    let actual := checkedExternal argument same
    let agrees {d : Nat} (point : scope.total.At d) := checked_external_at argument same point
    let applied := large _ predicate ihFn actual (relativeArgument fnOver actual agrees)
    exact ⟨applied.name, applied.reads.trans (congrArg over.thenMap (relativeApplication fnOver actual agrees))⟩
  | infinitary argument _ _ _ _ same predicate _ ihFn =>
    exact small predicate ihFn (same ▸ ExternalTheory.pullArgument scope.parameters argument)
  | transport comparison commutes _ input => exact input.transport comparison commutes
  | observe observation commutes _ input =>
    exact ⟨input.name, (congrArg (fun map => map.thenMap observation) input.reads).trans commutes⟩

def substitute {Q : Context.{u}} (trace : Replay host scope over erase value written entry) (change : Map Q P) :
    Replay host scope (change.thenMap over) erase (change.thenMap value) written entry := by
  induction trace with
  | lookup found selected => exact .lookup found (selected.substitute change)
  | positive fnOver data read checked converted _ _ ihFn ihArg =>
    exact .positive fnOver data read checked converted ihFn ihArg
  | external fnOver predicate argument found same _ ihFn =>
    exact .external fnOver predicate argument found same ihFn
  | infinitary argument found read head headAt same predicate _ ihFn =>
    exact .infinitary argument found read head headAt same predicate ihFn
  | transport comparison commutes _ input =>
    exact .transport comparison commutes input
  | observe observation commutes _ input =>
    exact .observe observation (congrArg change.thenMap commutes) input

theorem substitute_witness {Q : Context.{u}} (trace : Replay host scope over erase value written entry)
    (change : Map Q P) : (trace.substitute change).witness.name = change.thenMap trace.witness.name := by
  induction trace with
  | lookup => rfl
  | @positive Γ parameters code body function fnOver data _ _ _ _ _ _ checked _ fn arg ihFn ihArg =>
    let input := SignatureLargeApplication.decodedArgument parameters code checked
    let fits {d : Nat} (point : scope.total.At d) :=
      relativeArgument fnOver input (SignatureLargeApplication.decodedArgument_at parameters code checked) point
    change (SignatureKaposiKovacsDisplayedTermApplications.positive data (fn.substitute change).witness input fits
      (arg.substitute change).witness).name =
      change.thenMap (SignatureKaposiKovacsDisplayedTermApplications.positive data fn.witness input fits arg.witness).name
    have exactFn : (fn.substitute change).witness = fn.witness.substitute change := Witness.equal ihFn
    have exactArg : (arg.substitute change).witness = arg.witness.substitute change := Witness.equal ihArg
    rw [exactFn, exactArg]
    exact positive_substitute data fn.witness input fits arg.witness change
  | @external Γ parameters domain body function fnOver predicate _ _ _ argument _ same fn ihFn =>
    let input := checkedExternal argument same
    let fits {d : Nat} (point : scope.total.At d) :=
      relativeArgument fnOver input (checked_external_at argument same) point
    change (large function predicate (fn.substitute change).witness input fits).name =
      change.thenMap (large function predicate fn.witness input fits).name
    have exactFn : (fn.substitute change).witness = fn.witness.substitute change := Witness.equal ihFn
    rw [exactFn]
    exact large_substitute function change predicate fn.witness input fits
  | @infinitary token writtenFn entry external argument found code rawMember read head headAt same predicate fn ihFn =>
    let input := checkedSmall (product := head.product) argument same
    change (small predicate (fn.substitute change).witness input).name = change.thenMap (small predicate fn.witness input).name
    have exactFn : (fn.substitute change).witness = fn.witness.substitute change := Witness.equal ihFn
    rw [exactFn]
    exact small_substitute change predicate fn.witness input
  | transport comparison commutes input ih =>
    exact congrArg (fun map => map.thenMap comparison) ih
  | observe _ _ _ ih => exact ih

/-- Crossing an external binder weakens the original lexical choice
and its displayed witness along the actual extension projection. -/
def lookupUnderExternal (host : Host.{u}) (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
    {P D O : Context.{u}} (over : Map P (scope.underExternal domain).total)
    {erase : Map D O} {ordinary : Map scope.total O} {index : Nat} {entry : Value scope.total}
    (found : scope.locals[index]? = some entry) (witness : Witness erase ordinary) :
    Replay host (scope.underExternal domain) over erase
      ((over.thenMap (domain.reindex scope.parameters).family.projection).thenMap ordinary) (.variable index)
      (Value.weaken (domain.reindex scope.parameters).family.projection entry) :=
  .lookup (by rw [Scope.underExternal_local, found]; rfl)
    (witness.substitute (over.thenMap (domain.reindex scope.parameters).family.projection))

theorem lookup_under_external_name (host : Host.{u}) (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
    {P D O : Context.{u}} (over : Map P (scope.underExternal domain).total)
    {erase : Map D O} {ordinary : Map scope.total O} {index : Nat} {entry : Value scope.total}
    (found : scope.locals[index]? = some entry) (witness : Witness erase ordinary) :
    (lookupUnderExternal host scope domain over found witness).witness.name =
      (over.thenMap (domain.reindex scope.parameters).family.projection).thenMap witness.name :=
  rfl

end Replay
end Replay
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications
