import CubicalSignatureKaposiKovacsTerminalSpines
import CubicalSignatureKaposiKovacsDisplayedExternal

namespace NatCubical.Glue.Sections.SignatureNativeTelescopeTransport

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at externalArgument externalArgument_at)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureExternalProducts (Argument)

universe u

noncomputable section

variable {A B D Ω Ξ : Context.{u}}

abbrev Decoded {Γ : Context.{u}} (code : Term Γ russellUniverse.{u}) :=
  (Russell.decodeFibrant code.name).family

/-- A named argument over the actual binder projection and incoming
parameters. Its term and the contextual square are both retained. -/
structure ArgumentOver (projection : Map A B) (parameter : Map Ω B) where
  term : Term Ω A
  over : Over projection parameter term

namespace ArgumentOver

variable {p : Map A B} {q : Map D Ξ} {change : Map B Ξ} {parameter : Map Ω B}

def map (argument : ArgumentOver p parameter) (move : FamilyMap p q change) :
    ArgumentOver q (parameter.thenMap change) :=
  ⟨argument.term.follow move.value, fun point => (move.over (argument.term.name.apply point)).trans
    (congrArg change.apply (argument.over point))⟩

def weaken (argument : ArgumentOver p parameter) {X : Context.{u}} (along : Map X Ω) :
    ArgumentOver p (along.thenMap parameter) :=
  ⟨weakenTerm along argument.term, fun point => argument.over (along.apply point)⟩

theorem map_weaken (argument : ArgumentOver p parameter) (move : FamilyMap p q change)
    {X : Context.{u}} (along : Map X Ω) :
    ((argument.weaken along).map move).term.name = ((argument.map move).weaken along).term.name :=
  Map.equal_of_apply_eq fun _ => rfl

theorem map_compose {X Y : Context.{u}} {r : Map X Y} {next : Map Ξ Y}
    (argument : ArgumentOver p parameter) (move : FamilyMap p q change) (last : FamilyMap q r next) :
    ((argument.map move).map last).term.name = (argument.map (move.thenFamily last)).term.name :=
  Map.equal_of_apply_eq fun _ => rfl

def ofMember (parameter : Map Ω B) (code : Term B russellUniverse.{u}) (argument : MemberAt (parameter.thenMap code.name)) :
    ArgumentOver (Decoded code).projection parameter :=
  ⟨decodedArgument parameter code argument, decodedArgument_at parameter code argument⟩

def toMember {code : Term B russellUniverse.{u}} (argument : ArgumentOver (Decoded code).projection parameter) :
    MemberAt (parameter.thenMap code.name) :=
  SignatureLexical.member parameter code.name argument.term.name argument.over

theorem toMember_exact {code : Term B russellUniverse.{u}} (argument : ArgumentOver (Decoded code).projection parameter) :
    (ofMember parameter code argument.toMember).term.name = argument.term.name :=
  Map.equal_of_apply_eq (SignatureLexical.member_reads parameter code.name argument.term.name argument.over)

def ofExternal (parameter : Map Ω B) (domain : Fibrant.{u+1,u} B) (argument : Argument (domain.reindex parameter)) :
    ArgumentOver domain.family.projection parameter :=
  ⟨externalArgument parameter domain argument, externalArgument_at parameter domain argument⟩

def toExternal {domain : Fibrant.{u+1,u} B} (argument : ArgumentOver domain.family.projection parameter) :
    Argument (domain.reindex parameter) :=
  let pulled := domain.family.reindexLift parameter
  ⟨.named (liftMap pulled (Map.identityMap Ω) argument.term.name argument.over),
    fun point => pulled.lift_parameter point _ (argument.over point)⟩

theorem toExternal_exact {domain : Fibrant.{u+1,u} B} (argument : ArgumentOver domain.family.projection parameter) :
    (ofExternal parameter domain argument.toExternal).term.name = argument.term.name :=
  Map.equal_of_apply_eq fun point =>
    (domain.family.reindexLift parameter).lift_value point _ (argument.over point)

end ArgumentOver

section ExternalDomains

open SignatureKaposiKovacsSyntax (Scope)

variable (before after : Scope.{u}) (source : Fibrant.{u+1,u} before.base) (to : Fibrant.{u+1,u} after.base)
  {change : Map before.total after.total} {base : Map before.base after.base}
  (domain : FamilyMap source.family.projection to.family.projection base)
  (parameters : change.thenMap after.parameters = before.parameters.thenMap base)

set_option hygiene false in
local notation "From" => source.family.reindexFamilyMap before.parameters
set_option hygiene false in
local notation "To" => to.family.reindexFamilyMap after.parameters

include parameters in
private theorem external_at {d : Nat} (point : (source.reindex before.parameters).family.total.At d) :
    to.family.projection.apply (domain.value.apply ((From).value.apply point)) =
      after.parameters.apply (change.apply ((source.reindex before.parameters).family.projection.apply point)) :=
  (domain.over ((From).value.apply point)).trans
    ((congrArg base.apply ((From).over point)).trans
      (congrArg (fun map => map.apply ((source.reindex before.parameters).family.projection.apply point)) parameters.symm))

/-- The ordinary external-domain map acts on the two actual two-zone
pullbacks. Only the target pullback's strict universal property is used. -/
def externalDomain :
    FamilyMap (source.reindex before.parameters).family.projection (to.reindex after.parameters).family.projection change :=
  let pulled := to.family.reindexLift after.parameters
  ⟨liftMap pulled ((source.reindex before.parameters).family.projection.thenMap change)
      ((From).value.thenMap domain.value) (external_at before after source to domain parameters),
    fun point => pulled.lift_parameter _ _ (external_at before after source to domain parameters point)⟩

theorem externalDomain_forget :
    (externalDomain before after source to domain parameters).value.thenMap (To).value =
      (From).value.thenMap domain.value :=
  Map.equal_of_apply_eq fun point =>
    (to.family.reindexLift after.parameters).lift_value _ _ (external_at before after source to domain parameters point)

theorem externalDomain_argument {X : Context.{u}} {parameter : Map X before.total}
    (argument : ArgumentOver (source.reindex before.parameters).family.projection parameter) :
    ((argument.map (externalDomain before after source to domain parameters)).term.name).thenMap (To).value =
      argument.term.name.thenMap ((From).value.thenMap domain.value) :=
  congrArg argument.term.name.thenMap (externalDomain_forget before after source to domain parameters)

end ExternalDomains

section ExternalComposition

open SignatureKaposiKovacsSyntax (Scope)

variable {first middle last : Scope.{u}}
  {source : Fibrant.{u+1,u} first.base} {intermediate : Fibrant.{u+1,u} middle.base} {target : Fibrant.{u+1,u} last.base}
  {change : Map first.total middle.total} {move : Map middle.total last.total}
  {base : Map first.base middle.base} {nextBase : Map middle.base last.base}
  (left : FamilyMap source.family.projection intermediate.family.projection base)
  (right : FamilyMap intermediate.family.projection target.family.projection nextBase)
  (firstSquare : change.thenMap middle.parameters = first.parameters.thenMap base)
  (nextSquare : move.thenMap last.parameters = middle.parameters.thenMap nextBase)

include firstSquare nextSquare in
theorem externalParameters_then :
    (change.thenMap move).thenMap last.parameters = first.parameters.thenMap (base.thenMap nextBase) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (change.apply point)) nextSquare).trans
      (congrArg nextBase.apply (congrArg (fun map => map.apply point) firstSquare))

/-- Composing two externally checked domain maps assembles their
composite on the actual native pullbacks, including both projections. -/
theorem externalDomain_then :
    (externalDomain first middle source intermediate left firstSquare).thenFamily
      (externalDomain middle last intermediate target right nextSquare) =
    externalDomain first last source target (left.thenFamily right) (externalParameters_then firstSquare nextSquare) := by
  let before := externalDomain first middle source intermediate left firstSquare
  let after := externalDomain middle last intermediate target right nextSquare
  let composite := externalDomain first last source target (left.thenFamily right) (externalParameters_then firstSquare nextSquare)
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (target.family.reindexLift last.parameters).ext
  · exact ((before.thenFamily after).over point).trans (composite.over point).symm
  · have firstValue := congrArg (fun map => map.apply point)
      (externalDomain_forget first middle source intermediate left firstSquare)
    have nextValue := congrArg (fun map => map.apply (before.value.apply point))
      (externalDomain_forget middle last intermediate target right nextSquare)
    have directValue := congrArg (fun map => map.apply point)
      (externalDomain_forget first last source target (left.thenFamily right) (externalParameters_then firstSquare nextSquare))
    exact nextValue.trans ((congrArg right.value.apply firstValue).trans directValue.symm)

end ExternalComposition

/-- The terminal context of an actual type formation, beneath all its
ordinary external and decoded positive binders. -/
def leafContext : ∀ {Γ : Context.{u}}, TypeForm Γ → Context.{u}
  | Γ, .universeType => Γ
  | Γ, .decoded _ => Γ
  | Γ, .codeIdentity _ _ => Γ
  | _, .inductiveProduct _ body => leafContext body
  | _, .externalProduct _ body => leafContext body

def leafForm : ∀ {Γ : Context.{u}} (formed : TypeForm Γ), TypeForm (leafContext formed)
  | _, .universeType => .universeType
  | _, .decoded code => .decoded code
  | _, .codeIdentity first next => .codeIdentity first next
  | _, .inductiveProduct _ body => leafForm body
  | _, .externalProduct _ body => leafForm body

inductive Leaf {Γ : Context.{u}} : TypeForm Γ → Type (u+2) where
  | universe : Leaf .universeType
  | decoded {code : Term Γ russellUniverse.{u}} : Leaf (.decoded code)
  | identity {first next : Term Γ russellUniverse.{u}} : Leaf (.codeIdentity first next)

namespace Leaf

def name {form : TypeForm A} (leaf : Leaf form) (incoming : Map Ω A) : Map Ω (leafContext form) := by
  cases leaf <;> exact incoming

def between {first : TypeForm A} {next : TypeForm B} (left : Leaf first) (right : Leaf next) (change : Map A B) :
    Map (leafContext first) (leafContext next) := by
  cases left <;> cases right <;> exact change

end Leaf

/-- A map of native product spines keeps each binder's actual family
map between the two decoded domains or the two external domains. -/
inductive Transport :
    ∀ {A B : Context.{u}}, TypeForm A → TypeForm B → Map A B → Type (u+2) where
  | leaf {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B} :
      Leaf first → Leaf next → Transport first next change
  | positive {A B : Context.{u}} {source : Term A russellUniverse.{u}} {to : Term B russellUniverse.{u}}
      {first : TypeForm (Decoded source).total} {next : TypeForm (Decoded to).total} {change : Map A B}
      (domain : FamilyMap (Decoded source).projection (Decoded to).projection change) :
      Transport first next domain.value → Transport (.inductiveProduct source first) (.inductiveProduct to next) change
  | external {A B : Context.{u}} {source : Fibrant.{u+1,u} A} {to : Fibrant.{u+1,u} B}
      {first : TypeForm source.family.total} {next : TypeForm to.family.total} {change : Map A B}
      (domain : FamilyMap source.family.projection to.family.projection change) :
      Transport first next domain.value → Transport (.externalProduct source first) (.externalProduct to next) change

namespace Transport

def leafMap : ∀ {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B},
    Transport first next change → Map (leafContext first) (leafContext next)
  | _, _, _, _, change, .leaf left right => left.between right change
  | _, _, _, _, _, .positive (source := code) (to := other) (first := first) (next := next) domain tail =>
    @leafMap (Decoded code).total (Decoded other).total first next domain.value tail
  | _, _, _, _, _, .external (source := source) (to := to) (first := first) (next := next) domain tail =>
    @leafMap source.family.total to.family.total first next domain.value tail

def id : ∀ {A : Context.{u}} (formed : TypeForm A), Transport formed formed (Map.identityMap A)
  | _, .universeType => .leaf .universe .universe
  | _, .decoded _ => .leaf .decoded .decoded
  | _, .codeIdentity _ _ => .leaf .identity .identity
  | _, .inductiveProduct code body => .positive (FamilyMap.identityFamily (Decoded code).projection) (id body)
  | _, .externalProduct domain body => .external (FamilyMap.identityFamily domain.family.projection) (id body)

def thenTransport :
    ∀ {A B D : Context.{u}} {first : TypeForm A} {middle : TypeForm B} {last : TypeForm D}
      {change : Map A B} {move : Map B D},
      Transport first middle change → Transport middle last move → Transport first last (change.thenMap move)
  | _, _, _, _, _, _, _, _, .leaf left _, .leaf _ right => .leaf left right
  | _, _, _, _, _, _, _, _, .leaf _ impossible, .positive _ _ => by cases impossible
  | _, _, _, _, _, _, _, _, .leaf _ impossible, .external _ _ => by cases impossible
  | _, _, _, _, _, _, _, _, .positive _ _, .leaf impossible _ => by cases impossible
  | _, _, _, _, _, _, _, _, .external _ _, .leaf impossible _ => by cases impossible
  | _, _, _, _, _, _, _, _, .positive source tail, .positive to rest =>
    .positive (source.thenFamily to) (thenTransport tail rest)
  | _, _, _, _, _, _, _, _, .external source tail, .external to rest =>
    .external (source.thenFamily to) (thenTransport tail rest)

theorem leafMap_then {first : TypeForm A} {middle : TypeForm B} {last : TypeForm D}
    {change : Map A B} {move : Map B D} (source : Transport first middle change) (to : Transport middle last move) :
    (source.thenTransport to).leafMap = source.leafMap.thenMap to.leafMap := by
  induction source generalizing D with
  | leaf left mid =>
    cases to with
    | leaf mid2 right => cases left <;> cases mid <;> cases mid2 <;> cases right <;> rfl
    | positive | external => cases mid
  | positive _ _ induction =>
    cases to with
    | leaf impossible _ => cases impossible
    | positive _ rest => exact induction rest
  | external _ _ induction =>
    cases to with
    | leaf impossible _ => cases impossible
    | external _ rest => exact induction rest

end Transport

/-- A typed spine uses the actual names of preceding arguments as
the parameters of all later dependent cuts. -/
inductive Arguments (Ω : Context.{u}) :
    ∀ {A : Context.{u}}, TypeForm A → Map Ω A → Type (u+2) where
  | leaf {A : Context.{u}} {form : TypeForm A} {parameter : Map Ω A} : Leaf form → Arguments Ω form parameter
  | positive {A : Context.{u}} {code : Term A russellUniverse.{u}} {body : TypeForm (Decoded code).total}
      {parameter : Map Ω A} (argument : ArgumentOver (Decoded code).projection parameter) :
      Arguments Ω body argument.term.name → Arguments Ω (.inductiveProduct code body) parameter
  | external {A : Context.{u}} {domain : Fibrant.{u+1,u} A} {body : TypeForm domain.family.total}
      {parameter : Map Ω A} (argument : ArgumentOver domain.family.projection parameter) :
      Arguments Ω body argument.term.name → Arguments Ω (.externalProduct domain body) parameter

namespace Arguments

def finalParameter :
    ∀ {A : Context.{u}} {form : TypeForm A} {parameter : Map Ω A},
      Arguments Ω form parameter → Map Ω (leafContext form)
  | _, _, parameter, .leaf stop => stop.name parameter
  | _, _, _, .positive (code := code) (body := body) argument tail =>
    @finalParameter (Decoded code).total body argument.term.name tail
  | _, _, _, .external (domain := domain) (body := body) argument tail =>
    @finalParameter domain.family.total body argument.term.name tail

def weaken :
    ∀ {A : Context.{u}} {form : TypeForm A} {parameter : Map Ω A},
      Arguments Ω form parameter → (along : Map Ξ Ω) → Arguments Ξ form (along.thenMap parameter)
  | _, _, _, .leaf stop, _ => .leaf stop
  | _, _, _, .positive selected next, along => .positive (selected.weaken along) (weaken next along)
  | _, _, _, .external selected next, along => .external (selected.weaken along) (weaken next along)

def push :
    ∀ {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B} {parameter : Map Ω A},
      Transport first next change → Arguments Ω first parameter → Arguments Ω next (parameter.thenMap change)
  | _, _, _, _, _, _, .leaf _ final, _ => .leaf final
  | _, _, _, _, _, _, .positive _ _, .leaf impossible => by cases impossible
  | _, _, _, _, _, _, .external _ _, .leaf impossible => by cases impossible
  | _, _, _, _, _, _, .positive move tail, .positive selected rest =>
    .positive (selected.map move) (push tail rest)
  | _, _, _, _, _, _, .external move tail, .external selected rest =>
    .external (selected.map move) (push tail rest)

theorem final_weaken {form : TypeForm A} {parameter : Map Ω A} (arguments : Arguments Ω form parameter)
    (along : Map Ξ Ω) : (arguments.weaken along).finalParameter = along.thenMap arguments.finalParameter := by
  induction arguments with
  | leaf stop => cases stop <;> rfl
  | positive _ _ induction | external _ _ induction => exact induction

theorem final_push {first : TypeForm A} {next : TypeForm B} {change : Map A B} {parameter : Map Ω A}
    (transport : Transport first next change) (arguments : Arguments Ω first parameter) :
    (push transport arguments).finalParameter = arguments.finalParameter.thenMap transport.leafMap := by
  induction transport with
  | leaf first next =>
    cases first <;> cases next <;> cases arguments
    all_goals rename_i stop; cases stop; rfl
  | positive _ _ induction =>
    cases arguments with
    | leaf impossible => cases impossible
    | positive _ rest => exact induction rest
  | external _ _ induction =>
    cases arguments with
    | leaf impossible => cases impossible
    | external _ rest => exact induction rest

/-- The terminal map obtained by successive transported cuts is
the map obtained using their composite telescope transport. -/
theorem final_push_then {first : TypeForm A} {middle : TypeForm B} {last : TypeForm D}
    {change : Map A B} {move : Map B D} {parameter : Map Ω A}
    (source : Transport first middle change) (to : Transport middle last move) (arguments : Arguments Ω first parameter) :
    (push to (push source arguments)).finalParameter = (push (source.thenTransport to) arguments).finalParameter := by
  rw [final_push, final_push, final_push, Transport.leafMap_then]
  exact Map.equal_of_apply_eq fun _ => rfl

theorem final_push_weaken {first : TypeForm A} {next : TypeForm B} {change : Map A B} {parameter : Map Ω A}
    (transport : Transport first next change) (arguments : Arguments Ω first parameter) (along : Map Ξ Ω) :
    (push transport (arguments.weaken along)).finalParameter = ((push transport arguments).weaken along).finalParameter := by
  rw [final_push, final_weaken, final_weaken, final_push]
  exact Map.equal_of_apply_eq fun _ => rfl

end Arguments

section Evaluation

open SignatureLargeApplication (apply apply_at apply_weaken)

variable {domain : Fibrant.{u+1,u} A} {parameter : Map Ω A}

/-- Cut a native function at the named argument of this actual
domain. The dependent parameter of the result is the argument name. -/
def cut (body : Formed domain.family.total)
    (function : ArgumentOver (Formed.product domain body).projection parameter)
    (argument : ArgumentOver domain.family.projection parameter) :
    ArgumentOver body.projection argument.term.name :=
  ⟨apply parameter body function.term function.over argument.term argument.over,
    apply_at parameter body function.term function.over argument.term argument.over⟩

theorem cut_name_eq (body : Formed domain.family.total)
    {first next : ArgumentOver (Formed.product domain body).projection parameter}
    (argument : ArgumentOver domain.family.projection parameter) (named : first.term.name = next.term.name) :
    (cut body first argument).term.name = (cut body next argument).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have sameFunction := congrArg (fun map => map.apply point) named
  cases body <;>
    exact DependentProduct.evaluate_eq sameFunction rfl
      ((argument.over point).trans (first.over point).symm) ((argument.over point).trans (next.over point).symm)

theorem cut_weaken (body : Formed domain.family.total)
    (function : ArgumentOver (Formed.product domain body).projection parameter)
    (argument : ArgumentOver domain.family.projection parameter) (along : Map Ξ Ω) :
    (cut body (function.weaken along) (argument.weaken along)).term.name =
      ((cut body function argument).weaken along).term.name :=
  apply_weaken parameter body function.term function.over argument.term argument.over along

/-- The whole native product spine evaluates by the actual dependent
cut, iterated until its checked leaf. -/
def Arguments.evaluate :
    ∀ {A : Context.{u}} {form : TypeForm A} {parameter : Map Ω A}
      (arguments : Arguments Ω form parameter), ArgumentOver form.formed.projection parameter →
      ArgumentOver (leafForm form).formed.projection arguments.finalParameter
  | _, _, _, .leaf .universe, function => function
  | _, _, _, .leaf .decoded, function => function
  | _, _, _, .leaf .identity, function => function
  | _, _, _, .positive (code := code) (body := body) argument tail, function =>
    @Arguments.evaluate (Decoded code).total body argument.term.name tail (cut body.formed function argument)
  | _, _, _, .external (domain := domain) (body := body) argument tail, function =>
    @Arguments.evaluate domain.family.total body argument.term.name tail (cut body.formed function argument)

theorem Arguments.evaluate_name_eq {form : TypeForm A} {parameter : Map Ω A} (arguments : Arguments Ω form parameter)
    {first next : ArgumentOver form.formed.projection parameter}
    (named : first.term.name = next.term.name) :
    (arguments.evaluate first).term.name = (arguments.evaluate next).term.name := by
  induction arguments with
  | leaf stop => cases stop <;> exact named
  | positive argument rest induction | external argument rest induction =>
    exact induction (cut_name_eq _ argument named)

theorem Arguments.evaluate_weaken {form : TypeForm A} {parameter : Map Ω A} (arguments : Arguments Ω form parameter)
    (function : ArgumentOver form.formed.projection parameter) (along : Map Ξ Ω) :
    ((arguments.weaken along).evaluate (function.weaken along)).term.name =
      ((arguments.evaluate function).weaken along).term.name := by
  induction arguments with
  | leaf stop => cases stop <;> rfl
  | positive argument rest induction | external argument rest induction =>
    exact ((rest.weaken along).evaluate_name_eq (cut_weaken _ function argument along)).trans (induction _)

end Evaluation

section Applied

open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Applied Cursor Spine)

variable {host : Host.{u}} {current : Scope.{u}}

/-- Read the typed named argument spine from the actual accepted
native application, including the selected external argument. -/
def nativeArguments : ∀ {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} {spine : Spine host recipe} {source : RawTerm}
    {cursor : Cursor host current formed source}, Applied host current spine cursor →
      Arguments current.total formed cursor.sectionValue.parameter
  | _, _, _, _, _, _, _, .sort _ => .leaf .universe
  | _, _, _, _, _, _, _, .member _ => .leaf .decoded
  | _, _, _, _, _, _, _, .identity _ => .leaf .identity
  | _, _, _, _, _, _, _, .positive input tail =>
    .positive ⟨input.argumentAt, input.argumentAt_over⟩ (@nativeArguments _ _ _ _ _ _ _ tail)
  | _, _, _, _, _, _, _, .external input tail =>
    .external ⟨input.argumentAt, input.argumentAt_over⟩ (@nativeArguments _ _ _ _ _ _ _ tail)

theorem leafContext_spine {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} (spine : Spine host recipe) :
    leafContext formed = spine.terminal.frame.total := by
  induction spine with
  | sort | member | identity => rfl
  | positive _ _ induction | external _ _ induction => exact induction

theorem nativeArguments_final {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} {spine : Spine host recipe} {source : RawTerm}
    {cursor : Cursor host current formed source} (checked : Applied host current spine cursor) :
    HEq (nativeArguments checked).finalParameter checked.finish.sectionValue.parameter := by
  induction checked with
  | sort | member | identity => exact HEq.rfl
  | positive _ _ induction | external _ _ induction => exact induction

private theorem cast_from_heq {α β : Type (u+1)} (equal : α = β) {first : α} {next : β}
    (same : HEq first next) : first = cast equal.symm next := by
  cases equal
  exact eq_of_heq same

/-- Transport the complete argument spine starting from a successful
native read; the terminal parameter follows the actual leaf map. -/
theorem nativeArguments_push {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} {spine : Spine host recipe} {source : RawTerm}
    {cursor : Cursor host current formed source} (checked : Applied host current spine cursor)
    {next : TypeForm B} {change : Map frame.total B} (transport : Transport formed next change) :
    (Arguments.push transport (nativeArguments checked)).finalParameter =
      (cast (congrArg (Map current.total) (leafContext_spine spine).symm)
        checked.finish.sectionValue.parameter).thenMap transport.leafMap := by
  have actual := cast_from_heq (congrArg (Map current.total) (leafContext_spine spine)) (nativeArguments_final checked)
  exact (Arguments.final_push transport (nativeArguments checked)).trans
    (congrArg (fun parameter => parameter.thenMap transport.leafMap) actual)

theorem nativeArguments_evaluate {frame : Scope.{u}} {written : RawType} {formed : TypeForm frame.total}
    {recipe : Recipe host frame written formed} {spine : Spine host recipe} {source : RawTerm}
    {cursor : Cursor host current formed source} (checked : Applied host current spine cursor) :
    HEq ((nativeArguments checked).evaluate ⟨cursor.sectionValue.term, cursor.sectionValue.over⟩).term.name
      checked.finish.sectionValue.term.name := by
  induction checked with
  | sort | member | identity => exact HEq.rfl
  | positive _ _ induction | external _ _ induction => exact induction

end Applied

end
end NatCubical.Glue.Sections.SignatureNativeTelescopeTransport
