import CubicalSignatureNativeCoherentConstructorCalls

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLargeFormations (Formed)
open SignatureNativeTelescopeTransport (ArgumentOver Arguments Decoded Leaf Transport cut leafForm)
open SignatureAlgebraMapCubes (Parameters)

universe u v

noncomputable section

/-- A terminal term comparison reads actual names, independently of the derivations naming them. -/
abbrev LeafRelation (Ω : Context.{u}) {A B : Context.{u}} (first : TypeForm A) (next : TypeForm B) :=
  Map Ω (leafForm first).formed.total → Map Ω (leafForm next).formed.total → Prop

/-- The comparison of function values is checked by their native cuts. At each product a local law
    applies to any two arguments related by the actual domain map, and the continuation uses their
    native dependent names. At the terminal field the law reads the two actual values. -/
inductive CutLaw (Ω : Context.{u}) :
    ∀ {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} (_transport : Transport first next change),
      LeafRelation Ω first next → ArgumentOver first.formed.projection p → ArgumentOver next.formed.projection q → Prop where
  | leaf {A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {l : Leaf first} {r : Leaf next}
      {terminal : LeafRelation Ω first next}
      {source : ArgumentOver first.formed.projection p} {target : ArgumentOver next.formed.projection q}
      (compares : terminal ((Arguments.leaf l).evaluate source).term.name ((Arguments.leaf r).evaluate target).term.name) :
      CutLaw Ω (.leaf (change := change) l r) terminal source target
  | positive {A B : Context.{u}} {firstCode : Term A russellUniverse.{u}} {nextCode : Term B russellUniverse.{u}}
      {first : TypeForm (Decoded firstCode).total} {next : TypeForm (Decoded nextCode).total} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {domain : FamilyMap (Decoded firstCode).projection (Decoded nextCode).projection change}
      {tail : Transport first next domain.value} {terminal : LeafRelation Ω first next}
      {source : ArgumentOver (TypeForm.inductiveProduct firstCode first).formed.projection p}
      {target : ArgumentOver (TypeForm.inductiveProduct nextCode next).formed.projection q}
      (compares : ∀ (a : ArgumentOver (Decoded firstCode).projection p) (b : ArgumentOver (Decoded nextCode).projection q),
        a.term.name.thenMap domain.value = b.term.name →
          CutLaw Ω tail terminal (cut first.formed source a) (cut next.formed target b)) :
      CutLaw Ω (.positive domain tail) terminal source target
  | external {A B : Context.{u}} {firstDomain : Fibrant.{u+1,u} A} {nextDomain : Fibrant.{u+1,u} B}
      {first : TypeForm firstDomain.family.total} {next : TypeForm nextDomain.family.total} {change : Map A B}
      {p : Map Ω A} {q : Map Ω B} {domain : FamilyMap firstDomain.family.projection nextDomain.family.projection change}
      {tail : Transport first next domain.value} {terminal : LeafRelation Ω first next}
      {source : ArgumentOver (TypeForm.externalProduct firstDomain first).formed.projection p}
      {target : ArgumentOver (TypeForm.externalProduct nextDomain next).formed.projection q}
      (compares : ∀ (a : ArgumentOver firstDomain.family.projection p) (b : ArgumentOver nextDomain.family.projection q),
        a.term.name.thenMap domain.value = b.term.name →
          CutLaw Ω tail terminal (cut first.formed source a) (cut next.formed target b)) :
      CutLaw Ω (.external domain tail) terminal source target

theorem ArgumentCoherence.evaluate_cutLaw {Ω A B : Context.{u}} {first : TypeForm A} {next : TypeForm B}
    {change : Map A B} {p : Map Ω A} {q : Map Ω B} {transport : Transport first next change}
    {sourceArgs : Arguments Ω first p} {targetArgs : Arguments Ω next q}
    (matched : ArgumentCoherence Ω transport sourceArgs targetArgs)
    {terminal : LeafRelation Ω first next}
    {source : ArgumentOver first.formed.projection p} {target : ArgumentOver next.formed.projection q}
    (law : CutLaw Ω transport terminal source target) :
    terminal (sourceArgs.evaluate source).term.name (targetArgs.evaluate target).term.name := by
  induction matched with
  | @leaf _ _ left right _ _ _ l r pLeaf qLeaf _ =>
    cases law with
    | leaf actual =>
      cases l <;> cases r <;> cases pLeaf <;> cases qLeaf <;> exact actual
  | positive head tail induction =>
    cases law with
    | positive actual => exact induction (actual _ _ head)
  | external head tail induction =>
    cases law with
    | external actual => exact induction (actual _ _ head)

section Composition

private def transportOperand {Ω A B S T : Context.{u}} {projection : Map S A} {projection' : Map T B}
    {p : Map Ω A} {q : Map Ω B} {move : Map A B} (domain : FamilyMap projection projection' move)
    (named : p.thenMap move = q) (argument : ArgumentOver projection p) :
    ArgumentOver projection' q :=
  named ▸ argument.map domain

private theorem transportOperand_name {Ω A B S T : Context.{u}} {projection : Map S A} {projection' : Map T B}
    {p : Map Ω A} {q : Map Ω B} {move : Map A B} (domain : FamilyMap projection projection' move)
    (named : p.thenMap move = q) (argument : ArgumentOver projection p) :
    (transportOperand domain named argument).term.name = argument.term.name.thenMap domain.value := by
  cases named
  rfl

variable {Ω A B D : Context.{u}} {first : TypeForm A} {middle : TypeForm B} {last : TypeForm D}
  {move : Map A B} {after : Map B D} {p : Map Ω A} {q : Map Ω B} {r : Map Ω D}
  {left : Transport first middle move} {right : Transport middle last after}
  {firstRelation : LeafRelation Ω first middle} {nextRelation : LeafRelation Ω middle last}
  {lastRelation : LeafRelation Ω first last}
  {source : ArgumentOver first.formed.projection p}
  {shared : ArgumentOver middle.formed.projection q}
  {target : ArgumentOver last.formed.projection r}

/-- Compose the two local function comparisons using the transported source argument as
    the one actual middle argument. This works for both kinds of native binder. -/
theorem CutLaw.thenMap (one : CutLaw Ω left firstRelation source shared)
    (two : CutLaw Ω right nextRelation shared target) (parameters : p.thenMap move = q)
    (relation : ∀ a b c, firstRelation a b → nextRelation b c → lastRelation a c) :
    CutLaw Ω (left.thenTransport right) lastRelation source target := by
  induction one generalizing D with
  | @leaf _ _ _ _ _ _ _ l m _ _ _ firstLaw =>
    cases two with
    | @leaf _ _ _ _ _ _ _ other _ _ _ _ nextLaw =>
      cases m <;> cases other <;> exact .leaf (relation _ _ _ firstLaw nextLaw)
    | positive | external => cases m
  | @positive _ _ _ _ _ _ _ _ _ domain tail _ _ _ firstLaw induction =>
    cases two with
    | @positive _ _ _ _ _ _ _ _ _ nextDomain _ _ _ _ nextLaw =>
      refine .positive ?_
      intro initial final named
      let intermediate := transportOperand domain parameters initial
      have before := (transportOperand_name domain parameters initial).symm
      have after := (congrArg (fun name => name.thenMap nextDomain.value) before.symm).trans named
      exact induction initial intermediate before (nextLaw intermediate final after) before relation
    | @leaf _ _ _ _ _ _ _ impossible _ _ _ _ _ => cases impossible
  | @external _ _ _ _ _ _ _ _ _ domain tail _ _ _ firstLaw induction =>
    cases two with
    | @external _ _ _ _ _ _ _ _ _ nextDomain _ _ _ _ nextLaw =>
      refine .external ?_
      intro initial final named
      let intermediate := transportOperand domain parameters initial
      have before := (transportOperand_name domain parameters initial).symm
      have after := (congrArg (fun name => name.thenMap nextDomain.value) before.symm).trans named
      exact induction initial intermediate before (nextLaw intermediate final after) before relation
    | @leaf _ _ _ _ _ _ _ impossible _ _ _ _ _ => cases impossible

end Composition

section Identity

private theorem cut_names_eq {Ω A : Context.{u}} {domain : Fibrant.{u+1,u} A} {p q : Map Ω A}
    (body : Formed domain.family.total)
    {f : ArgumentOver (Formed.product domain body).projection p} {g : ArgumentOver (Formed.product domain body).projection q}
    {a : ArgumentOver domain.family.projection p} {b : ArgumentOver domain.family.projection q}
    (functions : f.term.name = g.term.name) (arguments : a.term.name = b.term.name) :
    (cut body f a).term.name = (cut body g b).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  have head := congrArg (fun name => name.apply point) functions
  have argument := congrArg (fun name => name.apply point) arguments
  cases body <;> exact DependentProduct.evaluate_eq head argument
    ((a.over point).trans (f.over point).symm) ((b.over point).trans (g.over point).symm)

theorem CutLaw.identity_names {Ω A : Context.{u}} (form : TypeForm A) {p q : Map Ω A}
    (source : ArgumentOver form.formed.projection p) (target : ArgumentOver form.formed.projection q)
    (same : source.term.name = target.term.name) :
    CutLaw Ω (Transport.id form) (fun first next => first = next) source target := by
  induction form with
  | universeType => exact .leaf same
  | decoded => exact .leaf same
  | codeIdentity => exact .leaf same
  | inductiveProduct _ body induction =>
    exact .positive fun a b named => induction (cut body.formed source a) (cut body.formed target b)
      (cut_names_eq body.formed same named)
  | externalProduct _ body induction =>
    exact .external fun a b named => induction (cut body.formed source a) (cut body.formed target b)
      (cut_names_eq body.formed same named)

theorem CutLaw.mapTerminal {Ω A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {move : Map A B}
    {p : Map Ω A} {q : Map Ω B} {transport : Transport first next move}
    {source : ArgumentOver first.formed.projection p} {target : ArgumentOver next.formed.projection q}
    {before after : LeafRelation Ω first next}
    (law : CutLaw Ω transport before source target)
    (reads : ∀ a b, before a b → after a b) : CutLaw Ω transport after source target := by
  induction law with
  | leaf actual => exact .leaf (reads _ _ actual)
  | positive _ induction => exact .positive fun a b named => induction a b named reads
  | external _ induction => exact .external fun a b named => induction a b named reads

end Identity

section NativeResult

variable {sourceHost targetHost : Host.{u}} {firstScope nextScope firstFrame nextFrame : Scope.{u}}
  {firstWritten nextWritten : RawType} {firstForm : TypeForm firstFrame.total} {nextForm : TypeForm nextFrame.total}
  {firstRecipe : Recipe sourceHost firstFrame firstWritten firstForm} {nextRecipe : Recipe targetHost nextFrame nextWritten nextForm}
  {move : Map firstFrame.total nextFrame.total}
  (source : CheckedCall (current := firstScope) firstRecipe) (target : CheckedCall (current := nextScope) nextRecipe)
  (transport : Transport firstForm nextForm move) {X : Context.{u}} {rank : Nat}
  (p : Map (Parameters X rank) firstScope.total) (q : Map (Parameters X rank) nextScope.total)
  (cube : ResultCube source target transport rank)

private def castName {Ω A B : Context.{u}} (same : A = B) (value : Map Ω A) : Map Ω B :=
  same ▸ value

private theorem castName_eq {Ω A B : Context.{u}} (same : A = B) {first : Map Ω A} {next : Map Ω B}
    (named : HEq first next) : castName same first = next := by
  cases same
  exact eq_of_heq named

/-- Use the actual terminal result cube on the semantic names reached by the local cut laws. -/
def resultRelation : LeafRelation (Parameters X rank) firstForm nextForm := fun first next => ∀ {d} (point : (Parameters X rank).At d),
  cube.value.apply ((castName (CheckedCall.resultCarrier source.spine) first).apply point, point.2) =
    (castName (CheckedCall.resultCarrier target.spine) next).apply point

/-- Paired checker-selected argument tapes and the local comparison of the original functions
    imply the whole-result preservation of the actual saturated call. -/
theorem resultPreserves_of_cutLaw
    (args : ArgumentCoherence (Parameters X rank) transport (source.arguments p) (target.arguments q))
    (law : CutLaw (Parameters X rank) transport (resultRelation source target transport cube)
      (source.functionAt p) (target.functionAt q)) :
    ResultPreserves source target transport p q cube := by
  have left := castName_eq (CheckedCall.resultCarrier source.spine) (source.evaluation_sample p)
  have right := castName_eq (CheckedCall.resultCarrier target.spine) (target.evaluation_sample q)
  intro d point
  have actual := args.evaluate_cutLaw law point
  refine (congrArg (fun name => cube.value.apply (name.apply point, point.2)) left).symm.trans ?_
  exact actual.trans (congrArg (fun name => name.apply point) right)

end NativeResult

section CheckedIdentities

variable {host : Host.{u}} {current frame : Scope.{u}} {written : RawType}
  {formed : TypeForm frame.total} {recipe : Recipe host frame written formed}
  (call : CheckedCall (current := current) recipe) (rank : Nat)

def identityResultCube : ResultCube call call (Transport.id formed) rank where
  value := SignatureAlgebraMapCubes.forget call.spine.terminal.formed.formed.total rank
  over point := (congrArg (fun map => map.apply (call.spine.terminal.formed.formed.projection.apply point.1))
    (terminalMap_id call)).symm

variable {X : Context.{u}} (sample : Map (Parameters X rank) current.total)

theorem identityCutLaw :
    CutLaw (Parameters X rank) (Transport.id formed) (resultRelation call call (Transport.id formed) (identityResultCube call rank))
      (call.functionAt sample) (call.functionAt sample) := by
  refine (CutLaw.identity_names formed (call.functionAt sample) (call.functionAt sample) rfl).mapTerminal ?_
  intro first next named d point
  exact congrArg (fun value => (castName (CheckedCall.resultCarrier call.spine) value).apply point) named

end CheckedIdentities

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls
