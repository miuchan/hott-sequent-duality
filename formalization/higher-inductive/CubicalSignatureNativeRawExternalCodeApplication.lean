import CubicalSignatureNativeRawCodeFrontend

namespace NatCubical.Glue.Sections.SignatureNativeRawExternalCodeApplication

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over apply apply_at weakenTerm externalArgument externalArgument_at)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeMeaningSubstitution (along along_endpoint)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativeRawCodeFrontend (Read CodeSlots elaborateWithMotions)

universe u

noncomputable section

/-- The actual native function read at a retained external product
    whose terminal formed type is the universe. -/
structure Producer (host : Host.{u}) (scope : Scope.{u}) (written : RawTerm) where
  origin : Context.{u}
  change : Map scope.total origin
  domain : Fibrant.{u+1,u} origin
  value : Term scope.total (TypeForm.externalProduct domain .universeType).formed.total
  over : Over (TypeForm.externalProduct domain .universeType).formed.projection change value
  checked : RawTerm.elaborate host scope written = some (.bound ⟨origin, .externalProduct domain .universeType, change⟩ value over)

def readProducer (host : Host.{u}) (scope : Scope.{u}) (written : RawTerm) : Option (Producer host scope written) :=
  (RawTerm.elaborate host scope written).attach.bind fun found =>
    match found with
    | ⟨.bound ⟨origin, .externalProduct domain .universeType, change⟩ value over, checked⟩ =>
      some ⟨origin, change, domain, value, over, checked⟩
    | _ => none

theorem readProducer_replays {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm} (producer : Producer host scope function) :
    readProducer host scope function = some producer := by
  rcases producer with ⟨origin, change, domain, value, over, checked⟩
  rw [readProducer, Option.attach_eq_some _ ⟨_, checked⟩]
  rfl

/-- The actual selected external token and its equality test in the
    scope of the checked native function. -/
structure Selection (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) (token : Nat) where
  producer : Producer host scope function
  external : Fibrant.{u+1,u} scope.base
  argument : Argument external
  selected : host.external.term scope.base token = some ⟨external, argument⟩
  aligns : external.reindex scope.parameters = producer.domain.reindex producer.change

def readSelection (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) (token : Nat) :
    Option (Selection host scope function token) := by
  classical
  exact (readProducer host scope function).bind fun producer =>
    (host.external.term scope.base token).attach.bind fun picked =>
      if aligns : picked.val.1.reindex scope.parameters = producer.domain.reindex producer.change then
        some ⟨producer, picked.val.1, picked.val.2, picked.property, aligns⟩
      else none

theorem readSelection_replays {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm} {token : Nat}
    (read : Selection host scope function token) : readSelection host scope function token = some read := by
  rcases read with ⟨producer, external, argument, selected, aligns⟩
  unfold readSelection
  rw [readProducer_replays producer, Option.bind_some, Option.attach_eq_some _ ⟨⟨external, argument⟩, selected⟩]
  simp only [Option.bind_some, dite_eq_left aligns]

namespace Selection

variable {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm} {token : Nat}
  (read : Selection host scope function token)

private def universeName {A : Context.{u}} : Map (TypeForm.universeType (Γ := A)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private abbrev current := read.external.reindex scope.parameters
private abbrev fromOrigin := read.producer.domain.reindex read.producer.change
private abbrev prior := (current read).family.projection
private abbrev atDomain := (readSame read.aligns.symm).thenMap (read.producer.domain.family.reindexFamilyMap read.producer.change).value

private theorem retag_over {C : Context.{u}} {F G : Fibrant.{u+1,u} C} (same : F = G) :
    (readSame same).thenMap F.family.projection = G.family.projection := by
  cases same
  rfl

private theorem atDomain_over : Over read.producer.domain.family.projection
    ((prior read).thenMap read.producer.change) (Term.named (atDomain read)) := by
  intro d point
  exact ((read.producer.domain.family.reindexFamilyMap read.producer.change).over ((readSame read.aligns.symm).apply point)).trans
    (congrArg read.producer.change.apply (congrArg (fun map => map.apply point) (retag_over read.aligns.symm)))

/-- Evaluate the actual native function at the generic argument in
    the written external binder selected by the host. -/
def genericCode : Term (scope.underExternal read.external).total russellUniverse.{u} :=
  (apply ((prior read).thenMap read.producer.change)
    (TypeForm.universeType (Γ := read.producer.domain.family.total)).formed
    (weakenTerm (prior read) read.producer.value) (fun point => read.producer.over ((prior read).apply point))
    (Term.named (atDomain read)) (atDomain_over read)).follow universeName

private abbrev supplied : Argument (read.producer.domain.reindex read.producer.change) :=
  read.aligns ▸ ExternalTheory.pullArgument scope.parameters read.argument

private abbrev argumentAtOrigin :=
  externalArgument read.producer.change read.producer.domain (supplied read)

private theorem cast_argument_name {C : Context.{u}} {F G : Fibrant.{u+1,u} C} (same : F = G) (value : Argument F) :
    (show Argument G from same ▸ value).term.name = value.term.name.thenMap (readSame same.symm) := by
  cases same
  rfl

private theorem argument_name :
    (argumentAtOrigin read).name = (ExternalTheory.pullArgument scope.parameters read.argument).term.name.thenMap (atDomain read) :=
  congrArg (fun map => map.thenMap (read.producer.domain.family.reindexFamilyMap read.producer.change).value)
    (cast_argument_name read.aligns (ExternalTheory.pullArgument scope.parameters read.argument))

/-- The actual terminal code after the host-selected large external cut. -/
def code : Term scope.total russellUniverse.{u} :=
  (apply read.producer.change (TypeForm.universeType (Γ := read.producer.domain.family.total)).formed
    read.producer.value read.producer.over (argumentAtOrigin read)
    (externalArgument_at read.producer.change read.producer.domain (supplied read))).follow universeName

theorem checked : RawTerm.code host scope (.externalApply function token) = some read.code := by
  let result := Value.applyAt read.producer.change .universeType read.producer.value read.producer.over (argumentAtOrigin read)
    (externalArgument_at read.producer.change read.producer.domain (supplied read))
  have cut := (host.largeApply_iff scope read.producer.change read.producer.domain .universeType
    read.producer.value read.producer.over token result).mpr
      ⟨read.external, read.argument, read.aligns, read.selected, rfl⟩
  have raw : RawTerm.elaborate host scope (.externalApply function token) = some result := by
    rw [RawTerm.elaborate, read.producer.checked]
    exact cut
  exact Option.bind_eq_some_iff.mpr ⟨result, raw, rfl⟩

/-- The selected external cut specializes the full generic Russell name
    along the actual pulled lexical argument. -/
theorem specializes :
    read.code.name = (ExternalTheory.pullArgument scope.parameters read.argument).term.name.thenMap read.genericCode.name := by
  apply Map.equal_of_apply_eq
  intro d point
  let actual := ExternalTheory.pullArgument scope.parameters read.argument
  have fn := (congrArg read.producer.value.name.apply (actual.over point)).symm
  have arg := congrArg (fun map => map.apply point) (argument_name read)
  exact congrArg (universeName (A := read.producer.domain.family.total)).apply
    (DependentProduct.evaluate_eq fn arg
      ((externalArgument_at read.producer.change read.producer.domain (supplied read) point).trans (read.producer.over point).symm)
      ((atDomain_over read (actual.term.name.apply point)).trans (read.producer.over ((prior read).apply (actual.term.name.apply point))).symm))

section Meaning

variable {B : Context.{u}} {P : Prefix B} {site : Site P.paths scope} {bodySource : RawTerm}
  (body : Read host (site.externalBinder read.external) bodySource)
  (named : body.tree.evaluate.code.name = read.genericCode.name)

private abbrev selectedSub := Substitution.external site read.argument

include named in
private theorem name_eq : read.code.name = (selectedSub (site := site) read).lexical.thenMap body.tree.evaluate.code.name :=
  read.specializes.trans (congrArg (selectedSub (site := site) read).lexical.thenMap named.symm)

include named in
/-- A rechecked external generic body yields the actual raw code
    application, with its inherited whole endpoint motion. -/
def interpret : Read host site (.externalApply function token) :=
  let sub := selectedSub (site := site) read
  let eq := name_eq read body named
  Read.known (along body.tree.evaluate sub read.checked eq)
    ((along_endpoint body.tree.evaluate sub read.checked eq).symm ▸
      reindexMotions body.tree.evaluate.endpoint sub.arity (body.tree.motions body.leaves))

end Meaning

end Selection

/-- The raw head, token and body are read at their actual external
    scopes; no already elaborated result is passed to this adapter. -/
def externalApplication {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
    {site : Site P.paths scope} (slots : CodeSlots host site) (function : RawTerm) (token : Nat) (body : RawTerm) :
    Option (Read host site (.externalApply function token)) := by
  classical
  exact (readSelection host scope function token).bind fun selected =>
    (elaborateWithMotions (slots.external selected.external) body).bind fun code =>
      if named : code.tree.evaluate.code.name = selected.genericCode.name then some (selected.interpret code named)
      else none

end
end NatCubical.Glue.Sections.SignatureNativeRawExternalCodeApplication
