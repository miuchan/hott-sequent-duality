import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedRecursiveCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompoundProductSuccessExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening CodeWitness)
open SignatureKaposiKovacsDisplayedLocalCompiler
  (OtherCodes Step Compiled noOtherCodes noCodeIdentities compileField rules evaluatedCode)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase DisplayedFields)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain arguments retain)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (ProductOrigin compile)
open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor Reading)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe ValueOver fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (externalNext)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace source_replays)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict entry _ := entry
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def naturals (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral (X : Context.{0}) (n : Nat) : Argument (naturals X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

abbrev Heads := ∀ X : Context.{0}, (code : Map X russellUniverse.{0}) → Option (ProductHead code)

variable (heads : Heads)

private def host : Host.{0} where
  external := ⟨fun X _ => some (naturals X), fun X n => some ⟨naturals X, numeral X n⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := heads

private abbrev initial := Scope.empty base
private abbrev starting : Map base initial.total := Map.identityMap _
private abbrev priorScope := initial.bind .universeType
private abbrev priorErase := fieldErase (universeDisplay initial starting)
private abbrev priorLocals := (Locals.empty (host := (host heads)) (over := starting)).bindUniverse
private abbrev originalA : CheckedCode (host heads) priorErase (.variable 0) := CheckedCode.ofUniverse starting
private abbrev outer := naturals priorScope.base
private abbrev parameterScope := priorScope.underExternal outer
private abbrev smallDomain := naturals parameterScope.base
private abbrev parameterErase := (retain priorScope outer priorErase).value
private abbrev leafErase := (retain parameterScope smallDomain parameterErase).value
private theorem outerType : (host heads).external.type priorScope.base 7 = some outer := rfl
private theorem smallType : (host heads).external.type parameterScope.base 8 = some smallDomain := rfl

private def outerA : CheckedCode (host heads) (scope := parameterScope) parameterErase (.variable 0) :=
  (originalA heads).weaken (ScopeWeakening.external priorScope outer) (arguments priorScope outer priorErase).family.projection
    (Map.equal_of_apply_eq (retain priorScope outer priorErase).over).symm

private def lowerA : CheckedCode (host heads) (scope := parameterScope.underExternal smallDomain) leafErase (.variable 0) :=
  (outerA heads).weaken (ScopeWeakening.external parameterScope smallDomain) (arguments parameterScope smallDomain parameterErase).family.projection
    (Map.equal_of_apply_eq (retain parameterScope smallDomain parameterErase).over).symm

private abbrev productSource : RawTerm := .infinitaryProduct 8 (.variable 0)
private def small : CheckedCode (host heads) (scope := parameterScope) parameterErase productSource :=
  compile parameterErase (smallType heads) (lowerA heads)

private abbrev written : RawType := .externalProduct 7 (.decode productSource)
private abbrev formed := TypeForm.externalProduct (sourceDomain priorScope outer) (.decoded (small heads).code)
private abbrev shape : Shape (host heads) priorScope written (formed heads) := .external (outerType heads) (.done (small heads).checked)
private abbrev coordinate := fieldValue (formed heads) priorErase
private abbrev actualParameter := (retain priorScope outer ((coordinate heads).prior.thenMap priorErase)).value
private abbrev actualProjection := (arguments priorScope outer ((coordinate heads).prior.thenMap priorErase)).family.projection.thenMap (coordinate heads).prior
private theorem actualSquare : ((actualProjection heads)).thenMap priorErase =
    (actualParameter heads).thenMap (ScopeWeakening.external priorScope outer).map :=
  (Map.equal_of_apply_eq (retain priorScope outer ((coordinate heads).prior.thenMap priorErase)).over).symm

private abbrev other : OtherCodes (host heads) := SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes
private abbrev fieldLocals := (priorLocals heads).weaken (ScopeWeakening.external priorScope outer) (actualProjection heads) (actualSquare heads)
private def fieldA : CheckedCode (host heads) (scope := parameterScope) (actualParameter heads) (.variable 0) :=
  (originalA heads).weaken (ScopeWeakening.external priorScope outer) (actualProjection heads) (actualSquare heads)

private theorem fieldA_reads : (fieldLocals heads) 0 = some (fieldA heads) := by
  have found := (priorLocals heads).weaken_lookup (ScopeWeakening.external priorScope outer) (actualProjection heads) (actualSquare heads) 0
  have chosen : (priorLocals heads) 0 = some (originalA heads) := rfl
  rw [chosen] at found
  exact found

private abbrev actualLeafErase := (retain parameterScope smallDomain (actualParameter heads)).value
private def fieldLeaf : CheckedCode (host heads) (scope := parameterScope.underExternal smallDomain) (actualLeafErase heads) (.variable 0) :=
  (fieldA heads).weaken (ScopeWeakening.external parameterScope smallDomain)
    (arguments parameterScope smallDomain (actualParameter heads)).family.projection
    (Map.equal_of_apply_eq (retain parameterScope smallDomain (actualParameter heads)).over).symm

private theorem fieldLeaf_reads : ProductOrigin.bodyAt (other heads) (fieldLocals heads) smallDomain (.variable 0) = some (fieldLeaf heads) :=
  ProductOrigin.body_variable (other heads) (fieldLocals heads) smallDomain 0 (fieldA_reads heads)

private def actualSmall : CheckedCode (host heads) (scope := parameterScope) (actualParameter heads) productSource :=
  compile (actualParameter heads) (smallType heads) (fieldLeaf heads)

private theorem actualSmall_reads : (other heads) (fieldLocals heads) productSource = some (actualSmall heads) := by
  change SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes (fieldLocals heads) productSource = _
  rw [SignatureKaposiKovacsDisplayedRecursiveCodes.product_exact noOtherCodes (fieldLocals heads) (smallType heads)]
  have body := (fieldLeaf_reads heads)
  change SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes
    (SignatureKaposiKovacsDisplayedRecursiveCodes.enter smallDomain (fieldLocals heads)) (.variable 0) = some (fieldLeaf heads) at body
  rw [body]
  rfl

private theorem sameCode : (actualSmall heads).code = (small heads).code := Option.some.inj ((actualSmall heads).checked.symm.trans (small heads).checked)

private def witness : CodeWitness ((actualParameter heads).thenMap (small heads).code.name) :=
  (sameCode heads) ▸ (actualSmall heads).witness

private def plan : Plan (shape heads) (coordinate heads) :=
  .external (.done (witness heads))

private theorem leafChosen : evaluatedCode (other heads) (fieldLocals heads) (small heads).checked = some (witness heads) := by
  unfold evaluatedCode SignatureKaposiKovacsDisplayedLocalCompiler.selectCode
  change ((other heads) (fieldLocals heads) productSource).map _ = _
  rw [(actualSmall_reads heads)]
  rfl

private theorem planRead : Plan.read (other heads) noCodeIdentities (shape heads) (priorLocals heads) (coordinate heads) = some (plan heads) := by
  change ((evaluatedCode (other heads) (fieldLocals heads) (small heads).checked).map
    (fun witness => Plan.done (value := externalNext (coordinate heads)) witness)).map Plan.external = _
  rw [(leafChosen heads)]
  rfl

private def step : Step (host := (host heads)) (formed heads) priorErase :=
  ⟨(plan heads).family, (priorLocals heads).bind (plan heads).family none⟩

private theorem fieldAccepted : compileField (other heads) noCodeIdentities (priorLocals heads) (Recipe.ofDerives (shape heads).recipe.derives) = some (step heads) := by
  have exactRecipe : Recipe.ofDerives (shape heads).recipe.derives = (shape heads).recipe := eq_of_heq (Recipe.source_unique _ _)
  rw [exactRecipe]
  have compiled := Plan.read_exact (other heads) noCodeIdentities (shape heads) (priorLocals heads) (coordinate heads)
  rw [(planRead heads), Option.map_some] at compiled
  unfold compileField
  change ((rules (other heads) noCodeIdentities).display (shape heads).recipe (priorLocals heads) (coordinate heads)).map
    (fun family => ⟨family, (priorLocals heads).bind family none⟩) = some (step heads)
  rw [← compiled]
  rfl

private abbrev finalScope := priorScope.bind (formed heads)
private abbrev finalErase := fieldErase (step heads).family

private def reference : FieldSuffix (other heads) noCodeIdentities (finalScope heads) _ (finalErase heads) :=
  ⟨⟨priorScope, _, priorErase, (priorLocals heads), written, (formed heads), (shape heads).recipe.derives, (step heads), (fieldAccepted heads)⟩,
    [], .empty (finalScope heads), .empty (finalErase heads), rfl, rfl, HEq.rfl⟩

abbrev programSource : List RawType := [.typeUniverse, written]

private def fields : Fields (host heads) initial programSource :=
  .extend .universeType (.typeUniverse initial) (.extend (formed heads) (shape heads).recipe.derives (.empty (finalScope heads)))

private def program : Compiled (fields heads) starting :=
  ⟨.extend (universeDisplay initial starting) (.extend (step heads).family (.empty (finalErase heads))), (step heads).locals⟩

private def trace : Trace (other heads) noCodeIdentities (Locals.empty (host := (host heads)) (over := starting)) (program heads) :=
  .extend ⟨universeDisplay initial starting, (priorLocals heads)⟩
    ((Recipe.universeType (host := (host heads)) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl)
    (.extend (step heads) (fieldAccepted heads) (.empty (step heads).locals))

/-- Both written declarations pass the native and displayed compiler. -/
theorem program_reads : SignatureKaposiKovacsDisplayedLocalCompiler.compile (other heads) noCodeIdentities
      (Locals.empty (host := (host heads)) (over := starting)) programSource = some ⟨(fields heads), (program heads)⟩ := by
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.compile
  rw [source_replays (fields heads), Option.bind_eq_bind, Option.bind_some, (trace heads).replays]
  rfl

private theorem reference_selected : (trace heads).locate ⟨1, by decide⟩ = (reference heads) := rfl

private def origin : ProductOrigin (host heads) :=
  ⟨parameterScope, _, (actualParameter heads), 8, .variable 0, smallDomain, (smallType heads), (fieldLeaf heads)⟩

private theorem rebox {source : RawTerm} (selected : CheckedCode (host heads) (actualParameter heads) source)
    {code : Term parameterScope.total russellUniverse.{0}} (same : selected.code = code)
    (checked : RawTerm.code (host heads) parameterScope source = some code) :
    (⟨code, checked, same ▸ selected.witness⟩ : CheckedCode (host heads) (actualParameter heads) source) = selected := by
  cases same
  cases selected
  rfl

/-- An accepted large external declaration supplies the exact original small product at its terminal leaf. -/
theorem accepted_compound_origin :
    ProductOrigin.ofCompoundFieldSuffix (other heads) noCodeIdentities ((trace heads).locate ⟨1, by decide⟩) = some (origin heads) := by
  rw [(reference_selected heads)]
  change ProductOrigin.ofCompoundFieldSuffix (other heads) noCodeIdentities (reference heads) = some (origin heads)
  let selected : ProductOrigin.AcceptedPlan (other heads) noCodeIdentities (reference heads) := ⟨(shape heads), (plan heads), rfl⟩
  have normalized : Shape.ofRecipe (Recipe.ofDerives (reference heads).field.source) = some (shape heads) := by
    have same : Recipe.ofDerives (reference heads).field.source = (shape heads).recipe := eq_of_heq (Recipe.source_unique _ _)
    rw [same]
    exact (shape heads).of_recipe
  have read := ProductOrigin.AcceptedPlan.read_replays (other heads) noCodeIdentities (reference heads) selected normalized (planRead heads)
  rw [ProductOrigin.ofCompoundFieldSuffix_replays (other heads) noCodeIdentities (reference heads) read]
  change ProductOrigin.ofTerminal (other heads) (fieldLocals heads) ⟨(small heads).code, (small heads).checked, (witness heads)⟩ = some (origin heads)
  have packed : (⟨(small heads).code, (small heads).checked, (witness heads)⟩ : CheckedCode (host heads) (actualParameter heads) productSource) = (actualSmall heads) :=
    (rebox heads) (actualSmall heads) (sameCode heads) (small heads).checked
  exact (congrArg (ProductOrigin.ofTerminal (other heads) (fieldLocals heads)) packed).trans
    (ProductOrigin.ofTerminal_replays (other heads) (fieldLocals heads) (smallType heads) (fieldLeaf_reads heads))

section Compound

open SignatureKaposiKovacsDisplayedDecodedSpine (rootCursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (MemberStage Stage parse)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (evaluateWith Readback)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureLargeApplication (Over)

private def root : Cursor (plan heads) (finalErase heads) (.variable 0) :=
  rootCursor (plan heads) (.empty (finalScope heads)) (.empty (finalErase heads))

private def outerInput : Input (host := (host heads)) (finalScope heads) ((sourceDomain priorScope outer).reindex (root heads).change) 4 :=
  ⟨outer, numeral priorScope.base 4, rfl, (outer.reindex_compose priorScope.parameters (root heads).change).symm⟩

abbrev compound : RawTerm := .externalApply (.variable 0) 4
private def afterOuter := (root heads).externalStep (outerInput heads)
private def actualReading : Reading (host heads) (finalErase heads) compound := (afterOuter heads).finish

private def staged : MemberStage (host heads) (finalErase heads) (.variable 0) := MemberStage.ofCursor (root heads)

private theorem outer_stage : (staged heads).external 4 = some (MemberStage.ofCursor (afterOuter heads)) := by
  change (Input.find (finalScope heads) (host heads) ((sourceDomain priorScope outer).reindex (root heads).change) 4).map
      (fun input => MemberStage.ofCursor ((root heads).externalStep input)) = _
  rw [Input.find_exact (finalScope heads) (outerInput heads)]
  rfl

private def reader : Reader (host heads) (scope := (finalScope heads)) (finalErase heads) where
  environment := ⟨(step heads).locals, fun _ => none⟩
  roots
    | 0 => some (.decoded (staged heads))
    | _ => none
  members := fun _ => none
  paths := fun _ => none
  productOrigins
    | 0 => ProductOrigin.ofCompoundFieldSuffix (other heads) noCodeIdentities ((trace heads).locate ⟨1, by decide⟩)
    | _ => none

/-- The actual first application computes a native bound member in the terminal product of the large field. -/
theorem compound_operand_reads (depth : Nat) : readMember depth (reader heads) compound = some (actualReading heads) := by
  have stagedResult : (Stage.decoded (staged heads)).external 4 = some (.decoded (MemberStage.ofCursor (afterOuter heads))) := by
    simp only [Stage.external, (outer_stage heads), Option.map_some]
  cases depth <;>
    (simp only [readMember, evaluate, evaluateWith]
     change ((((Stage.decoded (staged heads)).external 4).bind (fun checked => some (Readback.stage checked))).orElse
       (fun _ => none)).bind Readback.asMember = _
     rw [stagedResult]
     rfl)

/-- The default application dispatch uses the actual original product found at the accepted compound root. -/
theorem compound_routes_origin (token : Nat) :
    (reader heads).readInfinitaryApplication (actualReading heads) token = (origin heads).readApplication (actualReading heads) token := by
  have compoundHead : ∀ slot, compound ≠ .variable slot := fun _ same => RawTerm.noConfusion same
  rw [(reader heads).readInfinitaryApplication_compound (actualReading heads) token compoundHead]
  exact ProductOrigin.readCompoundApplication_replays (reader heads).productOrigins (actualReading heads) token
    (slot := 0) (steps := [.external 4]) rfl (accepted_compound_origin heads)

private theorem terminalInput {source : RawTerm} {code : Term parameterScope.total russellUniverse.{0}}
    (oldCode : code = (origin heads).code.code) {Q : Context.{0}} (value : ValueOver (.decoded code) (actualParameter heads) Q)
    (witness : CodeWitness ((actualParameter heads).thenMap code.name)) (oldWitness : oldCode ▸ witness = (origin heads).code.witness)
    (change : Map (finalScope heads).total parameterScope.total)
    (term : Term (finalScope heads).total (Russell.decodeFibrant code.name).family.total)
    (atChange : Over (Russell.decodeFibrant code.name).family.projection change term)
    (checked : RawTerm.elaborate (host heads) (finalScope heads) source = some (.bound ⟨parameterScope.total, .decoded code, change⟩ term atChange))
    (selected : Map (step heads).family.total (Domain.ofValue value witness).family.total)
    (reads : selected.thenMap ((Domain.ofValue value witness).family.projection.thenMap value.value) = (finalErase heads).thenMap term.name) :
    ∃ input : ProductOrigin.Input (origin heads) (finalErase heads) source,
      input.reading =
        (⟨parameterScope.total, code, change, term, atChange, .bound checked, _, (actualParameter heads), Q,
          Domain.ofValue value witness, selected, reads⟩ : Reading (host heads) (finalErase heads) source) := by
  subst code
  change witness = (origin heads).code.witness at oldWitness
  subst witness
  let input : ProductOrigin.Input (origin heads) (finalErase heads) source := ⟨change, term, atChange, checked, Q, value, selected, reads⟩
  exact ⟨input, rfl⟩

private theorem transport_roundtrip {before after : Term parameterScope.total russellUniverse.{0}} (same : before = after)
    (predicate : CodeWitness ((actualParameter heads).thenMap before.name)) :
    (same.symm ▸ (same ▸ predicate : CodeWitness ((actualParameter heads).thenMap after.name))) = predicate := by
  cases same
  rfl

/-- The actual compound operand passes the original code and predicate checks at the reached leaf. -/
private theorem compound_input : ∃ input : ProductOrigin.Input (origin heads) (finalErase heads) compound,
    input.reading = actualReading heads := by
  have oldWitness : ((sameCode heads).symm ▸ (witness heads) : CodeWitness ((actualParameter heads).thenMap (actualSmall heads).code.name)) = (actualSmall heads).witness :=
    (transport_roundtrip heads) (sameCode heads) (actualSmall heads).witness
  exact (terminalInput heads) (sameCode heads).symm (externalNext (coordinate heads)) (witness heads) oldWitness (afterOuter heads).change (afterOuter heads).term
    (afterOuter heads).atChange (afterOuter heads).sourceRead (afterOuter heads).displayed (afterOuter heads).reads


private def originalInput : ProductOrigin.Input (origin heads) (finalErase heads) compound :=
  Classical.choose (compound_input heads)

private theorem originalInput_reads : (originalInput heads).reading = actualReading heads :=
  Classical.choose_spec (compound_input heads)

end Compound

namespace Native

open SignatureKaposiKovacsSyntax (ExternalTheory)
open SignatureKaposiKovacsDisplayedUniverse (genericCode)
open SignatureSurface (MemberAt)
open BoundSides (CubeSub)

private def noHeads : Heads := fun _ _ => none

private def product : Product parameterScope.total :=
  SignatureKaposiKovacsDisplayedExternal.smallProduct (lowerA noHeads).code

private theorem compiled_product (heads : Heads) :
    SignatureKaposiKovacsDisplayedExternal.smallProduct (fieldLeaf heads).code = product := by
  have native : RawTerm.code (host heads) (parameterScope.underExternal smallDomain) (.variable 0) =
      RawTerm.code (host noHeads) (parameterScope.underExternal smallDomain) (.variable 0) := rfl
  have body := Option.some.inj ((fieldLeaf heads).checked.symm.trans (native.trans (lowerA noHeads).checked))
  exact congrArg (SignatureKaposiKovacsDisplayedExternal.smallProduct (scope := parameterScope) (domain := smallDomain)) body

private theorem original_body_name : product.body.name =
    (product.domain.family.projection.thenMap (sourceDomain priorScope outer).family.projection).thenMap
      (genericCode initial).name := by
  have first := (Classical.choose_spec ((ScopeWeakening.external priorScope outer).variable_code (originalA noHeads).checked)).2
  have next := (Classical.choose_spec ((ScopeWeakening.external parameterScope smallDomain).variable_code (outerA noHeads).checked)).2
  exact next.trans (congrArg product.domain.family.projection.thenMap first)

private abbrev Key := (X : Context.{0}) × Map X russellUniverse.{0}
private abbrev key : Key := ⟨parameterScope.total, product.form.name⟩

/-- The host registry recognizes the actual original native product declaration. -/
def resolveHeads : Heads := fun X code => by
  classical
  exact if same : key = ⟨X, code⟩ then
    some (cast (congrArg (fun key : Key => ProductHead key.2) same) ⟨product, rfl⟩)
  else none

private theorem exactHead {code : Map parameterScope.total russellUniverse.{0}} (same : product.form.name = code) :
    resolveHeads parameterScope.total code = some ⟨product, same⟩ := by
  subst code
  unfold resolveHeads
  rw [dite_eq_left rfl]
  rfl

private def emptyDisplayed : Displayed.{0,0} (representable 0) where
  fibre := fun _ => Empty
  restrict value _ := nomatch value
  identity value := nomatch value
  compose value _ _ := nomatch value
  congruent value _ _ _ := nomatch value

private def emptyCode : RussellCode.{0} 0 where
  family := emptyDisplayed
  kan := {
    compose := fun box _ => nomatch box.cap.2
    atUpper := fun box _ => nomatch box.cap.2
    natural := fun box _ _ => nomatch box.cap.2
    full := fun box _ _ => nomatch box.cap.2 }

private def emptyPoint : parameterScope.total.At 0 := ⟨⟨⟨()⟩, emptyCode⟩, (0 : Nat)⟩

private theorem noMemberAtEmpty : ¬ Nonempty ((Russell.decodeFibrant product.form.name).family.fibre emptyPoint) := by
  rintro ⟨member⟩
  let typed : (SmallDisplayedProducts.fibrant product.domain product.codomain).family.fibre emptyPoint :=
    cast (congrArg (fun family => family.family.fibre emptyPoint) product.form_decodes) member
  let argument := SignatureKaposiKovacsDisplayedExternal.sourceArgument parameterScope smallDomain (numeral _ 0)
  let picked := argument.term.name.apply emptyPoint
  have named : product.domain.family.projection.apply picked = parameterScope.total.restrict emptyPoint CubeSub.identity :=
    (argument.over emptyPoint).trans (parameterScope.total.identity emptyPoint).symm
  let retained := typed.encode.apply CubeSub.identity picked named
  have fixed : retained.1 = picked := typed.encode.atArgument CubeSub.identity picked named
  have codeEmpty : product.body.name.apply picked = emptyCode :=
    (congrArg (fun map => map.apply picked) original_body_name).trans
      (congrArg (fun point => (genericCode initial).name.apply ((sourceDomain priorScope outer).family.projection.apply point))
        (argument.over emptyPoint))
  have empty : product.body.name.apply retained.1 = emptyCode :=
    (congrArg product.body.name.apply fixed).trans codeEmpty
  exact Empty.elim (cast (congrArg (fun code : RussellCode.{0} 0 => code.family.fibre (genericCube 0)) empty) retained.2)

private abbrev inhabited (key : Key) : Prop := ∀ point : key.1.At 0, Nonempty ((Russell.decodeFibrant key.2).family.fibre point)

private theorem key_has_members {X : Context.{0}} {code : Map X russellUniverse.{0}} (member : MemberAt code) : inhabited ⟨X, code⟩ := by
  intro point
  exact ⟨cast (congrArg (Russell.decodeFibrant code).family.fibre (member.atParameter point)) (member.term.name.apply point).2⟩

private abbrev original := origin resolveHeads
private abbrev function := originalInput resolveHeads
private abbrev current := finalScope resolveHeads
private abbrev erase := finalErase resolveHeads
private abbrev declaredProduct : Product parameterScope.total :=
  SignatureKaposiKovacsDisplayedExternal.smallProduct original.body.code

private theorem missing_current : resolveHeads current.total function.reading.ordinaryCode = none := by
  have unequal : key ≠ ⟨current.total, function.reading.ordinaryCode⟩ := by
    intro same
    exact noMemberAtEmpty ((same.symm ▸ key_has_members function.reading.ordinaryMember : inhabited key) emptyPoint)
  unfold resolveHeads
  exact dite_eq_right unequal

private theorem matching_product {X : Context.{0}} {code : Map X russellUniverse.{0}}
    (first next : ProductHead code) (same : first.product = next.product) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem declaredHead : resolveHeads parameterScope.total original.code.code.name = some ⟨declaredProduct, rfl⟩ := by
  have native := congrArg (fun product : Product parameterScope.total => product.form.name) (compiled_product resolveHeads).symm
  exact (exactHead native).trans (congrArg some (matching_product _ _ (compiled_product resolveHeads).symm))

private theorem naturals_reindex {X Y : Context.{0}} (change : Map Y X) :
    (naturals X).reindex change = naturals Y := PresheafNat.fibrantNat.reindex_compose _ _

private theorem native_domain : (naturals current.base).reindex current.parameters = declaredProduct.domain.reindex function.change :=
  (naturals_reindex current.parameters).trans
    ((congrArg (fun domain => domain.reindex function.change) (naturals_reindex parameterScope.parameters)).trans
      (naturals_reindex function.change)).symm

private def actualArgument : Argument (declaredProduct.domain.reindex function.change) :=
  native_domain ▸ ExternalTheory.pullArgument current.parameters (numeral current.base 6)

private abbrev nativeCode := actualArgument.term.name.thenMap (declaredProduct.reindex function.change).body.name
private def nativeResult : MemberAt nativeCode := declaredProduct.applyAlong function.change function.reading.ordinaryMember actualArgument

private theorem current_declines : (host resolveHeads).smallApply current function.reading.lexical 6 = none := by
  unfold Host.smallApply
  have argument : (host resolveHeads).external.term current.base 6 = some ⟨naturals current.base, numeral current.base 6⟩ := rfl
  simp only [Option.bind_eq_bind, argument, Option.bind_some, function.reading.erases]
  have missing : (host resolveHeads).smallProduct current.total function.reading.ordinaryCode = none := missing_current
  rw [missing]
  rfl

private theorem origin_reads : (host resolveHeads).smallApplyAtOrigin current function.reading.lexical 6 =
    some (.core (.member nativeCode nativeResult)) := by
  change (host resolveHeads).smallApplyAtOrigin current
    (.bound ⟨parameterScope.total, .decoded original.code.code, function.change⟩ function.term function.atChange) 6 = _
  apply ((host resolveHeads).smallApplyAtOrigin_iff current original.code.code function.change function.term function.atChange 6 _).mpr
  exact ⟨naturals current.base, numeral current.base 6, ⟨declaredProduct, rfl⟩, native_domain, rfl, declaredHead, rfl⟩

abbrev applicationSource : RawTerm := .infinitaryApply compound 6

/-- The raw compound application returns the actual original-head native cut. -/
theorem native_application : RawTerm.elaborate (host resolveHeads) current applicationSource = some (.core (.member nativeCode nativeResult)) :=
  RawTerm.infinitary_apply_of_origin (host resolveHeads) current function.reading.checked current_declines origin_reads

private def chosen : Argument original.domain := numeral parameterScope.base 6

private theorem castArgument_fibre {X : Context.{0}} {before after : Fibrant.{1,0} X}
    (same : before = after) (argument : Argument before) {d : Nat} (point : X.At d) :
    HEq (((same ▸ argument : Argument after).term.name.apply point).2) (argument.term.name.apply point).2 := by
  cases same
  rfl

private theorem projected_argument : declaredProduct.originalArgument function.change actualArgument =
    function.change.thenMap (SignatureKaposiKovacsDisplayedExternal.sourceArgument parameterScope smallDomain chosen).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Sigma.ext
  · exact (((declaredProduct.domain.family.reindexFamilyMap function.change).over (actualArgument.term.name.apply point)).trans
      (congrArg function.change.apply (actualArgument.over point))).trans
      ((SignatureKaposiKovacsDisplayedExternal.sourceArgument parameterScope smallDomain chosen).over (function.change.apply point)).symm
  · have transported := castArgument_fibre native_domain (ExternalTheory.pullArgument current.parameters (numeral current.base 6)) point
    exact transported.trans (by rfl)

private theorem literal_argument :
    (function.bodyParameter chosen).thenMap (retain original.scope original.domain original.over).value =
      erase.thenMap (declaredProduct.originalArgument function.change actualArgument) :=
  (function.argument_reads chosen).trans (congrArg erase.thenMap projected_argument.symm)

private theorem literal_code : function.resultName chosen = erase.thenMap nativeCode :=
  congrArg (fun map => map.thenMap original.body.code.name) literal_argument

private theorem literal_value : function.bodyValue chosen = (function.resultDomain chosen nativeResult literal_code).universal :=
  SignatureKaposiKovacsDisplayedInfinitaryCodes.retained_native_universal original.over original.domain original.body.code original.body.witness
    function.value function.displayed chosen erase function.change function.reading.ordinaryMember actualArgument literal_argument
    function.function_reads

/-- The result is the actual displayed body at the original argument and native cut value. -/
def displayedResult : Reading (host resolveHeads) erase applicationSource :=
  function.result chosen nativeResult literal_code native_application literal_value

/-- The default scoped evaluator accepts the nested application and returns the actual retained result. -/
theorem default_application (depth : Nat) : readMember depth (reader resolveHeads) applicationSource = some displayedResult := by
  apply readMember_infinitaryApply (reader resolveHeads) depth (compound_operand_reads resolveHeads depth)
  rw [compound_routes_origin resolveHeads 6, ← originalInput_reads resolveHeads]
  apply ProductOrigin.readApplication_replays function
  exact function.readApplication_replays chosen rfl nativeResult native_application literal_code literal_value

theorem default_application_native :
    RawTerm.elaborate (host resolveHeads) current applicationSource = some displayedResult.lexical := displayedResult.checked

/-- The final native member reads the inherited code A at the actual terminal substitution. -/
theorem default_application_returns_A : displayedResult.ordinaryCode =
    (function.change.thenMap (sourceDomain priorScope outer).family.projection).thenMap (genericCode initial).name := by
  let actual := declaredProduct.originalArgument function.change actualArgument
  have parameter : actual.thenMap declaredProduct.domain.family.projection = function.change := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((declaredProduct.domain.family.reindexFamilyMap function.change).over (actualArgument.term.name.apply point)).trans
      (congrArg function.change.apply (actualArgument.over point))
  have originalName : declaredProduct.body.name =
      (declaredProduct.domain.family.projection.thenMap (sourceDomain priorScope outer).family.projection).thenMap
        (genericCode initial).name := by
    have same : declaredProduct = product := compiled_product resolveHeads
    rw [same]
    exact original_body_name
  change nativeCode = _
  exact (congrArg actual.thenMap originalName).trans
    (congrArg (fun map => (map.thenMap (sourceDomain priorScope outer).family.projection).thenMap (genericCode initial).name) parameter)

/-- The final displayed member reads the original compiled body at that same cut. -/
theorem default_application_displayed : displayedResult.displayedCode =
    SignatureKaposiKovacsDisplayedInfinitaryCodes.applicationCode original.over original.domain original.body.code original.body.witness
      (SignatureKaposiKovacsDisplayedInfinitaryCodes.retainedFunction original.over original.domain original.body.code original.body.witness
        function.value function.displayed) chosen :=
  function.result_code chosen nativeResult literal_code native_application literal_value

end Native

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompoundProductSuccessExample
