import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedRecursiveCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompoundProductExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Argument)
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

private def host : Host.{0} where
  external := ⟨fun X _ => some (naturals X), fun X n => some ⟨naturals X, numeral X n⟩⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

private abbrev initial := Scope.empty base
private abbrev starting : Map base initial.total := Map.identityMap _
private abbrev priorScope := initial.bind .universeType
private abbrev priorErase := fieldErase (universeDisplay initial starting)
private abbrev priorLocals := (Locals.empty (host := host) (over := starting)).bindUniverse
private abbrev originalA : CheckedCode host priorErase (.variable 0) := CheckedCode.ofUniverse starting
private abbrev outer := naturals priorScope.base
private abbrev parameterScope := priorScope.underExternal outer
private abbrev smallDomain := naturals parameterScope.base
private abbrev parameterErase := (retain priorScope outer priorErase).value
private abbrev leafErase := (retain parameterScope smallDomain parameterErase).value
private theorem outerType : host.external.type priorScope.base 7 = some outer := rfl
private theorem smallType : host.external.type parameterScope.base 8 = some smallDomain := rfl

private def outerA : CheckedCode host (scope := parameterScope) parameterErase (.variable 0) :=
  originalA.weaken (ScopeWeakening.external priorScope outer) (arguments priorScope outer priorErase).family.projection
    (Map.equal_of_apply_eq (retain priorScope outer priorErase).over).symm

private def lowerA : CheckedCode host (scope := parameterScope.underExternal smallDomain) leafErase (.variable 0) :=
  outerA.weaken (ScopeWeakening.external parameterScope smallDomain) (arguments parameterScope smallDomain parameterErase).family.projection
    (Map.equal_of_apply_eq (retain parameterScope smallDomain parameterErase).over).symm

private abbrev productSource : RawTerm := .infinitaryProduct 8 (.variable 0)
private def small : CheckedCode host (scope := parameterScope) parameterErase productSource :=
  compile parameterErase smallType lowerA

private abbrev written : RawType := .externalProduct 7 (.decode productSource)
private abbrev formed := TypeForm.externalProduct (sourceDomain priorScope outer) (.decoded small.code)
private abbrev shape : Shape host priorScope written formed := .external outerType (.done small.checked)
private abbrev coordinate := fieldValue formed priorErase
private abbrev actualParameter := (retain priorScope outer (coordinate.prior.thenMap priorErase)).value
private abbrev actualProjection := (arguments priorScope outer (coordinate.prior.thenMap priorErase)).family.projection.thenMap coordinate.prior
private theorem actualSquare : (actualProjection).thenMap priorErase =
    actualParameter.thenMap (ScopeWeakening.external priorScope outer).map :=
  (Map.equal_of_apply_eq (retain priorScope outer (coordinate.prior.thenMap priorErase)).over).symm

private abbrev other : OtherCodes host := SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes
private abbrev fieldLocals := priorLocals.weaken (ScopeWeakening.external priorScope outer) actualProjection actualSquare
private def fieldA : CheckedCode host (scope := parameterScope) actualParameter (.variable 0) :=
  originalA.weaken (ScopeWeakening.external priorScope outer) actualProjection actualSquare

private theorem fieldA_reads : fieldLocals 0 = some fieldA := by
  have found := priorLocals.weaken_lookup (ScopeWeakening.external priorScope outer) actualProjection actualSquare 0
  have chosen : priorLocals 0 = some originalA := rfl
  rw [chosen] at found
  exact found

private abbrev actualLeafErase := (retain parameterScope smallDomain actualParameter).value
private def fieldLeaf : CheckedCode host (scope := parameterScope.underExternal smallDomain) actualLeafErase (.variable 0) :=
  fieldA.weaken (ScopeWeakening.external parameterScope smallDomain)
    (arguments parameterScope smallDomain actualParameter).family.projection
    (Map.equal_of_apply_eq (retain parameterScope smallDomain actualParameter).over).symm

private theorem fieldLeaf_reads : ProductOrigin.bodyAt other fieldLocals smallDomain (.variable 0) = some fieldLeaf :=
  ProductOrigin.body_variable other fieldLocals smallDomain 0 fieldA_reads

private def actualSmall : CheckedCode host (scope := parameterScope) actualParameter productSource :=
  compile actualParameter smallType fieldLeaf

private theorem actualSmall_reads : other fieldLocals productSource = some actualSmall := by
  change SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes fieldLocals productSource = _
  rw [SignatureKaposiKovacsDisplayedRecursiveCodes.product_exact noOtherCodes fieldLocals smallType]
  have body := fieldLeaf_reads
  change SignatureKaposiKovacsDisplayedRecursiveCodes.read noOtherCodes
    (SignatureKaposiKovacsDisplayedRecursiveCodes.enter smallDomain fieldLocals) (.variable 0) = some fieldLeaf at body
  rw [body]
  rfl

private theorem sameCode : actualSmall.code = small.code := Option.some.inj (actualSmall.checked.symm.trans small.checked)

private def witness : CodeWitness (actualParameter.thenMap small.code.name) :=
  sameCode ▸ actualSmall.witness

private def plan : Plan shape coordinate :=
  .external (.done witness)

private theorem leafChosen : evaluatedCode other fieldLocals small.checked = some witness := by
  unfold evaluatedCode SignatureKaposiKovacsDisplayedLocalCompiler.selectCode
  change (other fieldLocals productSource).map _ = _
  rw [actualSmall_reads]
  rfl

private theorem planRead : Plan.read other noCodeIdentities shape priorLocals coordinate = some plan := by
  change ((evaluatedCode other fieldLocals small.checked).map
    (fun witness => Plan.done (value := externalNext coordinate) witness)).map Plan.external = _
  rw [leafChosen]
  rfl

private def step : Step (host := host) formed priorErase :=
  ⟨plan.family, priorLocals.bind plan.family none⟩

private theorem fieldAccepted : compileField other noCodeIdentities priorLocals (Recipe.ofDerives shape.recipe.derives) = some step := by
  have exactRecipe : Recipe.ofDerives shape.recipe.derives = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
  rw [exactRecipe]
  have compiled := Plan.read_exact other noCodeIdentities shape priorLocals coordinate
  rw [planRead, Option.map_some] at compiled
  unfold compileField
  change ((rules other noCodeIdentities).display shape.recipe priorLocals coordinate).map
    (fun family => ⟨family, priorLocals.bind family none⟩) = some step
  rw [← compiled]
  rfl

private abbrev finalScope := priorScope.bind formed
private abbrev finalErase := fieldErase step.family

private def reference : FieldSuffix other noCodeIdentities finalScope _ finalErase :=
  ⟨⟨priorScope, _, priorErase, priorLocals, written, formed, shape.recipe.derives, step, fieldAccepted⟩,
    [], .empty finalScope, .empty finalErase, rfl, rfl, HEq.rfl⟩

abbrev programSource : List RawType := [.typeUniverse, written]

private def fields : Fields host initial programSource :=
  .extend .universeType (.typeUniverse initial) (.extend formed shape.recipe.derives (.empty finalScope))

private def program : Compiled fields starting :=
  ⟨.extend (universeDisplay initial starting) (.extend step.family (.empty finalErase)), step.locals⟩

private def trace : Trace other noCodeIdentities (Locals.empty (host := host) (over := starting)) program :=
  .extend ⟨universeDisplay initial starting, priorLocals⟩
    ((Recipe.universeType (host := host) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl)
    (.extend step fieldAccepted (.empty step.locals))

/-- Both written declarations pass the native and displayed compiler. -/
theorem program_reads : SignatureKaposiKovacsDisplayedLocalCompiler.compile other noCodeIdentities
      (Locals.empty (host := host) (over := starting)) programSource = some ⟨fields, program⟩ := by
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.compile
  rw [source_replays fields, Option.bind_eq_bind, Option.bind_some, trace.replays]
  rfl

private theorem reference_selected : trace.locate ⟨1, by decide⟩ = reference := rfl

private def origin : ProductOrigin host :=
  ⟨parameterScope, _, actualParameter, 8, .variable 0, smallDomain, smallType, fieldLeaf⟩

private theorem rebox {source : RawTerm} (selected : CheckedCode host actualParameter source)
    {code : Term parameterScope.total russellUniverse.{0}} (same : selected.code = code)
    (checked : RawTerm.code host parameterScope source = some code) :
    (⟨code, checked, same ▸ selected.witness⟩ : CheckedCode host actualParameter source) = selected := by
  cases same
  cases selected
  rfl

/-- An accepted large external declaration supplies the exact original small product at its terminal leaf. -/
theorem accepted_compound_origin :
    ProductOrigin.ofCompoundFieldSuffix other noCodeIdentities (trace.locate ⟨1, by decide⟩) = some origin := by
  rw [reference_selected]
  change ProductOrigin.ofCompoundFieldSuffix other noCodeIdentities reference = some origin
  let selected : ProductOrigin.AcceptedPlan other noCodeIdentities reference := ⟨shape, plan, rfl⟩
  have normalized : Shape.ofRecipe (Recipe.ofDerives reference.field.source) = some shape := by
    have same : Recipe.ofDerives reference.field.source = shape.recipe := eq_of_heq (Recipe.source_unique _ _)
    rw [same]
    exact shape.of_recipe
  have read := ProductOrigin.AcceptedPlan.read_replays other noCodeIdentities reference selected normalized planRead
  rw [ProductOrigin.ofCompoundFieldSuffix_replays other noCodeIdentities reference read]
  change ProductOrigin.ofTerminal other fieldLocals ⟨small.code, small.checked, witness⟩ = some origin
  have packed : (⟨small.code, small.checked, witness⟩ : CheckedCode host actualParameter productSource) = actualSmall :=
    rebox actualSmall sameCode small.checked
  exact (congrArg (ProductOrigin.ofTerminal other fieldLocals) packed).trans
    (ProductOrigin.ofTerminal_replays other fieldLocals smallType fieldLeaf_reads)

section Compound

open SignatureKaposiKovacsDisplayedDecodedSpine (rootCursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument (MemberStage Stage parse)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (evaluateWith Readback)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureLargeApplication (Over)

private def root : Cursor plan finalErase (.variable 0) :=
  rootCursor plan (.empty finalScope) (.empty finalErase)

private def outerInput : Input (host := host) finalScope ((sourceDomain priorScope outer).reindex root.change) 4 :=
  ⟨outer, numeral priorScope.base 4, rfl, (outer.reindex_compose priorScope.parameters root.change).symm⟩

abbrev compound : RawTerm := .externalApply (.variable 0) 4
private def afterOuter := root.externalStep outerInput
private def actualReading : Reading host finalErase compound := afterOuter.finish

private def staged : MemberStage host finalErase (.variable 0) := MemberStage.ofCursor root

private theorem outer_stage : staged.external 4 = some (MemberStage.ofCursor afterOuter) := by
  change (Input.find finalScope host ((sourceDomain priorScope outer).reindex root.change) 4).map
      (fun input => MemberStage.ofCursor (root.externalStep input)) = _
  rw [Input.find_exact finalScope outerInput]
  rfl

private def reader : Reader host (scope := finalScope) finalErase where
  environment := ⟨step.locals, fun _ => none⟩
  roots
    | 0 => some (.decoded staged)
    | _ => none
  members := fun _ => none
  paths := fun _ => none
  productOrigins
    | 0 => ProductOrigin.ofCompoundFieldSuffix other noCodeIdentities (trace.locate ⟨1, by decide⟩)
    | _ => none

/-- The actual first application computes a native bound member in the terminal product of the large field. -/
theorem compound_operand_reads (depth : Nat) : readMember depth reader compound = some actualReading := by
  have stagedResult : (Stage.decoded staged).external 4 = some (.decoded (MemberStage.ofCursor afterOuter)) := by
    simp only [Stage.external, outer_stage, Option.map_some]
  cases depth <;>
    (simp only [readMember, evaluate, evaluateWith]
     change ((((Stage.decoded staged).external 4).bind (fun checked => some (Readback.stage checked))).orElse
       (fun _ => none)).bind Readback.asMember = _
     rw [stagedResult]
     rfl)

/-- The default application dispatch uses the actual original product found at the accepted compound root. -/
theorem compound_routes_origin (token : Nat) :
    reader.readInfinitaryApplication actualReading token = origin.readApplication actualReading token := by
  have compoundHead : ∀ slot, compound ≠ .variable slot := fun _ same => RawTerm.noConfusion same
  rw [reader.readInfinitaryApplication_compound actualReading token compoundHead]
  exact ProductOrigin.readCompoundApplication_replays reader.productOrigins actualReading token
    (slot := 0) (steps := [.external 4]) rfl accepted_compound_origin

private theorem terminalInput {source : RawTerm} {code : Term parameterScope.total russellUniverse.{0}}
    (oldCode : code = origin.code.code) {Q : Context.{0}} (value : ValueOver (.decoded code) actualParameter Q)
    (witness : CodeWitness (actualParameter.thenMap code.name)) (oldWitness : oldCode ▸ witness = origin.code.witness)
    (change : Map finalScope.total parameterScope.total)
    (term : Term finalScope.total (Russell.decodeFibrant code.name).family.total)
    (atChange : Over (Russell.decodeFibrant code.name).family.projection change term)
    (checked : RawTerm.elaborate host finalScope source = some (.bound ⟨parameterScope.total, .decoded code, change⟩ term atChange))
    (selected : Map step.family.total (Domain.ofValue value witness).family.total)
    (reads : selected.thenMap ((Domain.ofValue value witness).family.projection.thenMap value.value) = finalErase.thenMap term.name) :
    (ProductOrigin.readInput origin
      (⟨parameterScope.total, code, change, term, atChange, .bound checked, _, actualParameter, Q,
        Domain.ofValue value witness, selected, reads⟩ : Reading host finalErase source)).isSome := by
  subst code
  change witness = origin.code.witness at oldWitness
  subst witness
  let input : ProductOrigin.Input origin finalErase source := ⟨change, term, atChange, checked, Q, value, selected, reads⟩
  exact Option.isSome_of_eq_some (ProductOrigin.readInput_replays origin input)

private theorem transport_roundtrip {before after : Term parameterScope.total russellUniverse.{0}} (same : before = after)
    (predicate : CodeWitness (actualParameter.thenMap before.name)) :
    (same.symm ▸ (same ▸ predicate : CodeWitness (actualParameter.thenMap after.name))) = predicate := by
  cases same
  rfl

/-- The actual compound operand passes the original code and predicate checks at the reached leaf. -/
theorem compound_input_reads : (ProductOrigin.readInput origin actualReading).isSome := by
  have oldWitness : (sameCode.symm ▸ witness : CodeWitness (actualParameter.thenMap actualSmall.code.name)) = actualSmall.witness :=
    transport_roundtrip sameCode actualSmall.witness
  exact terminalInput sameCode.symm (externalNext coordinate) witness oldWitness afterOuter.change afterOuter.term
    afterOuter.atChange afterOuter.sourceRead afterOuter.displayed afterOuter.reads

/-- The fixture supplies an accepted compound function. Native application requires an original product head. -/
theorem compound_cut_requires_head (token : Nat) :
    RawTerm.elaborate host finalScope (.infinitaryApply compound token) = none := by
  rw [RawTerm.elaborate, actualReading.checked]
  change host.smallApplyWithOrigin finalScope actualReading.lexical token = none
  apply (host.smallApplyWithOrigin_eq_none_iff finalScope actualReading.lexical token).mpr
  constructor
  · unfold Host.smallApply
    have external : host.external.term finalScope.base token = some ⟨naturals finalScope.base, numeral finalScope.base token⟩ := rfl
    simp only [Option.bind_eq_bind, external, Option.bind_some, actualReading.erases]
    rfl
  · exact host.smallApplyAtOrigin_no_head finalScope small.code afterOuter.change afterOuter.term afterOuter.atChange token rfl

/-- The default reader declines at the actual native cut when the product head is unavailable. -/
theorem compound_default_cut_declines (depth token : Nat) :
    readMember depth reader (.infinitaryApply compound token) = none := by
  cases readMember depth reader (.infinitaryApply compound token) with
  | none => rfl
  | some result => cases result.checked.symm.trans (compound_cut_requires_head token)

end Compound

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.CompoundProductExample
