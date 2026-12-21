import CubicalSignatureFormedValueReplay

namespace NatCubical.Glue.Sections.SignatureMovingExternalApplicationReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureExternalProducts (Argument Host)
open SignatureLargeApplication (Over weakenTerm externalArgument externalArgument_at)
open SignatureFormationProductReplay (Cartesian)
open SignatureFormationRecheck (FormationChart)
open SignatureFormedValueReplay (BoundChart ValueChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {Γ Δ X Y : Context.{u}}

section ProductCut

variable (change : Map Δ Γ) {base : Map Y X}
  {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
  (domains : Cartesian base (.small oldDomain) (.small newDomain))
  {oldBody : TypeForm oldDomain.family.total} {newBody : TypeForm newDomain.family.total}
  (body : FormationChart domains.map.value oldBody newBody)
  (prior : Map Γ X) (later : Map Δ Y)

set_option hygiene false in
local notation "OldProduct" => Formed.product oldDomain oldBody.formed
set_option hygiene false in
local notation "NewProduct" => Formed.product newDomain newBody.formed

variable (oldFunction : Term Γ (OldProduct).total) (newFunction : Term Δ (NewProduct).total)
  (oldWithin : Over (OldProduct).projection prior oldFunction) (newWithin : Over (NewProduct).projection later newFunction)
  (oldArgument : Term Γ oldDomain.family.total) (newArgument : Term Δ newDomain.family.total)
  (oldAt : Over oldDomain.family.projection prior oldArgument) (newAt : Over newDomain.family.projection later newArgument)
  (parameters : later.thenMap base = change.thenMap prior)
  (functionName : newFunction.name.thenMap (domains.product body.cartesian).map.value = change.thenMap oldFunction.name)
  (argumentName : newArgument.name.thenMap domains.map.value = change.thenMap oldArgument.name)

private theorem same_cut_parameter {first next : Map Δ X} (same : first = next)
    (fn : Term Δ (OldProduct).total) (arg : Term Δ oldDomain.family.total)
    (oldFn : Over (OldProduct).projection first fn) (nextFn : Over (OldProduct).projection next fn)
    (oldArg : Over oldDomain.family.projection first arg) (nextArg : Over oldDomain.family.projection next arg) :
    (SignatureLargeApplication.apply first oldBody.formed fn oldFn arg oldArg).name =
      (SignatureLargeApplication.apply next oldBody.formed fn nextFn arg nextArg).name := by
  cases same
  rfl

include domains body parameters functionName argumentName in
/-- A Cartesian product cut preserves the result at its actual
    dependent body, even when the two checked historical types use
    different contexts or written formations. -/
theorem applyAt_chart :
    BoundChart change (Value.applyAt prior oldBody oldFunction oldWithin oldArgument oldAt)
      (Value.applyAt later newBody newFunction newWithin newArgument newAt) := by
  let pulledFunction := weakenTerm change oldFunction
  let pulledArgument := weakenTerm change oldArgument
  have functionOver : Over (OldProduct).projection (change.thenMap prior) pulledFunction :=
    fun point => oldWithin (change.apply point)
  have argumentOver : Over oldDomain.family.projection (change.thenMap prior) pulledArgument :=
    fun point => oldAt (change.apply point)
  have cut := domains.cut body.cartesian later pulledFunction newFunction
    (parameters.symm ▸ functionOver) newWithin pulledArgument newArgument (parameters.symm ▸ argumentOver) newAt
    functionName argumentName
  have retagged := same_cut_parameter parameters pulledFunction pulledArgument
    (parameters.symm ▸ functionOver) functionOver (parameters.symm ▸ argumentOver) argumentOver
  have weakens := SignatureLargeApplication.apply_weaken prior oldBody.formed
    oldFunction oldWithin oldArgument oldAt change
  exact .along
    (firstAt := SignatureLargeApplication.apply_at prior oldBody.formed oldFunction oldWithin oldArgument oldAt)
    (shiftedAt := SignatureLargeApplication.apply_at later newBody.formed newFunction newWithin newArgument newAt)
    body argumentName (cut.trans (retagged.trans weakens))

end ProductCut

section RepresentedArgument

variable (change : Map Δ Γ) {base : Map Y X}
  {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
  (domains : Cartesian base (.small oldDomain) (.small newDomain))
  (prior : Map Γ X) (later : Map Δ Y)
  (parameters : later.thenMap base = change.thenMap prior)
  (argument : Argument (oldDomain.reindex prior))

private def argumentSquare :
    FamilyMap (newDomain.reindex later).family.projection oldDomain.family.projection (later.thenMap base) :=
  (newDomain.family.reindexFamilyMap later).thenFamily domains.map

private def argumentLift : (argumentSquare domains later).Lift :=
  (newDomain.family.reindexLift later).thenLift domains.lift

private abbrev oldName := change.thenMap (externalArgument prior oldDomain argument).name

include parameters in
private theorem oldName_over {degree : Nat} (point : Δ.At degree) :
    oldDomain.family.projection.apply ((oldName change prior argument).apply point) = (later.thenMap base).apply point :=
  (externalArgument_at prior oldDomain argument (change.apply point)).trans
    (congrArg (fun map : Map Δ X => map.apply point) parameters).symm

private def pulledAt {degree : Nat} (point : Δ.At degree) : (newDomain.reindex later).family.total.At degree :=
  (argumentLift domains later).lift point ((oldName change prior argument).apply point)
    (oldName_over change prior later parameters argument point)

private theorem pulledAt_base {degree : Nat} (point : Δ.At degree) :
    (newDomain.reindex later).family.projection.apply (pulledAt change domains prior later parameters argument point) =
      point :=
  (argumentLift domains later).lift_parameter point _ (oldName_over change prior later parameters argument point)

private theorem pulledAt_value {degree : Nat} (point : Δ.At degree) :
    (argumentSquare domains later).value.apply (pulledAt change domains prior later parameters argument point) =
      (oldName change prior argument).apply point :=
  (argumentLift domains later).lift_value point _ (oldName_over change prior later parameters argument point)

/-- Transport a selected external argument through the actual
    historical domain lift and into the new reindexed domain. -/
def pullArgument : Argument (newDomain.reindex later) where
  term := Term.named {
    apply := pulledAt change domains prior later parameters argument
    natural := fun point sub => by
      apply (argumentLift domains later).ext
      · exact (((newDomain.reindex later).family.projection.natural _ sub).symm.trans
          (congrArg (fun p => Δ.restrict p sub) (pulledAt_base change domains prior later parameters argument point))).trans
            (pulledAt_base change domains prior later parameters argument (Δ.restrict point sub)).symm
      · exact (((argumentSquare domains later).value.natural _ sub).symm.trans
          (congrArg (fun a => oldDomain.family.total.restrict a sub)
            (pulledAt_value change domains prior later parameters argument point))).trans
              (((oldName change prior argument).natural point sub).trans
                (pulledAt_value change domains prior later parameters argument (Δ.restrict point sub)).symm) }
  over := pulledAt_base change domains prior later parameters argument

/-- The transported argument reads the original selected section on
    every cube of the new current context. -/
theorem pullArgument_named :
    (externalArgument later newDomain (pullArgument change domains prior later parameters argument)).name.thenMap domains.map.value =
      change.thenMap (externalArgument prior oldDomain argument).name := by
  apply Map.equal_of_apply_eq
  intro degree point
  exact pulledAt_value change domains prior later parameters argument point

end RepresentedArgument

section ArgumentReader

variable (change : Map Δ Γ) (oldHost newHost : Host.{u})

/-- Compatibility of the external token reader at an actual pair of
    historical domains. A successful old token supplies a checked
    new argument projecting to the weakened old argument. -/
def ArgumentReplay : Prop :=
  ∀ {X Y : Context.{u}} {base : Map Y X}
    {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
    (domains : Cartesian base (.small oldDomain) (.small newDomain))
    {prior : Map Γ X} {later : Map Δ Y}, later.thenMap base = change.thenMap prior →
    ∀ {token : Nat} {old : Argument (oldDomain.reindex prior)},
      oldHost.argument Γ (oldDomain.reindex prior) token = some old →
      ∃ next : Argument (newDomain.reindex later),
        newHost.argument Δ (newDomain.reindex later) token = some next ∧
        (externalArgument later newDomain next).name.thenMap domains.map.value =
          change.thenMap (externalArgument prior oldDomain old).name

/-- A represented host that returns the canonical Cartesian section
    on the same token supplies the whole argument comparison. -/
theorem ArgumentReplay.ofCartesianReads
    (reads : ∀ {X Y : Context.{u}} {base : Map Y X}
      {oldDomain : Fibrant.{u+1,u} X} {newDomain : Fibrant.{u+1,u} Y}
      (domains : Cartesian base (.small oldDomain) (.small newDomain))
      {prior : Map Γ X} {later : Map Δ Y} (parameters : later.thenMap base = change.thenMap prior)
      {token : Nat} {old : Argument (oldDomain.reindex prior)},
      oldHost.argument Γ (oldDomain.reindex prior) token = some old →
      newHost.argument Δ (newDomain.reindex later) token =
        some (pullArgument change domains prior later parameters old)) :
    ArgumentReplay change oldHost newHost := by
  intro X Y base oldDomain newDomain domains prior later parameters token old found
  exact ⟨pullArgument change domains prior later parameters old, reads domains parameters found,
    pullArgument_named change domains prior later parameters old⟩

variable (replays : ArgumentReplay change oldHost newHost)

include replays in
/-- Recheck an actual accepted external large application. Its target
    body chart comes from the selected historical product. -/
theorem externalLargeApply_replay {old : Value Γ} {shifted : Value Δ}
    (charts : ValueChart change old shifted) (token : Nat) :
    ReadAgrees (ValueChart change) (Value.externalLargeApply oldHost old token)
      (Value.externalLargeApply newHost shifted token) := by
  intro result found
  cases charts with
  | core observed => cases found
  | bound historical =>
    cases historical with
    | @along X Y oldForm newForm prior later base first next firstAt nextAt formation parameters named =>
      cases formation with
      | @externalProduct _ _ _ oldDomain newDomain oldBody newBody domains body =>
        obtain ⟨argument, oldRead, rfl⟩ :=
          (Value.externalLargeApply_product_iff oldHost prior oldDomain oldBody first firstAt token result).mp found
        obtain ⟨supplied, newRead, names⟩ := replays domains parameters oldRead
        let firstArg := externalArgument prior oldDomain argument
        let nextArg := externalArgument later newDomain supplied
        let firstFits : Over oldDomain.family.projection prior firstArg := externalArgument_at prior oldDomain argument
        let nextFits : Over newDomain.family.projection later nextArg := externalArgument_at later newDomain supplied
        let computed := Value.applyAt later newBody next nextAt nextArg nextFits
        refine ⟨computed, ?_, .bound ?_⟩
        · exact (Value.externalLargeApply_product_iff newHost later newDomain newBody next nextAt token computed).mpr
            ⟨supplied, newRead, rfl⟩
        · exact applyAt_chart change domains body prior later first next firstAt nextAt
            firstArg nextArg firstFits nextFits parameters named names
      | «universe» | decoded | codeIdentity | inductiveProduct =>
        cases found

end ArgumentReader

end

end NatCubical.Glue.Sections.SignatureMovingExternalApplicationReplay
