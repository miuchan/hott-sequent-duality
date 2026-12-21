import CubicalSignatureNativePrefixProductBinderSections
import CubicalSignatureNativePrefixTables
import CubicalSignatureNativePrefixExactExpressions
import CubicalSignatureNativePrefixExternalEndpointMotions

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalProductShapes

open BoundSides (CubeSub)
open NatCubical.DependentVectors (pathArgument)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (pullback left right lift)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixProductBinderSections (curryMap openArgument curry_beta)
open SignatureNativePrefixTables (tabulate tabulateParameter readSlot readSlot_coordinate)
open SignatureNativeArityMotionTables (Tables parameter mapTables motionTables)
open SignatureNativePrefixExactExpressions (Generated)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths constant)

universe u x y

noncomputable section

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section MapTables

variable (q : Map Q K) {S R : Shape P} (source : Morphism S (external P Q))
  (target : Morphism R (external P Q)) (move : Morphism S R)
  (same : move.thenMap target = source)

include same in
private theorem tabulation_over (X : C.Obj) :
    (move.map X).thenMap (target.map X) = source.map X :=
  congrArg (fun arrow : Morphism S (external P Q) => arrow.map X) same

/-- Strict transport of a table applies the original value map to each
    generalized entry, retaining its original fixed-profile slot. -/
def mapTabulated : Morphism (tabulate q source) (tabulate q target) where
  map X := mapTables q (move.map X) (tabulation_over source target move same X)
  natural f := Map.equal_of_apply_eq fun point => Sigma.ext rfl
    (heq_of_eq (DependentProduct.Section.ext fun sub slot fits =>
      congrArg (fun map => map.apply (point.2.apply sub slot fits)) (move.natural f)))
  preserves {_ Y} f := Map.equal_of_apply_eq fun point => Sigma.ext rfl
    (heq_of_eq (DependentProduct.Section.ext fun sub slot fits => by
      let old := point.2.apply (CubeSub.weaken.thenDo sub) slot
        (fits.trans (K.compose point.1 CubeSub.weaken sub))
      let time := pathArgument (sub 0)
      have moved : (R.motion f).apply ((move.map (P f).apex).apply old) =
          (move.map Y).apply ((S.motion f).apply old) :=
        congrArg (fun map : Map (S.space (P f).apex) (paths (R.space Y)) => map.apply old) (move.preserves f)
      exact (congrArg (fun value => (R.space Y).restrict value time) moved).trans
        ((move.map Y).natural ((S.motion f).apply old) time)))

theorem mapTabulated_parameter : (mapTabulated q source target move same).thenMap (tabulateParameter q target) =
    tabulateParameter q source :=
  Morphism.ext (funext fun _ => rfl)

end MapTables

section Opened

variable (q : Map Q K) {S R : Shape P} (profile : Morphism S (external P K))

abbrev opened := pullback profile (externalMap (P := P) q)
abbrev openedBase := left profile (externalMap (P := P) q)
abbrev openedSlot := right profile (externalMap (P := P) q)

variable (target : Morphism R (external P Q)) (body : Morphism (opened q profile) R)
  (reads : body.thenMap target = openedSlot q profile)

include reads in
private theorem body_over (X : C.Obj) :
    (body.map X).thenMap (target.map X) = q.pullbackForget (profile.map X) :=
  congrArg (fun map : Morphism (opened q profile) (external P Q) => map.map X) reads

private abbrev opened_at (X : C.Obj) :=
  curryMap q (target.map X) (profile.map X) (body.map X) (body_over q profile target body reads X)

private theorem splitClock {d e : Nat} (probe : CubeSub (d+1) e) :
    (CubeSub.weaken.thenDo probe).lift.thenDo (pathArgument (probe 0)) = probe :=
  SignatureNativePrefixExternalEndpointArguments.probe_decompose probe

/-- The original strict opened-body map determines a strict section of
    its table. Its entire path uses the same argument at each exterior
    substitution and the actual written clock term. -/
def abstractTable : Morphism S (tabulate q target) where
  map := opened_at q profile target body reads
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    have atBase := congrArg (fun map => map.apply point) (profile.natural f)
    refine Sigma.ext atBase (DependentProduct.Section.dependent_ext atBase ?_)
    intro e sub slot before after
    let old : ((opened q profile).space X).At e :=
      ⟨((S.space X).restrict point sub, slot), before.trans ((profile.map X).natural point sub)⟩
    have reduced : ((opened q profile).change f).apply old =
        (⟨((S.space Y).restrict ((S.change f).apply point) sub, slot),
          after.trans ((profile.map Y).natural ((S.change f).apply point) sub)⟩ :
          ((opened q profile).space Y).At e) :=
      Subtype.ext (Prod.ext (((S.change f).natural point sub).symm) rfl)
    exact (congrArg (fun map => map.apply old) (body.natural f)).trans
      (congrArg (body.map Y).apply reduced)
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let moved := (S.motion f).apply point
    have atBase : (profile.map Y).apply moved = K.restrict ((profile.map (P f).apex).apply point) CubeSub.weaken :=
      congrArg (fun map => map.apply point) (profile.preserves f).symm
    refine Sigma.ext atBase.symm (DependentProduct.Section.dependent_ext atBase.symm ?_)
    intro e sub slot after before
    let exterior : CubeSub d e := CubeSub.weaken.thenDo sub
    let moment := pathArgument (sub 0)
    let old : ((opened q profile).space (P f).apex).At e :=
      ⟨((S.space (P f).apex).restrict point exterior, slot), (after.trans
        (K.compose ((profile.map (P f).apex).apply point) CubeSub.weaken sub)).trans
          ((profile.map (P f).apex).natural point exterior)⟩
    let exposed : ((opened q profile).space Y).At e :=
      ⟨((S.space Y).restrict moved sub, slot), before.trans ((profile.map Y).natural moved sub)⟩
    have first :
        (S.space Y).restrict ((S.motion f).apply ((S.space (P f).apex).restrict point exterior)) moment =
          (S.space Y).restrict moved sub :=
      (congrArg (fun value => (S.space Y).restrict value moment) ((S.motion f).natural point exterior)).symm.trans
        (((S.space Y).compose moved exterior.lift moment).trans
          (congrArg ((S.space Y).restrict moved) (splitClock sub)))
    have next : Q.restrict (Q.restrict slot CubeSub.weaken) moment = slot :=
      (Q.compose slot CubeSub.weaken moment).trans (Q.identity slot)
    have movedArg : ((opened q profile).space Y).restrict (((opened q profile).motion f).apply old) moment = exposed :=
      Subtype.ext (Prod.ext first next)
    have movedBody : (R.motion f).apply ((body.map (P f).apex).apply old) =
        (body.map Y).apply (((opened q profile).motion f).apply old) :=
      congrArg (fun map : Map ((opened q profile).space (P f).apex) (paths (R.space Y)) => map.apply old)
        (body.preserves f)
    exact (congrArg (fun value => (R.space Y).restrict value moment) movedBody).trans
      (((body.map Y).natural (((opened q profile).motion f).apply old) moment).trans
        (congrArg (body.map Y).apply movedArg))

theorem abstractTable_parameter :
    (abstractTable q profile target body reads).thenMap (tabulateParameter q target) = profile :=
  Morphism.ext (funext fun _ => rfl)

private theorem slot_fit (X : C.Obj) :
    ((openedSlot q profile).map X).thenMap q =
      (((openedBase q profile).thenMap (abstractTable q profile target body reads)).map X).thenMap (parameter q) :=
  Map.equal_of_apply_eq fun point => point.property

/-- Evaluation at the original slot recovers the actual strict body,
    including its complete motion. -/
theorem abstractTable_beta :
    readSlot q target ((openedBase q profile).thenMap (abstractTable q profile target body reads))
      (openedSlot q profile) (slot_fit q profile target body reads) = body := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact (curry_beta q (target.map X) (profile.map X) (body.map X) (body_over q profile target body reads X)
    ((openedBase q profile).map X) ((openedSlot q profile).map X) (slot_fit q profile target body reads X) point).trans
    (congrArg (body.map X).apply (Subtype.ext rfl))

end Opened
section Product

variable (q : Map Q K) {S E : Shape P} (profile : Morphism S (external P K))
  (over : Morphism E (opened q profile))

abbrev coordinate := over.thenMap (openedSlot q profile)

private theorem id_over :
    (Morphism.id (opened q profile)).thenMap (openedSlot q profile) = openedSlot q profile :=
  Morphism.ext (funext fun _ => rfl)

abbrev expected := abstractTable q profile (openedSlot q profile) (Morphism.id _) (id_over q profile)

abbrev observations := mapTabulated q (coordinate q profile over) (openedSlot q profile) over rfl

/-- Keep exactly those dependent tables which project to the opened
    argument at every generalized slot of the actual external profile. -/
def product : Shape P := pullback (expected q profile) (observations q profile over)

def productBase : Morphism (product q profile over) S := left (expected q profile) (observations q profile over)

def productTable : Morphism (product q profile over) (tabulate q (coordinate q profile over)) :=
  right (expected q profile) (observations q profile over)

abbrev productProfile := (productBase q profile over).thenMap profile

/-- The product is a generated arity built from the original body and
    original caller, with no new exact pullback hypothesis. -/
def productGenerated (caller : Generated P S) (body : Generated P E) : Generated P (product q profile over) :=
  .compatible (expected q profile) (observations q profile over) caller
    (.table q (coordinate q profile over) body)
    (.table q (openedSlot q profile) (.compatible profile (externalMap q) caller (.fixed Q) (.fixed K)))

private theorem table_over (X : C.Obj) :
    ((productTable q profile over).map X).thenMap (parameter q) = (productProfile q profile over).map X :=
  Map.equal_of_apply_eq fun point => congrArg Sigma.fst point.property

private theorem pulledFits (X : C.Obj) :
    ((openedSlot q (productProfile q profile over)).map X).thenMap q =
      (((openedBase q (productProfile q profile over)).thenMap (productTable q profile over)).map X).thenMap
        (parameter q) :=
  Map.equal_of_apply_eq fun point =>
    point.property.trans (congrArg (fun map => map.apply point.val.1) (table_over q profile over X)).symm

/-- Read the actual opened caller argument of a table over the extended
    site. This strict map keeps its external slot and previous caller. -/
def openedCaller : Morphism (opened q (productProfile q profile over)) (opened q profile) :=
  lift profile (externalMap q) (((openedBase q (productProfile q profile over)).thenMap (productBase q profile over)))
    (openedSlot q (productProfile q profile over))
    (fun X => (SignatureNativePrefixArityLimits.square (productProfile q profile over) (externalMap q) X))

/-- At the fresh product's generic argument, evaluate its actual table
    entry, with the entire body motion. -/
def applyProduct : Morphism (opened q (productProfile q profile over)) E :=
  readSlot q (coordinate q profile over)
    ((openedBase q (productProfile q profile over)).thenMap (productTable q profile over))
    (openedSlot q (productProfile q profile over)) (pulledFits q profile over)

theorem applyProduct_over :
    (applyProduct q profile over).thenMap over = openedCaller q profile over := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let table := point.val.1.val.2
  let before := point.val.1.val.1
  let slot := point.val.2
  have fits : q.apply slot = table.1 :=
    congrArg (fun map => map.apply point) (pulledFits q profile over X)
  have fibre : q.apply slot = (profile.map X).apply before := point.property
  have compares : ((observations q profile over).map X).apply table =
      ((expected q profile).map X).apply before := point.val.1.property
  exact (SignatureNativeArityMotionTables.mapTables_evaluate q (over.map X) rfl table slot fits).symm.trans
    ((DependentProduct.evaluate_eq compares rfl fits fibre).trans
      ((curry_beta q ((openedSlot q profile).map X) (profile.map X) (Map.identityMap _)
        (body_over q profile (openedSlot q profile) (Morphism.id _) (id_over q profile) X)
        ((openedBase q (productProfile q profile over)).map X |>.thenMap ((productBase q profile over).map X))
        ((openedSlot q (productProfile q profile over)).map X)
        (Map.equal_of_apply_eq fun entry => entry.property) point).trans (Subtype.ext rfl)))

variable (body : Morphism (opened q profile) E)
  (sectionAt : body.thenMap over = Morphism.id (opened q profile))

include sectionAt in
private theorem chosenSlots : body.thenMap (coordinate q profile over) = openedSlot q profile :=
  congrArg (fun (map : Morphism (opened q profile) (opened q profile)) => map.thenMap (openedSlot q profile)) sectionAt

private abbrev named := abstractTable q profile (coordinate q profile over) body (chosenSlots q profile over body sectionAt)

private theorem names_expected (X : C.Obj) :
    (Map.identityMap (S.space X)).thenMap ((expected q profile).map X) =
      ((named q profile over body sectionAt).map X).thenMap ((observations q profile over).map X) :=
  Map.equal_of_apply_eq fun point => Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun sub slot fits =>
    (congrArg (fun move : Morphism (opened q profile) (opened q profile) =>
      (move.map X).apply ⟨((S.space X).restrict point sub, slot), fits.trans ((profile.map X).natural point sub)⟩)
      sectionAt).symm))

/-- A supplied strict opened section curries to an actual strict model
    morphism, retaining its whole path and all generalized arguments. -/
def abstractProduct : Morphism S (product q profile over) :=
  lift (expected q profile) (observations q profile over) (Morphism.id S)
    (named q profile over body sectionAt) (names_expected q profile over body sectionAt)

theorem abstractProduct_base :
    (abstractProduct q profile over body sectionAt).thenMap (productBase q profile over) = Morphism.id S :=
  Morphism.ext (funext fun _ => rfl)

private def liftChosen :
    Morphism (opened q profile) (opened q (productProfile q profile over)) :=
  lift (productProfile q profile over) (externalMap q)
    ((openedBase q profile).thenMap (abstractProduct q profile over body sectionAt)) (openedSlot q profile)
    (fun X => SignatureNativePrefixArityLimits.square profile (externalMap q) X)

/-- Evaluation of the chosen strict product section is the supplied
    original dependent body, as a morphism of the actual prefix. -/
theorem abstractProduct_beta :
    (liftChosen q profile over body sectionAt).thenMap (applyProduct q profile over) = body := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact (curry_beta q ((coordinate q profile over).map X) (profile.map X) (body.map X)
    (body_over q profile (coordinate q profile over) body (chosenSlots q profile over body sectionAt) X)
    ((openedBase q profile).map X) ((openedSlot q profile).map X)
    (Map.equal_of_apply_eq fun entry => entry.property) point).trans (congrArg (body.map X).apply (Subtype.ext rfl))

end Product
section Lexical

open SignatureKaposiKovacsSyntax (Scope Host RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativePrefixProductBinderSections (bindExternal external_checked checked_head)

variable {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  {E : Shape P} (over : Morphism E (site.externalBinder domain).input)
  (generated : Generated P E)

private abbrev q := domain.family.projection
private abbrev parameters := productProfile (q domain) site.parameter over

/-- The universal external product table is a real generated arity at
    the original lexical parameters before binding its selected value. -/
def baseSite : Site P scope where
  input := product (q domain) site.parameter over
  generated := productGenerated (q domain) site.parameter over site.generated generated
  parameter := parameters site domain over
  chart X := ((productBase (q domain) site.parameter over).map X).thenMap (site.chart X)
  over X := congrArg ((productBase (q domain) site.parameter over).map X).thenMap (site.over X)

private theorem opened_chart (X : C.Obj) :
    ((openedCaller (q domain) site.parameter over).map X).thenMap ((site.externalBinder domain).chart X) =
      (((baseSite site domain over generated).externalBinder domain).chart X) := by
  let arity := (baseSite site domain over generated).externalBinder domain
  let prior := site.externalBinder domain
  let left := (openedCaller (q domain) site.parameter over).map X
  apply Map.equal_of_apply_eq
  intro d point
  apply (domain.family.reindexLift scope.parameters).ext
  · have reads := congrArg (fun map => map.apply (left.apply point)) (site.external_chart_old domain X)
    have other := congrArg (fun map => map.apply point) ((baseSite site domain over generated).external_chart_old domain X)
    exact reads.trans other.symm
  · have reads := congrArg (fun map => map.apply (left.apply point)) (prior.over X)
    have other := congrArg (fun map => map.apply point) (arity.over X)
    exact reads.trans other.symm

variable (body : TypeForm (scope.underExternal domain).total)
  (payload : ∀ X, Map (E.space X) body.formed.total)
  (reads : ∀ X, (payload X).thenMap body.formed.projection =
    (over.map X).thenMap ((site.externalBinder domain).chart X))

include reads in
/-- The universal application is read in the exact checked codomain
    fibre. Its parameter is the chart in the genuinely opened site. -/
def bodyGraph (X : C.Obj) :
    Graph body (((baseSite site domain over generated).externalBinder domain).chart X) where
  value := ((applyProduct (q domain) site.parameter over).map X).thenMap (payload X)
  over :=
    (congrArg ((applyProduct (q domain) site.parameter over).map X).thenMap (reads X)).trans
      ((congrArg (fun map : Morphism _ _ => (map.map X).thenMap ((site.externalBinder domain).chart X))
        (applyProduct_over (q domain) site.parameter over)).trans (opened_chart site domain over generated X))

/-- Bind the entire external product over its universal admissible
    tables, keeping the literal Scope.bind of the raw declaration. -/
def bindTables : Site P (scope.bind (.externalProduct (domain.reindex scope.parameters) body)) :=
  bindExternal (baseSite site domain over generated) domain body (bodyGraph site domain over generated body payload reads)

variable {host : Host.{u}} {token : Nat} {written : RawType}

theorem writtenHead
    (lookup : host.external.type scope.base token = some domain)
    (typing : RawType.Derives host (scope.underExternal domain) written body)
    (tail : List RawType) :
    SignatureKaposiKovacsSyntax.checkSignature host scope (.externalProduct token written :: tail) =
      SignatureKaposiKovacsSyntax.checkSignature host
        (scope.bind (.externalProduct (domain.reindex scope.parameters) body)) tail :=
  checked_head (external_checked domain body lookup typing) tail

end Lexical

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalProductShapes
