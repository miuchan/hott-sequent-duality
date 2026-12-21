import CubicalSignatureNativeCheckedTwoPointsFree
import CubicalSignatureNativePrefixCodeLineEndpointReindex
import CubicalSignatureNativePrefixCodeLineTerminal
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureNativeWidePointObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths)
open SignatureNativePrefixEndpointTotals (Motions ofExact)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex exactPaths change_reads)
open SignatureNativeCheckedTwoPointsFree (labels)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

abbrev Label := Σ S : Type u, S → Bool

/-- The wide parameter is an external context. Restriction retains its
    original label at every rank. -/
def parameters : Context.{u} where
  At _ := Label.{u}
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private abbrev unit : Context.{u} := onePoint.{u+1}

private theorem unit_eq {d : Nat} (first next : unit.{u}.At d) : first = next :=
  Subsingleton.elim (α := PUnit.{u+2}) first next

variable {B : Context.{u}} (before : Prefix B)

abbrev declarationArity := external before.paths unit.{u}
abbrev earlier := before.adjoinUniverse (declarationArity before)
abbrev originalEndpoint := declared before (declarationArity before)
abbrev wideArity := external (earlier before).paths parameters.{u}

def result : Morphism (wideArity before) (weaken (declarationArity before) (declarationArity before)) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

abbrev endpoint := reindex (originalEndpoint before) (result before)
abbrev endpointPaths : ExactPaths (endpoint before) :=
  exactPaths (originalEndpoint before) (result before) (declared_paths before (declarationArity before))

abbrev motion := ofExact (endpoint before) (endpointPaths before)

private def ruleAt (entry : Endpoint (wideArity before)) (moves : Motions entry) : Rule entry moves where
  profile := parameters
  input := wideArity before
  parameter := Morphism.id _
  face := empty _
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

abbrev rule := ruleAt before (endpoint before) (motion before)

abbrev Models := category (rule before)

private abbrev read {X : Model (rule before)} :=
  ((originalEndpoint before).family X.old).family.reindexFamilyMap ((result before).map X.old)

def points (X : Model (rule before)) : Map parameters.{u} X.old.total :=
  X.value.thenMap (read before).value

theorem points_map {X Y : Model (rule before)} (f : Arrow X Y) :
    (points before X).thenMap f.old.value.value = points before Y := by
  have substitution := change_reads (originalEndpoint before) (result before) f.old
  have natural := congrArg (fun map => X.value.thenMap map) substitution.symm
  have preserves := congrArg (fun map => map.thenMap (read before (X := Y)).value) f.preserves
  exact natural.trans preserves

/-- Any Boolean labelling defines an actual model of the same native
    independent point declaration, using the discrete two-element sort. -/
def boolModel (prior : before.models.Obj) (bits : Label.{u} → Bool) : Model (rule before) where
  old := ⟨prior, labels unit.{u}⟩
  value := ⟨fun label => ⟨label, ⟨bits label⟩⟩, fun _ _ => rfl⟩
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

theorem bool_points (prior : before.models.Obj) (bits : Label.{u} → Bool) (label : Label.{u}) :
    ((points before (boolModel before prior bits)).apply (d := 0) label).2.down = bits label :=
  rfl

private def readTotal : Functor (Models before) (Carrier.category.{u+1}) where
  obj X := X.old.total
  map f := Carrier.graph f.old.value.value
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Marked {X Y : Model (rule before)} (f : Arrow X Y) : Prop :=
  (earlier before).Marked f.old

private def matchIso {X Y : Model (rule before)} (f : Arrow X Y) :
    CubicalMaps.Iso (SignatureNativePrefixUniverseModels.matchingTarget f.old) Y.old.total where
  forward := ((declarationArity before).change f.old.old).pullbackProjection Y.old.projection
  backward := ⟨fun point => ⟨(point, PUnit.unit), unit_eq _ _⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := Subtype.ext (Prod.ext rfl (unit_eq _ _))
  forward_backward _ := rfl

private def invert {X Y : Model (rule before)} (f : Arrow X Y) (mark : Marked before f) :
    Inverse ((readTotal before).map f) :=
  let chart := matchIso before f
  let lifts := Classical.choice mark.2
  composeInverse (Carrier.inverseOfUniform _ lifts)
    (show Inverse (E := Carrier.category) (Carrier.graph chart.forward) from
      ⟨Carrier.graph chart.backward, congrArg Carrier.graph (Map.equal_of_apply_eq chart.backward_forward),
        congrArg Carrier.graph (Map.equal_of_apply_eq chart.forward_backward)⟩)

abbrev Localized := Localization.category (D := Models before) (@Marked _ before)

def interpret : Functor (Localized before) (Carrier.category.{u+1}) :=
  Localization.descend (D := Models before) (@Marked _ before) (readTotal before) (@invert _ before)

private abbrev pointArrow (X : Model (rule before)) := Carrier.graph (points before X)

private theorem respects_word {X Y : Model (rule before)} (word : Localization.Word (D := Models before) (@Marked _ before) X Y) :
    Carrier.thenDo (pointArrow before X) ((interpret before).map (Localization.read (D := Models before) (@Marked _ before) word)) =
      pointArrow before Y := by
  let D := Carrier.category.{u+1}
  let Reads (X Y : (Models before).Obj) (word : Localization.Word (D := Models before) (@Marked _ before) X Y) :=
    D.thenDo (pointArrow before X)
      ((interpret before).map (a := X) (b := Y) (Localization.read (D := Models before) (@Marked _ before) word)) =
      pointArrow before Y
  refine Localization.Word.rec (motive := Reads) ?_ ?_ ?_ ?_ word
  · intro X
    exact D.then_id _
  · intro X Y f
    exact congrArg Carrier.graph (points_map before f)
  · intro X Y f mark
    let inv := invert before f mark
    change D.thenDo (pointArrow before Y) inv.inv = pointArrow before X
    apply Inverse.cancel_right inv
    exact (D.assoc _ _ _).trans ((congrArg (D.thenDo (pointArrow before Y)) inv.inv_forward).trans
      ((D.then_id _).trans (congrArg Carrier.graph (points_map before f)).symm))
  · intro X Y Z first next earlier later
    change D.thenDo (pointArrow before X) (D.thenDo
      ((interpret before).map (a := X) (b := Y) (Localization.read (D := Models before) (@Marked _ before) first))
      ((interpret before).map (a := Y) (b := Z) (Localization.read (D := Models before) (@Marked _ before) next))) = _
    exact (D.assoc _ _ _).symm.trans ((congrArg (fun arrow => D.thenDo arrow
      ((interpret before).map (a := Y) (b := Z) (Localization.read (D := Models before) (@Marked _ before) next))) earlier).trans later)

theorem respects_points {X Y : Model (rule before)} (arrow : (Localized before).Hom X Y) :
    Carrier.thenDo (pointArrow before X) ((interpret before).map (a := X) (b := Y) arrow) = pointArrow before Y := by
  obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
  exact respects_word before word

open CarrierAdjointification (NaturalPath NaturalZigzag)

private theorem path_read {S : Context.{u}} {f g : Map S (labels unit.{u}).family.total}
    (line : NaturalPath f g) (point : S.At 0) :
    (f.apply point).2.down = (g.apply point).2.down :=
  (congrArg (fun value => value.2.down) (line.lower point)).symm.trans
    (congrArg (fun value => value.2.down) (line.upper point))

private theorem zigzag_read {S : Context.{u}} {f g : Map S (labels unit.{u}).family.total}
    (trace : NaturalZigzag f g) (point : S.At 0) :
    (f.apply point).2.down = (g.apply point).2.down := by
  induction trace with
  | refl => rfl
  | forward line => exact path_read line point
  | backward line => exact (path_read line point).symm
  | thenPath _ _ first next => exact first.trans next

/-- Reaching every Boolean model in the ordinary localization already
    forces all wide constructors to have distinct native vertices. -/
theorem points_injective_of_outgoing (X : Model (rule before))
    (outgoing : ∀ bits : Label.{u} → Bool, Nonempty ((Localized before).Hom X
      (boolModel before before.terminal.obj bits))) :
    Function.Injective (@(points before X).apply 0) := by
  classical
  intro first next coincide
  by_cases distinct : first = next
  · exact distinct
  let bits (label : Label.{u}) := if label = first then true else false
  let Y := boolModel before before.terminal.obj bits
  obtain ⟨arrow⟩ := outgoing bits
  obtain ⟨map, named⟩ := Quotient.exists_rep ((interpret before).map (a := X) (b := Y) arrow)
  have respects := respects_points before arrow
  rw [← named] at respects
  change Carrier.graph ((points before X).thenMap map) = Carrier.graph (points before Y) at respects
  obtain ⟨trace⟩ := Carrier.graph_eq_iff.mp respects
  have equal := (zigzag_read trace first).symm.trans
    ((congrArg (fun value => (map.apply value).2.down) coincide).trans (zigzag_read trace next))
  have distinct' : next ≠ first := Ne.symm distinct
  change bits first = bits next at equal
  have here : first = first := rfl
  have wrong : true = false := (ite_eq_left here).symm.trans (equal.trans (ite_eq_right distinct'))
  exact Bool.noConfusion wrong

private theorem no_small_labels (S : Type u) (read : Label.{u} → S) (injective : Function.Injective read) : False := by
  classical
  let tag (predicate : S → Bool) : Label.{u} := ⟨S, predicate⟩
  let place := read ∘ tag
  have place_injective : Function.Injective place :=
    fun _ _ same => eq_of_heq (Sigma.mk.inj (injective same)).2
  let recover (point : S) : S → Bool :=
    if found : ∃ p, place p = point then Classical.choose found else fun _ => false
  let diagonal := fun point => !(recover point point)
  have found : ∃ p, place p = place diagonal := ⟨diagonal, rfl⟩
  have recovery : recover (place diagonal) = diagonal := by
    unfold recover
    rw [dite_eq_left found]
    exact place_injective (Classical.choose_spec found)
  have wrong := congrFun recovery (place diagonal)
  change recover (place diagonal) (place diagonal) = !(recover (place diagonal) (place diagonal)) at wrong
  cases bit : recover (place diagonal) (place diagonal) <;> simp [bit] at wrong

/-- The actual native small result universe has no object weakly
    initial in the localization at its marked model arrows. -/
theorem no_weakly_initial (X : Model (rule before))
    (outgoing : ∀ Y : Model (rule before), Nonempty ((Localized before).Hom X Y)) : False := by
  let S := X.old.family.family.fibre (d := 0) PUnit.unit
  let samples : Label.{u} → S := fun label => ((points before X).apply (d := 0) label).2
  have separated := points_injective_of_outgoing before X (fun bits => outgoing _)
  apply no_small_labels S samples
  intro one next equal
  apply separated
  exact Sigma.ext (unit_eq _ _) (heq_of_eq equal)


section Checked

open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixUniverseSource (universeEntry checks_universe_variable)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration unitTerminal)
open SignatureNativePrefixGuardedEndpointSource
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativeCheckedMixedTelescope (Checked)

/-- The external context is already open. Its one lexical universe
    slot reads the earlier fixed family along the wide arity map. -/
abbrev openedScope : Scope.{u} := (Scope.empty parameters.{u}).bind .universeType

def openedSite : Site (earlier before).paths openedScope.{u} where
  input := wideArity before
  generated := .fixed parameters
  parameter := Morphism.id _
  chart X := (universeGraph (Map.identityMap parameters) ((endpoint before).family X).classify).lift
  over X := (universeGraph (Map.identityMap parameters) ((endpoint before).family X).classify).lift_over

variable (host : Host.{u})

private theorem reads_universe (X : (earlier before).models.Obj) :
    ((openedSite before).chart X).thenMap (universeEntry (scope := Scope.empty parameters.{u})).code.name =
      ((endpoint before).family X).classify :=
  CodeEntry.fresh_name (scope := Scope.empty parameters.{u}) (universeGraph (Map.identityMap parameters) ((endpoint before).family X).classify)

def openedMeaning : Meaning host (openedSite before) (.variable 0) :=
  ⟨(universeEntry (scope := Scope.empty parameters.{u})).code, checks_universe_variable host,
    Action.ofEndpoint (openedSite before) (endpoint before) (fun X => (reads_universe before X).symm)⟩

theorem openedMeaning_endpoint : (openedMeaning before host).endpoint = endpoint before :=
  Action.ofEndpoint_exact (openedSite before) (endpoint before) (fun X => (reads_universe before X).symm)

abbrev checkedPaths : ExactPaths (openedMeaning before host).endpoint :=
  (openedMeaning_endpoint before host).symm ▸ endpointPaths before

abbrev checkedMotions := ofExact (openedMeaning before host).endpoint (checkedPaths before host)
abbrev checkedBoundary := Boundary.unconstrained (openedMeaning before host) (checkedMotions before host)

private def support :
    SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport (earlier before) (endpoint before) :=
  reindexSupport (result before) (originalEndpoint before)
    ((earlier before).generated_supported (.fixed parameters))
    (before.universe_weaken_supported (S := declarationArity before) (before.generated_supported (.fixed unit)))
    (before.universe_total_supported (before.generated_supported (.fixed unit)))

/-- This is an actual checked decoded constructor at the opened external
    site. It stores the original empty guard and the selected old family. -/
def checkedDeclaration : Declaration _ _ (checkedBoundary before host) where
  naming := ofExactPaths _ (checkedPaths before host)
  fibres := unitTerminal (checkedBoundary before host) <|
    (congrArg (fun named => named.family (earlier before).terminal.obj) (openedMeaning_endpoint before host)).trans
      (unit_reindex ((result before).map (earlier before).terminal.obj))
  support := (openedMeaning_endpoint before host).symm ▸ support before

abbrev installed := next (checkedDeclaration before host)

def checkedTape : Checked (P := earlier before) (Q := installed before host) host (openedSite before)
    [.decode (.variable 0)] (bind (checkedDeclaration before host)) :=
  .field (.known (openedMeaning before host)) (checkedMotions before host) (checkedBoundary before host)
    (checkedDeclaration before host) (.nil _)

theorem raw_checks :
    checkSignature host openedScope.{u} [.decode (.variable 0)] =
      some (finish (openedMeaning before host)) :=
  (checkedTape before host).checks

abbrev CheckedLocalization :=
  Localization.category (D := (installed before host).models) (installed before host).Marked

private theorem localized_retag {first last : Endpoint (wideArity before)} (same : first = last)
    (paths : ExactPaths last) :
    Localization.category (D := category (ruleAt before first (ofExact first (same.symm ▸ paths))))
      (fun {_ _} f => (earlier before).Marked f.old) =
    Localization.category (D := category (ruleAt before last (ofExact last paths)))
      (fun {_ _} f => (earlier before).Marked f.old) := by
  cases same
  rfl

theorem checkedLocalization_eq : CheckedLocalization before host = Localized before :=
  localized_retag before (openedMeaning_endpoint before host) (endpointPaths before)

theorem checked_no_weakly_initial :
    ∀ X : (CheckedLocalization before host).Obj,
      (∀ Y, Nonempty ((CheckedLocalization before host).Hom X Y)) → False :=
  (checkedLocalization_eq before host).symm ▸ no_weakly_initial before

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeWidePointObstruction
