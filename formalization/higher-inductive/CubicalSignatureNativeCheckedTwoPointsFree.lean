import CubicalSignatureNativeCheckedPointedUniverse
import CubicalSignatureNativePrefixGuardedFieldReference
import CubicalSignatureNativeDependentSortInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTwoPointsFree

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration unitTerminal)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion retainedNaming retainedSupport retained_family retained_exact)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint)
open SignatureNativeMixedCodeLineEvaluated (declared)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial nerveContraction)
open RoofLocalization (Functor)
open CertifiedRoofEndpointChange (StrictAdjunction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u})

private abbrev universePrefix := SignatureNativeCheckedPointedUniverse.universePrefix site
private abbrev firstMeaning := (SignatureNativeCheckedPointedUniverse.freshTree site host).evaluate
private abbrev firstDeclaration := SignatureNativeCheckedPointedUniverse.declaration site host
private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev pointSite := SignatureNativeCheckedPointedUniverse.finish site host
private abbrev secondMeaning := retained (firstDeclaration site host)
private abbrev motion := retainedMotion (firstDeclaration site host)

abbrev boundary : Boundary (old := pointed site host) (secondMeaning site host) (motion site host) :=
  Boundary.unconstrained (old := pointed site host) (secondMeaning site host) (motion site host)

private theorem first_exact : (firstMeaning site host).endpoint = declared P site.input :=
  freshUniverse_endpoint host site

private theorem first_family (X : (universePrefix site).models.Obj) :
    (firstMeaning site host).endpoint.family X = X.family :=
  congrArg (fun entry => entry.family X) (first_exact site host)

private theorem terminal_family :
    (secondMeaning site host).endpoint.family (pointed site host).terminal.obj =
      unitFamily ((pointSite site host).input.space (pointed site host).terminal.obj) :=
  (retained_family (firstDeclaration site host) (pointed site host).terminal.obj).trans
    (first_family site host (pointed site host).terminal.obj.old)

/-- The original shifted code variable names the first declared universe,
    while an independent field supplies its second point. -/
def declaration : Declaration _ _ (boundary site host) where
  naming := retainedNaming (firstDeclaration site host)
  fibres := unitTerminal (boundary site host) (terminal_family site host)
  support := retainedSupport (firstDeclaration site host)

abbrev installed := SignatureNativePrefixGuardedEndpointSource.next (declaration site host)
abbrev finish := SignatureNativePrefixGuardedEndpointSource.bind (declaration site host)

def written : List RawType := [.typeUniverse, .decode (.variable 0), .decode (.variable 1)]

def telescope : Checked (P := P) (Q := installed site host) host site written (finish site host) :=
  (SignatureNativeCheckedPointedUniverse.telescope site host).append
    (.field (.known (secondMeaning site host)) (motion site host) (boundary site host) (declaration site host) (.nil _))

theorem checks :
    checkSignature host scope written =
      some (SignatureNativePrefixGuardedEndpointSource.finish (old := pointed site host) (secondMeaning site host)) :=
  (telescope site host).checks

section Discrete

variable (A : Context.{u})

/-- A discrete Boolean family with its chosen original-face composition.
    The lower wall equation forces the transported Boolean label. -/
def labels : Fibrant.{u+1,u} A where
  family := {
    fibre _ := ULift Bool
    restrict bit _ := bit
    identity bit := HEq.rfl
    compose bit _ _ := HEq.rfl
    congruent bit _ _ _ := HEq.rfl }
  kan := {
    compose box _ := ⟨box.upper, box.cap.2⟩
    atUpper _ _ := rfl
    natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
    full box _ active := by
      let wall := box.side.value CubeSub.identity active
      refine Sigma.ext ?_ ?_
      · have wallBase := box.sideAt CubeSub.identity active
        rw [cube_lift_identity, A.identity] at wallBase
        exact congrArg (fun point => A.restrict point (CubeSub.close true)) wallBase.symm
      · have lower := box.lower CubeSub.identity active
        exact heq_of_eq (congrArg (fun (value : Sigma (fun _ : A.At _ => ULift Bool)) => value.2) lower).symm }

def label (bit : Bool) : Map A (labels A).family.total :=
  ⟨fun point => ⟨point, ⟨bit⟩⟩, fun _ _ => rfl⟩

theorem labels_distinct {d : Nat} (point : A.At d) :
    (label A false).apply point ≠ (label A true).apply point :=
  fun same => Bool.noConfusion (congrArg (fun value => value.2.down) same)

end Discrete

section Sections

open SignatureNativePrefixUniverseModels (Model)

private abbrev firstRule := (SignatureNativeCheckedPointedUniverse.boundary site host).rule
private abbrev secondRule := (boundary site host).rule

private theorem second_family (X : (pointed site host).models.Obj) :
    (secondMeaning site host).endpoint.family X = X.old.family :=
  (retained_family (firstDeclaration site host) X).trans (first_family site host X.old)

private abbrev readFamily {A : Context.{u}} {old new : Fibrant.{u+1,u} A} (along : old = new) :=
  readSame along.symm

private theorem read_over {A : Context.{u}} {old new : Fibrant.{u+1,u} A} (along : old = new) :
    (readFamily along).thenMap new.family.projection = old.family.projection := by
  cases along
  rfl

private theorem read_inverse {A : Context.{u}} {old new : Fibrant.{u+1,u} A} (along : old = new) :
    (readFamily along).thenMap (readFamily along.symm) = Map.identityMap old.family.total := by
  cases along
  rfl

private theorem read_injective {A : Context.{u}} {old new : Fibrant.{u+1,u} A} (along : old = new) {d : Nat} :
    Function.Injective ((readFamily along).apply (d := d)) := by
  cases along
  exact fun _ _ same => same

private theorem read_comp {A : Context.{u}} {old middle new : Fibrant.{u+1,u} A}
    (first : old = middle) (second : middle = new) :
    readFamily (first.trans second) = (readFamily first).thenMap (readFamily second) := by
  cases first
  cases second
  rfl

private theorem arrow_read {Q : Prefix B} {D : SignatureNativePrefixExpressions.Shape Q.paths}
    {old new : Endpoint D} (same : old = new) {X Y : Q.models.Obj} (f : Q.models.Hom X Y) :
    (old.change f).value.thenMap (readFamily (congrArg (fun entry => entry.family Y) same)) =
      (readFamily (congrArg (fun entry => entry.family X) same)).thenMap (new.change f).value := by
  cases same
  rfl

private theorem first_change {X Y : (universePrefix site).models.Obj} (f : (universePrefix site).models.Hom X Y) :
    ((firstMeaning site host).endpoint.change f).value.thenMap (readFamily (first_family site host Y)) =
      (readFamily (first_family site host X)).thenMap f.value.value :=
  arrow_read (first_exact site host) f

private theorem second_change {X Y : (pointed site host).models.Obj} (f : (pointed site host).models.Hom X Y) :
    ((secondMeaning site host).endpoint.change f).value.thenMap (readFamily (second_family site host Y)) =
      (readFamily (second_family site host X)).thenMap f.old.value.value := by
  let before := retained_family (firstDeclaration site host) X
  let after := retained_family (firstDeclaration site host) Y
  have reference := arrow_read (retained_exact (firstDeclaration site host)) f
  change ((secondMeaning site host).endpoint.change f).value.thenMap (readFamily after) =
    (readFamily before).thenMap ((firstMeaning site host).endpoint.change f.old).value at reference
  change ((secondMeaning site host).endpoint.change f).value.thenMap
      (readFamily (after.trans (first_family site host Y.old))) =
    (readFamily (before.trans (first_family site host X.old))).thenMap f.old.value.value
  rw [read_comp before (first_family site host X.old), read_comp after (first_family site host Y.old)]
  exact (congrArg (fun arrow => arrow.thenMap (readFamily (first_family site host Y.old))) reference).trans
    (congrArg (readFamily before).thenMap (first_change site host f.old))

/-- The two strict section maps are read in the very same chosen native
    universe at the original argument. -/
def firstSection (target : (installed site host).models.Obj) :
    Map (site.input.space target.old.old.old) target.old.old.family.family.total :=
  target.old.value.thenMap (readFamily (first_family site host target.old.old))

def secondSection (target : (installed site host).models.Obj) :
    Map (site.input.space target.old.old.old) target.old.old.family.family.total :=
  target.value.thenMap (readFamily (second_family site host target.old))

theorem firstSection_over (target : (installed site host).models.Obj) :
    (firstSection site host target).thenMap target.old.old.family.family.projection = Map.identityMap _ :=
  (congrArg target.old.value.thenMap (read_over (first_family site host target.old.old))).trans target.old.over

theorem secondSection_over (target : (installed site host).models.Obj) :
    (secondSection site host target).thenMap target.old.old.family.family.projection = Map.identityMap _ :=
  (congrArg target.value.thenMap (read_over (second_family site host target.old))).trans target.over

variable (earlier : Model site.input)
  (first second : Map (site.input.space earlier.old) earlier.family.family.total)
  (firstOver : first.thenMap earlier.family.family.projection = Map.identityMap _)
  (secondOver : second.thenMap earlier.family.family.projection = Map.identityMap _)

def firstModel : (pointed site host).models.Obj where
  old := earlier
  value := first.thenMap (readFamily (first_family site host earlier).symm)
  over := (congrArg first.thenMap (read_over (first_family site host earlier).symm)).trans firstOver
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

/-- Install the two sections at their actual checked addresses in the
    original mixed prefix with its native matching and path operations. -/
def ofSections : (installed site host).models.Obj where
  old := firstModel site host earlier first firstOver
  value := second.thenMap (readFamily (second_family site host (firstModel site host earlier first firstOver)).symm)
  over := (congrArg second.thenMap (read_over (second_family site host (firstModel site host earlier first firstOver)).symm)).trans
    secondOver
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

theorem ofSections_first : firstSection site host (ofSections site host earlier first second firstOver secondOver) = first :=
  congrArg first.thenMap (read_inverse (first_family site host earlier).symm)

theorem ofSections_second : secondSection site host (ofSections site host earlier first second firstOver secondOver) = second :=
  congrArg second.thenMap (read_inverse (second_family site host (firstModel site host earlier first firstOver)).symm)

end Sections

section Free

open SignatureNativePrefixGuardedEndpoints (Arrow)
open SignatureNativePrefixUniverseModels (Model)

variable (source : P.models.Obj)

private abbrev labelledUniverse : Model site.input := ⟨source, labels (site.input.space source)⟩

/-- The strict free extension replaces the earlier one-point chosen
    universe by the discrete two-label universe. -/
def freeAt : (installed site host).models.Obj :=
  ofSections site host (labelledUniverse site source)
    (label (site.input.space source) false) (label (site.input.space source) true) rfl rfl

theorem free_first : firstSection site host (freeAt site host source) = label (site.input.space source) false :=
  ofSections_first _ _ _ _ _ _ _

theorem free_second : secondSection site host (freeAt site host source) = label (site.input.space source) true :=
  ofSections_second _ _ _ _ _ _ _

variable (target : (installed site host).models.Obj) (previous : P.models.Hom source target.old.old.old)

private def labelledMap : SignatureNativePrefixUniverseModels.Arrow (labelledUniverse site source) target.old.old where
  old := previous
  value := ⟨{
    apply point := (if point.2.down then secondSection site host target else firstSection site host target).apply
      ((site.input.change previous).apply point.1)
    natural point sub := by
      let sectionMap := if point.2.down then secondSection site host target else firstSection site host target
      exact (sectionMap.natural ((site.input.change previous).apply point.1) sub).trans
        (congrArg sectionMap.apply ((site.input.change previous).natural point.1 sub)) },
    fun point => by
      rcases point with ⟨argument, ⟨bit⟩⟩
      cases bit
      · exact congrArg (fun map => map.apply ((site.input.change previous).apply argument)) (firstSection_over site host target)
      · exact congrArg (fun map => map.apply ((site.input.change previous).apply argument)) (secondSection_over site host target)⟩

private theorem labelsRead (bit : Bool) :
    (label (site.input.space source) bit).thenMap (labelledMap site host source target previous).value.value =
      (site.input.change previous).thenMap (if bit then secondSection site host target else firstSection site host target) := by
  cases bit <;> rfl

private def firstLift : (pointed site host).models.Hom (freeAt site host source).old target.old where
  old := labelledMap site host source target previous
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    apply read_injective (first_family site host target.old.old)
    have moved := congrArg (fun map => map.apply ((freeAt site host source).old.value.apply point))
      (first_change site host (labelledMap site host source target previous))
    have before := congrArg (fun map => map.apply point) (free_first site host source)
    exact moved.trans ((congrArg (labelledMap site host source target previous).value.value.apply before).trans
      (congrArg (fun map => map.apply point) (labelsRead site host source target previous false)))

/-- Extend the given map of earlier models by evaluating the actual two
    selected point fields at the transported argument. -/
def lift : (installed site host).models.Hom (freeAt site host source) target where
  old := firstLift site host source target previous
  preserves := by
    apply Map.equal_of_apply_eq
    intro d point
    apply read_injective (second_family site host target.old)
    have moved := congrArg (fun map => map.apply ((freeAt site host source).value.apply point))
      (second_change site host (firstLift site host source target previous))
    have before := congrArg (fun map => map.apply point) (free_second site host source)
    exact moved.trans ((congrArg (labelledMap site host source target previous).value.value.apply before).trans
      (congrArg (fun map => map.apply point) (labelsRead site host source target previous true)))

theorem lift_over : (lift site host source target previous).old.old.old = previous := rfl

private theorem arrow_first {X Y : (installed site host).models.Obj} (move : (installed site host).models.Hom X Y) :
    (firstSection site host X).thenMap move.old.old.value.value =
      (site.input.change move.old.old.old).thenMap (firstSection site host Y) :=
  (congrArg X.old.value.thenMap (first_change site host move.old.old).symm).trans
    (congrArg (fun arrow => arrow.thenMap (readFamily (first_family site host Y.old.old))) move.old.preserves)

private theorem arrow_second {X Y : (installed site host).models.Obj} (move : (installed site host).models.Hom X Y) :
    (secondSection site host X).thenMap move.old.old.value.value =
      (site.input.change move.old.old.old).thenMap (secondSection site host Y) :=
  (congrArg X.value.thenMap (second_change site host move.old).symm).trans
    (congrArg (fun arrow => arrow.thenMap (readFamily (second_family site host Y.old))) move.preserves)

/-- The two actual field-preservation equations force the comparison
    on all Boolean-labelled probes, hence force the entire strict arrow. -/
theorem lift_unique (other : (installed site host).models.Hom (freeAt site host source) target)
    (same : other.old.old.old = previous) :
    other = lift site host source target previous := by
  apply Arrow.ext
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext same
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨argument, ⟨bit⟩⟩
  cases bit
  · have before := (congrArg (fun map => map.apply argument) (free_first site host source)).symm
    have reads := congrArg (fun map => map.apply argument) (arrow_first site host other)
    exact (congrArg other.old.old.value.value.apply before).trans (reads.trans
      (congrArg (firstSection site host target).apply (congrArg (fun arrow => (site.input.change arrow).apply argument) same)))
  · have before := (congrArg (fun map => map.apply argument) (free_second site host source)).symm
    have reads := congrArg (fun map => map.apply argument) (arrow_second site host other)
    exact (congrArg other.old.old.value.value.apply before).trans (reads.trans
      (congrArg (secondSection site host target).apply (congrArg (fun arrow => (site.input.change arrow).apply argument) same)))

/-- The actual forgetful functor traverses both checked decoded fields
    and the preceding universe. -/
def forget : Functor (installed site host).models P.models :=
  (SignatureNativePrefixGuardedEndpoints.forget (secondRule site host)).comp
    ((SignatureNativePrefixGuardedEndpoints.forget (firstRule site host)).comp
      (SignatureNativePrefixUniverseModels.forget site.input))

def free : Functor P.models (installed site host).models where
  obj := freeAt site host
  map {X Y} previous := lift site host X (freeAt site host Y) previous
  map_id X := (lift_unique site host X (freeAt site host X) (P.models.id X)
    ((installed site host).models.id (freeAt site host X)) rfl).symm
  map_comp {X Y Z} first next :=
    (lift_unique site host X (freeAt site host Z) (P.models.thenDo first next)
      ((lift site host X (freeAt site host Y) first).thenMap (lift site host Y (freeAt site host Z) next)) rfl).symm

/-- The actual two-field installation has the strict free/forgetful
    adjunction over the bare model prefix. -/
def adjunction : StrictAdjunction (free site host) (forget site host) where
  raise arrow := arrow.old.old.old
  lower {X Y} previous := lift site host X Y previous
  lower_raise {X Y} arrow := (lift_unique site host X Y _ arrow rfl).symm
  raise_lower _ := rfl
  pre first next := (lift_unique site host _ _ _
    (((free site host).map first).thenMap (lift site host _ _ next)) rfl).symm
  post first next := (lift_unique site host _ _ _ ((lift site host _ _ first).thenMap next) rfl).symm

def initial (prior : Initial (D := P.models) source) : Initial (D := (installed site host).models) (freeAt site host source) where
  arrow target := lift site host source target (prior.arrow target.old.old.old)
  unique target other := lift_unique site host source target _ other (prior.unique target.old.old.old other.old.old.old)

def roofContraction (prior : Initial (D := P.models) source) :=
  nerveContraction (initial site host source prior) (installed site host).Marked
    ((installed site host).identityMarked (freeAt site host source))

section Nonempty

variable {d : Nat} (point : (site.input.space source).At d)

/-- At an inhabited original argument the free model really carries
    distinct first and second constructor values. -/
theorem points_distinct :
    (firstSection site host (freeAt site host source)).apply point ≠
      (secondSection site host (freeAt site host source)).apply point := by
  rw [free_first, free_second]
  exact labels_distinct _ point

private theorem cast_injective {α β : Type u} (same : α = β) {x y : α} (moved : cast same x = cast same y) :
    x = y := by
  cases same
  exact moved

include point in
/-- The free universe genuinely changes from the one-point family
    whenever the original input has a generalized probe. -/
theorem universe_changed : (freeAt site host source).old.old.family ≠ unitFamily (site.input.space source) := by
  intro same
  have fibres := congrArg (fun (family : Fibrant.{u+1,u} (site.input.space source)) => family.family.fibre point) same
  have collapsed :
      cast fibres (ULift.up false) = cast fibres (ULift.up true) :=
    Subsingleton.elim (α := PUnit.{u+1}) _ _
  exact Bool.noConfusion (congrArg ULift.down (cast_injective fibres collapsed))

end Nonempty

private theorem unit_thin {A : Context.{u}} (family : Fibrant.{u+1,u} A) (unit : family = unitFamily A)
    {d : Nat} (first second : family.family.total.At d) (same : first.1 = second.1) : first = second := by
  cases unit
  exact Sigma.ext same (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

/-- Keeping the previously pointed unit family makes the second free
    construction impossible at an inhabited arity. Any strict comparison
    would have to identify the two distinct target labels. -/
theorem unit_cannot_map (candidate : (installed site host).models.Obj)
    (unit : candidate.old.old.family = unitFamily (site.input.space candidate.old.old.old))
    {d : Nat} (point : (site.input.space candidate.old.old.old).At d) :
    ¬ Nonempty ((installed site host).models.Hom candidate (freeAt site host source)) := by
  rintro ⟨arrow⟩
  have firstAt := congrArg (fun map => map.apply point) (firstSection_over site host candidate)
  have secondAt := congrArg (fun map => map.apply point) (secondSection_over site host candidate)
  have common := unit_thin candidate.old.old.family unit _ _ (firstAt.trans secondAt.symm)
  have agreement := (congrArg (fun map => map.apply point) (arrow_first site host arrow)).symm.trans
    ((congrArg arrow.old.old.value.value.apply common).trans
      (congrArg (fun map => map.apply point) (arrow_second site host arrow)))
  exact points_distinct site host source ((site.input.change arrow.old.old.old).apply point) agreement

end Free

section InhabitedExample

open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeDependentSortInitiality (emptyOver emptyInitial)

private abbrev base := pointProfile.{u}

/-- A fixed inhabited arity, so the construction adds actual distinct
    points even over the empty native carrier. -/
def inhabitedSite : Site (Prefix.native (base : Context.{u})).paths (Scope.empty (base : Context.{u})) where
  input := external _ base
  generated := .fixed base
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev seed : (Prefix.native (base : Context.{u})).models.Obj := emptyOver (emptyFamily (base : Context.{u}))

variable (host : Host.{u})

def inhabitedInitial : Initial (D := (installed inhabitedSite host).models) (freeAt inhabitedSite host seed) :=
  initial inhabitedSite host seed (emptyInitial base)

theorem inhabited_points_distinct :
    (firstSection inhabitedSite host (freeAt inhabitedSite host seed)).apply (d := 0) PUnit.unit ≠
      (secondSection inhabitedSite host (freeAt inhabitedSite host seed)).apply (d := 0) PUnit.unit :=
  points_distinct inhabitedSite host seed PUnit.unit

theorem inhabited_universe_changed :
    (freeAt inhabitedSite host seed).old.old.family ≠ unitFamily base :=
  universe_changed inhabitedSite host seed (d := 0) PUnit.unit

private abbrev unitSection : Map base (unitFamily (base : Context.{u})).family.total :=
  (SignatureNativePointedRoofs.unit base).point

/-- The unchanged one-point family can interpret both fields by the
    same section, but this actual installed model cannot be initial. -/
def repeatedUnit : (installed inhabitedSite host).models.Obj :=
  ofSections inhabitedSite host ⟨seed, unitFamily base⟩ unitSection unitSection rfl rfl

theorem repeatedUnit_not_initial :
    ¬ Nonempty (Initial (D := (installed inhabitedSite host).models) (repeatedUnit host)) := by
  rintro ⟨chosen⟩
  exact (unit_cannot_map inhabitedSite host seed (repeatedUnit host) rfl (d := 0) PUnit.unit)
    ⟨chosen.arrow (freeAt inhabitedSite host seed)⟩

def inhabitedRoofContraction (target : (installed inhabitedSite host).models.Obj) :=
  roofContraction inhabitedSite host seed (emptyInitial base) target

end InhabitedExample

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTwoPointsFree
