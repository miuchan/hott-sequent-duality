import CubicalRawKanJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope

open BoundSides (CubeSub Dimension Profile signed)
open NeutralSpines (DimensionCode)
open DependentPaths (Interval coordinate scopedPosition)
open MixedSubstitution (Code)

namespace DimensionCode

/-- Denote the written canonical representative of an interval element. -/
def toInterval : Map DimensionCode.presheaf Interval where
  apply code := coordinate code.val
  natural code sub := by
    change coordinate (code.val.subst sub) = coordinate (code.pull sub).val
    apply Quot.sound
    intro i valuation
    exact (DimensionCode.ofExpression_eval (code.val.subst sub) valuation).symm

theorem reflect_denote (code : DimensionCode d) :
    DimensionCode.fromInterval.apply (toInterval.apply code) = code :=
  Subtype.ext code.property

theorem denote_reflect (value : Interval.At d) :
    toInterval.apply (DimensionCode.fromInterval.apply value) = value := by
  induction value using Quot.ind with
  | mk name =>
    change coordinate (DimensionCode.ofExpression (name 0)).val = Quot.mk _ name
    apply Quot.sound
    intro i valuation
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    exact DimensionCode.ofExpression_eval (name 0) valuation

end DimensionCode

/-- A written interval annotation supplies a finite canonical
dimension code at each generalized site of its mixed scope. -/
structure WrittenPosition {context : Presheaf.{0}} (scope : Telescope context count) where
  codes : Map context DimensionCode.presheaf

namespace WrittenPosition

variable {context : Presheaf.{0}} {scope : Telescope context count}

def interpret (written : WrittenPosition scope) : Map context Interval :=
  written.codes.thenMap DimensionCode.toInterval

def reflect (scope : Telescope context count) (position : Map context Interval) : WrittenPosition scope :=
  ⟨position.thenMap DimensionCode.fromInterval⟩

theorem interpret_reflect (scope : Telescope context count) (position : Map context Interval) :
    (reflect scope position).interpret = position :=
  Map.equal_of_apply_eq fun site => DimensionCode.denote_reflect (position.apply site)

theorem reflect_interpret (written : WrittenPosition scope) :
    reflect scope written.interpret = written := by
  cases written with
  | mk codes =>
    apply congrArg WrittenPosition.mk
    exact Map.equal_of_apply_eq fun site => DimensionCode.reflect_denote (codes.apply site)

def ofScoped (scope : Telescope context count) (expression : Dimension scope.dimensionCount) : WrittenPosition scope where
  codes := ⟨fun site => scope.quoteExpression site expression, fun site sub => scope.quoteExpression_natural site expression sub⟩

theorem interpret_scoped (scope : Telescope context count) (expression : Dimension scope.dimensionCount) :
    (ofScoped scope expression).interpret = scopedPosition scope expression := by
  apply Map.equal_of_apply_eq
  intro d site
  change coordinate (DimensionCode.ofExpression (expression.subst (scope.dimensionSub site))).val =
    coordinate (expression.subst (scope.dimensionSub site))
  exact Quot.sound fun _ valuation => DimensionCode.ofExpression_eval (expression.subst (scope.dimensionSub site)) valuation

def substitute {new : Presheaf.{0}} (written : WrittenPosition scope) (newScope : Telescope new newCount)
    {change : Map new context} (_cut : Code new scope change) : WrittenPosition newScope :=
  ⟨change.thenMap written.codes⟩

theorem interpret_substitute {new : Presheaf.{0}} (written : WrittenPosition scope)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    (written.substitute newScope cut).interpret = change.thenMap written.interpret :=
  rfl

theorem reflect_pull {new : Presheaf.{0}} (position : Map context Interval)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    reflect newScope (change.thenMap position) = (reflect scope position).substitute newScope cut :=
  rfl

end WrittenPosition

/-- A face code stores its canonical consistent endpoint charts. -/
abbrev FaceCode (d : Nat) :=
  {charts : List (Profile d) // FaceCharts.canonical (FaceCharts.render charts) = charts}

namespace FaceCode

def ofFormula (formula : Dimension d) : FaceCode d :=
  ⟨FaceCharts.canonical formula, (FaceCharts.canonical_eq_iff _ _).mpr (FaceCharts.render_canonical formula)⟩

abbrev formula (code : FaceCode d) := FaceCharts.render code.val

def pull (code : FaceCode d) (sub : CubeSub d e) : FaceCode e :=
  ofFormula (code.formula.subst sub)

theorem formula_pull (code : FaceCode d) (sub : CubeSub d e) :
    Extent.formula (code.pull sub).formula = (Extent.formula code.formula).pull sub :=
  (FaceCharts.render_canonical _).trans (Extent.formula_pull _ _).symm

def presheaf : Presheaf.{0} where
  At := FaceCode
  restrict code sub := code.pull sub
  identity code := Subtype.ext (by
    change FaceCharts.canonical (code.formula.subst CubeSub.identity) = code.val
    rw [Dimension.subst_identity, code.property])
  compose value first next :=
    Subtype.ext (FaceCharts.reindex_compose value.val first next)
  congruent {_ _} value {_ _} same :=
    Subtype.ext (FaceCharts.reindex_congruent value.val same)

end FaceCode

namespace ExteriorReadback

open DependentKan (Exterior)
open CCHMGeometry (consistentB)
open GeneratedGuard (clampClause)

variable {context : Presheaf.{0}} (outside : Exterior context)

/-- Probe every finite chart in the fixed enumeration. The exposed
test chooses the minimal active consistent charts without extracting
a formula from the propositional presentation evidence. -/
def charts (site : context.At d) : List (Profile d) :=
  FaceCharts.minimalCandidates
    (fun chart => consistentB (signed chart) && outside.test.exposed (context.restrict site (clampClause chart)))

private theorem charts_exact (site : context.At d) (guard : Dimension d)
    (presented : Extent.atParameter outside.face site = Extent.formula guard) :
    charts outside site = FaceCharts.canonical guard := by
  unfold charts FaceCharts.canonical
  apply congrArg FaceCharts.minimalCandidates
  funext chart
  apply Bool.eq_iff_iff.mpr
  change ((consistentB (signed chart) && outside.test.exposed (context.restrict site (clampClause chart))) = true) ↔
    ((consistentB (signed chart) && (.face guard : GeneratedGuard d).check (clampClause chart)) = true)
  rw [Bool.and_eq_true, Bool.and_eq_true, outside.test.exposed_iff, GeneratedGuard.check_iff]
  change (_ ∧ (Extent.atParameter outside.face site).holds (clampClause chart)) ↔
    (_ ∧ (Extent.formula guard).holds (clampClause chart))
  rw [presented]

theorem charts_present (site : context.At d) :
    Extent.formula (FaceCharts.render (charts outside site)) = Extent.atParameter outside.face site := by
  obtain ⟨guard, exact⟩ := outside.presented site
  rw [charts_exact outside site guard exact, FaceCharts.render_canonical, exact]

def codeAt (site : context.At d) : FaceCode d :=
  ⟨charts outside site, by
    obtain ⟨guard, exact⟩ := outside.presented site
    rw [charts_exact outside site guard exact]
    exact (FaceCode.ofFormula guard).property⟩

theorem codeAt_natural (site : context.At d) (sub : CubeSub d e) :
    (codeAt outside site).pull sub = codeAt outside (context.restrict site sub) := by
  apply Subtype.ext
  change FaceCharts.canonical ((FaceCharts.render (charts outside site)).subst sub) =
    charts outside (context.restrict site sub)
  obtain ⟨guard, named⟩ := outside.presented (context.restrict site sub)
  rw [charts_exact outside _ guard named]
  apply (FaceCharts.canonical_eq_iff _ _).mpr
  rw [← Extent.formula_pull, charts_present, ← named]
  apply Extent.ext_holds
  intro f probe
  change outside.face.holds (context.restrict site (sub.thenDo probe)) ↔
    outside.face.holds (context.restrict (context.restrict site sub) probe)
  rw [context.compose]

def reflect : Map context FaceCode.presheaf :=
  ⟨codeAt outside, codeAt_natural outside⟩

section Denotation

variable (codes : Map context FaceCode.presheaf)

private theorem formula_restrict (site : context.At d) (sub : CubeSub d e) :
    Extent.formula (codes.apply (context.restrict site sub)).formula =
      (Extent.formula (codes.apply site).formula).pull sub := by
  rw [← codes.natural site sub]
  exact FaceCode.formula_pull (codes.apply site) sub

private def face : Face context where
  holds site := (Extent.formula (codes.apply site).formula).holds CubeSub.identity
  stable {d e site} active sub := by
    change (Extent.formula (codes.apply (context.restrict site sub)).formula).holds CubeSub.identity
    rw [formula_restrict]
    change (Extent.formula (codes.apply site).formula).holds (sub.thenDo CubeSub.identity)
    rw [cube_right_identity, ← cube_left_identity sub]
    exact (Extent.formula (codes.apply site).formula).stable active sub

def interpret : Exterior context where
  face := face codes
  test :=
    ⟨fun site => (.face (codes.apply site).formula : GeneratedGuard _).check CubeSub.identity,
      fun site => GeneratedGuard.check_iff (.face (codes.apply site).formula) CubeSub.identity⟩
  presented site := ⟨(codes.apply site).formula, Extent.ext_holds fun sub => by
    change (Extent.formula (codes.apply (context.restrict site sub)).formula).holds CubeSub.identity ↔ _
    rw [formula_restrict]
    change (Extent.formula (codes.apply site).formula).holds (sub.thenDo CubeSub.identity) ↔ _
    rw [cube_right_identity]⟩

end Denotation

private theorem face_eq {first next : Face context}
    (same : ∀ {d} (site : context.At d), first.holds site ↔ next.holds site) : first = next := by
  cases first with
  | mk left leftStable =>
    cases next with
    | mk right rightStable =>
      have equal : @left = @right := funext fun _ => funext fun point => propext (same point)
      cases equal
      rfl

private theorem test_unique {face : Face context} (first next : face.Test) : first = next := by
  cases first with
  | mk left leftExact =>
    cases next with
    | mk right rightExact =>
      have same : @left = @right := funext fun _ => funext fun site =>
        Bool.eq_iff_iff.mpr ((leftExact site).trans (rightExact site).symm)
      cases same
      rfl

theorem same_of_holds {first next : Exterior context}
    (same : ∀ {d} (site : context.At d), first.face.holds site ↔ next.face.holds site) :
    first = next := by
  cases first with
  | mk left leftTest leftPresented =>
    cases next with
    | mk right rightTest rightPresented =>
      have sameFace := face_eq same
      cases sameFace
      have sameTest := test_unique leftTest rightTest
      cases sameTest
      rfl

theorem interpret_reflect : interpret (reflect outside) = outside := by
  apply same_of_holds
  intro d site
  change (Extent.formula (FaceCharts.render (charts outside site))).holds CubeSub.identity ↔ outside.face.holds site
  rw [charts_present]
  change outside.face.holds (context.restrict site CubeSub.identity) ↔ outside.face.holds site
  rw [context.identity]

theorem reflect_interpret (codes : Map context FaceCode.presheaf) :
    reflect (interpret codes) = codes := by
  apply Map.equal_of_apply_eq
  intro d site
  apply Subtype.ext
  let code := codes.apply site
  have named : Extent.atParameter (interpret codes).face site = Extent.formula code.formula := by
    apply Extent.ext_holds
    intro e sub
    change (Extent.formula (codes.apply (context.restrict site sub)).formula).holds CubeSub.identity ↔ _
    rw [formula_restrict]
    change (Extent.formula code.formula).holds (sub.thenDo CubeSub.identity) ↔ _
    rw [cube_right_identity]
  exact (charts_exact (interpret codes) site code.formula named).trans code.property

end ExteriorReadback

/-- A written face annotation preserves its finite canonical chart
syntax at each generalized site, including sites with external parameters. -/
structure WrittenFace {context : Presheaf.{0}} (scope : Telescope context count) where
  codes : Map context FaceCode.presheaf

namespace WrittenFace

variable {context : Presheaf.{0}} {scope : Telescope context count}

def interpret (written : WrittenFace scope) : DependentKan.Exterior context :=
  ExteriorReadback.interpret written.codes

def reflect (scope : Telescope context count) (outside : DependentKan.Exterior context) : WrittenFace scope :=
  ⟨ExteriorReadback.reflect outside⟩

theorem interpret_reflect (scope : Telescope context count) (outside : DependentKan.Exterior context) :
    (reflect scope outside).interpret = outside :=
  ExteriorReadback.interpret_reflect outside

theorem reflect_interpret (written : WrittenFace scope) :
    reflect scope written.interpret = written := by
  cases written with
  | mk codes => exact congrArg WrittenFace.mk (ExteriorReadback.reflect_interpret codes)

def ofScoped (scope : Telescope context count) (expression : Dimension scope.dimensionCount) : WrittenFace scope :=
  reflect scope (DependentKan.Exterior.scoped scope expression)

theorem interpret_scoped (scope : Telescope context count) (expression : Dimension scope.dimensionCount) :
    (ofScoped scope expression).interpret = DependentKan.Exterior.scoped scope expression :=
  interpret_reflect scope _

def substitute {new : Presheaf.{0}} (written : WrittenFace scope) (newScope : Telescope new newCount)
    {change : Map new context} (_cut : Code new scope change) : WrittenFace newScope :=
  ⟨change.thenMap written.codes⟩

theorem interpret_substitute {new : Presheaf.{0}} (written : WrittenFace scope)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    (written.substitute newScope cut).interpret = written.interpret.pull change := by
  apply ExteriorReadback.same_of_holds
  intro d site
  exact Iff.rfl

theorem reflect_pull {new : Presheaf.{0}} (outside : DependentKan.Exterior context)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    reflect newScope (outside.pull change) = (reflect scope outside).substitute newScope cut := by
  let written := (reflect scope outside).substitute newScope cut
  have interpreted : written.interpret = outside.pull change :=
    (interpret_substitute _ _ cut).trans (congrArg (fun face => face.pull change) (interpret_reflect scope outside))
  rw [← interpreted, reflect_interpret]

/-- The checked environment on the actual interpreted face. -/
structure Entered (written : WrittenFace scope) (site : context.At d) where
  active : written.interpret.face.holds site
  assignment : Assignment (.face scope written.interpret.face) ⟨site, active⟩

def enter (written : WrittenFace scope) {site : context.At d} (earlier : Assignment scope site) :
    Option (Entered written site) :=
  if checked : written.interpret.test.exposed site = true then
    let active := (written.interpret.test.exposed_iff site).mp checked
    some ⟨active, .face earlier active⟩
  else none

theorem enter_iff (written : WrittenFace scope) {site : context.At d} (earlier : Assignment scope site) :
    (written.enter earlier).isSome = true ↔ written.interpret.face.holds site := by
  rw [← written.interpret.test.exposed_iff site]
  unfold enter
  split <;> simp_all

theorem enter_restrict (written : WrittenFace scope) {site : context.At d} (earlier : Assignment scope site)
    (checked : (written.enter earlier).isSome = true) (sub : CubeSub d e) :
    (written.enter (earlier.pull sub)).isSome = true :=
  (enter_iff written (earlier.pull sub)).mpr (written.interpret.face.stable ((enter_iff written earlier).mp checked) sub)

theorem enter_substitute_iff {new : Presheaf.{0}} (written : WrittenFace scope)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change)
    {site : new.At d} (earlier : Assignment newScope site) :
    ((written.substitute newScope cut).enter earlier).isSome = true ↔ written.interpret.face.holds (change.apply site) := by
  rw [enter_iff, interpret_substitute]
  rfl

end WrittenFace

namespace ParameterGeometryExample

open PresheafNat (terminal)
open Russell.UATransport (intervalProduct intervalEndpoint)

private abbrev parameterContext := intervalProduct terminal
private abbrev namedScope := Telescope.dimension (Telescope.empty terminal)
private abbrev parameterScope := Telescope.empty parameterContext

private def cut : Code parameterContext namedScope (Map.identityMap parameterContext) :=
  Code.factor namedScope (Map.identityMap parameterContext)

private def openSite : parameterContext.At 1 := ((), coordinate (.literal 0 true))

private def oldPosition : WrittenPosition namedScope :=
  WrittenPosition.ofScoped namedScope (.literal (0 : Fin 1) true)

private def oldFace : WrittenFace namedScope :=
  WrittenFace.ofScoped namedScope (.literal (0 : Fin 1) true)

private def newPosition : WrittenPosition parameterScope := oldPosition.substitute parameterScope cut
private def newFace : WrittenFace parameterScope := oldFace.substitute parameterScope cut

private def assigned : Assignment parameterScope openSite :=
  .parameters (.atom ⟨openSite, rfl⟩)

/-- The new scope has no dimension names. Its transferred interval
annotation still reads the current external parameter. -/
theorem position_reads_parameter (side : Bool) :
    newPosition.interpret.apply (parameterContext.restrict openSite (CubeSub.close side)) = intervalEndpoint side := by
  let site := parameterContext.restrict openSite (CubeSub.close side)
  have interpreted : newPosition.interpret = scopedPosition namedScope (.literal (0 : Fin 1) true) :=
    (WrittenPosition.interpret_substitute oldPosition parameterScope cut).trans
      (WrittenPosition.interpret_scoped namedScope (.literal (0 : Fin 1) true))
  calc
    newPosition.interpret.apply site = (scopedPosition namedScope (.literal (0 : Fin 1) true)).apply site :=
      congrArg (fun map : Map parameterContext Interval => map.apply site) interpreted
    _ = DimensionCode.toInterval.apply (DimensionCode.fromInterval.apply site.2) := rfl
    _ = site.2 := DimensionCode.denote_reflect _
    _ = intervalEndpoint side := by cases side <;> rfl

theorem transferred_face_rechecks :
    (newFace.enter (assigned.pull (CubeSub.close true))).isSome = true ∧
    (newFace.enter (assigned.pull (CubeSub.close false))).isSome = false := by
  decide +kernel

theorem open_face_inactive : (newFace.enter assigned).isSome = false := by
  decide +kernel

theorem no_scoped_face (expression : Dimension parameterScope.dimensionCount) :
    DependentKan.Exterior.scoped parameterScope expression ≠ newFace.interpret := by
  intro same
  let high := parameterContext.restrict openSite (CubeSub.close true)
  let low := parameterContext.restrict openSite (CubeSub.close false)
  have present : newFace.interpret.face.holds high :=
    (WrittenFace.enter_iff newFace (assigned.pull (CubeSub.close true))).mp transferred_face_rechecks.1
  have forExpression : (parameterScope.faceOfExpression expression).holds high :=
    Eq.mpr (congrArg (fun face : DependentKan.Exterior parameterContext => face.face.holds high) same) present
  have noNames : parameterScope.dimensionSub high = parameterScope.dimensionSub low :=
    funext fun index => index.elim0
  change (DimensionCode.ofExpression (expression.subst (parameterScope.dimensionSub high))).val.erase.holds [] =
    true at forExpression
  rw [noNames] at forExpression
  have visible : newFace.interpret.face.holds low :=
    Eq.mp (congrArg (fun face : DependentKan.Exterior parameterContext => face.face.holds low) same)
      (show (parameterScope.faceOfExpression expression).holds low from forExpression)
  have accepted := (WrittenFace.enter_iff newFace (assigned.pull (CubeSub.close false))).mpr visible
  exact Bool.noConfusion (transferred_face_rechecks.2.symm.trans accepted)

end ParameterGeometryExample

end NatCubical.Glue.Sections.ReflectedTelescope
