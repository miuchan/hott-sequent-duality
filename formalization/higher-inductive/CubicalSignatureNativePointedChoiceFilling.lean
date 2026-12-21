import CubicalSignatureAlgebraMapCubes
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativePointedChoiceFilling

open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (Parameters time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)

universe u

variable {S U V : Presheaf.{u}}

/-- A cube names a natural map on every source probe with the full parameter. -/
abbrev Cube (S U : Presheaf.{u}) (rank : Nat) := Map (Parameters S rank) U

def restrict {d e : Nat} (cube : Cube S U d) (sub : CubeSub d e) : Cube S U e :=
  (time S sub).thenMap cube

def maps (S U : Presheaf.{u}) : Presheaf.{u} where
  At := Cube S U
  restrict := restrict
  identity cube := by
    apply Map.equal_of_apply_eq
    rintro d ⟨argument, probe⟩
    exact congrArg (fun moved => cube.apply (argument, moved)) (congrArg (fun move => move.apply probe) (cubeMap_identity _))
  compose cube first next := by
    apply Map.equal_of_apply_eq
    rintro d ⟨argument, probe⟩
    exact congrArg (fun moved => cube.apply (argument, moved))
      (congrArg (fun move => move.apply probe) (cubeMap_compose first next)).symm
  congruent := by
    intro d e cube first next same
    apply Map.equal_of_apply_eq
    rintro r ⟨argument, probe⟩
    exact congrArg (fun moved => cube.apply (argument, moved)) (congrArg (fun move => move.apply probe) (cubeMap_congruent same))

def postcompose (S : Presheaf.{u}) (w : Map U V) : Map (maps S U) (maps S V) where
  apply cube := cube.thenMap w
  natural _ _ := rfl

section Lifts

variable (w : Map U V) {d : Nat} {face : Extent d} (goal : Cube S V d) (boundary : Partial (maps S U) face)
  (over : CubeLifting.OnCube (postcompose S w) goal boundary)

private abbrev named {d e : Nat} {T : Presheaf.{u}} (cube : Cube S T d) (probe : CubeSub d e) (site : S.At e) : T.At e :=
  cube.apply (site, Quot.mk _ probe)

private theorem syntaxEq {a b : Nat} {x y : CubeSub a b} (same : x = y) : CubeEquivalent x y :=
  fun name valuation => congrArg (fun move => (move name).erase.eval valuation) same

private def evaluated {e : Nat} (probe : CubeSub d e) (site : S.At e) : Partial U (face.pull probe) where
  value sub active := named (boundary.value (probe.thenDo sub) active) CubeSub.identity (S.restrict site sub)
  natural sub next active after := by
    let p := probe.thenDo sub
    let cube := boundary.value p active
    let candidate := S.restrict site (sub.thenDo next)
    have assoc := cube_compose probe sub next
    have atNext : face.holds (p.thenDo next) := face.stable active next
    have comparison : restrict cube next = boundary.value (probe.thenDo (sub.thenDo next)) after :=
      (boundary.natural p next active atNext).trans (boundary.congruent (syntaxEq assoc) atNext after)
    refine (cube.natural (S.restrict site sub, genericCube _) next).trans ?_
    refine (congrArg (fun argument => cube.apply (argument, (representable _).restrict (genericCube _) next))
      (S.compose site sub next)).trans ?_
    exact (congrArg (fun probe => cube.apply (candidate, probe)) (Russell.generic_restrict next)).trans
      (congrArg (fun total => named total CubeSub.identity candidate) comparison)
  congruent := by
    intro f first next same active after
    exact (congrArg (fun cube => named cube CubeSub.identity (S.restrict site first))
      (boundary.congruent (same.before probe) active after)).trans
      (congrArg (named (boundary.value (probe.thenDo next) after) CubeSub.identity) (S.congruent site same))

include over in
private theorem evaluated_over {e : Nat} (probe : CubeSub d e) (site : S.At e) :
    CubeLifting.OnCube w (named goal probe site) (evaluated boundary probe site) := by
  intro f sub active
  have chosen := congrArg (fun cube : Cube S V f => named cube CubeSub.identity (S.restrict site sub))
    (over (probe.thenDo sub) active)
  exact chosen.trans ((congrArg (fun actual => named goal actual (S.restrict site sub)) (cube_right_identity (probe.thenDo sub))).trans
    (goal.natural (site, Quot.mk _ probe) sub).symm)

variable (uniform : UniformFillers (over := w) Cofibrations.original) (allowed : Cofibrations.original.allows face)

private def selected {e : Nat} (probe : CubeSub d e) (site : S.At e) :=
  uniform.lifts (face.pull probe) (Cofibrations.original.pull allowed probe) (named goal probe site)
    (evaluated boundary probe site) (evaluated_over w goal boundary over probe site)

private theorem lifts_eq {e : Nat} {p q : V.At e} {f g : Extent e} {a : Partial U f} {b : Partial U g}
    (bases : p = q) (faces : f = g) (walls : HEq a b)
    (first : Cofibrations.original.allows f) (next : Cofibrations.original.allows g)
    (firstOver : CubeLifting.OnCube w p a) (nextOver : CubeLifting.OnCube w q b) :
    (uniform.lifts f first p a firstOver).value = (uniform.lifts g next q b nextOver).value := by
  cases bases
  cases faces
  cases walls
  rfl

private theorem selected_congruent {e : Nat} {before after : CubeSub d e} (same : CubeEquivalent before after) (site : S.At e) :
    (selected w goal boundary over uniform allowed before site).value = (selected w goal boundary over uniform allowed after site).value := by
  have faces := Extent.pull_congruent_extent face same
  have walls : HEq (evaluated boundary before site) (evaluated boundary after site) :=
    Partial.values_heq faces fun {_} sub lo hi =>
      congrArg (fun cube => named cube CubeSub.identity (S.restrict site sub)) (boundary.congruent (same.after sub) lo hi)
  exact lifts_eq w uniform (congrArg (fun probe => goal.apply (site, probe)) (Quot.sound same)) faces walls
    (Cofibrations.original.pull allowed before) (Cofibrations.original.pull allowed after)
    (evaluated_over w goal boundary over before site) (evaluated_over w goal boundary over after site)

private theorem selected_natural {e f : Nat} (probe : CubeSub d e) (site : S.At e) (move : CubeSub e f) :
    U.restrict (selected w goal boundary over uniform allowed probe site).value move =
      (selected w goal boundary over uniform allowed (probe.thenDo move) (S.restrict site move)).value := by
  let part := evaluated boundary probe site
  let original := named goal probe site
  have oldFit : CubeLifting.OnCube w original part := evaluated_over w goal boundary over probe site
  have nextFit : CubeLifting.OnCube w (V.restrict original move) (part.pull move) :=
    fun further visible => (oldFit (move.thenDo further) visible).trans (V.compose original move further).symm
  have faces := Extent.pull_compose_extent face probe move
  have walls : HEq (part.pull move) (evaluated boundary (probe.thenDo move) (S.restrict site move)) := by
    apply Partial.values_heq faces
    intro g further old next
    exact (congrArg (fun cube => named cube CubeSub.identity (S.restrict site (move.thenDo further)))
      (boundary.congruent (syntaxEq (cube_compose probe move further).symm) old next)).trans
      (congrArg (named (boundary.value ((probe.thenDo move).thenDo further) next) CubeSub.identity) (S.compose site move further).symm)
  exact (uniform.natural (Cofibrations.original.pull allowed probe) original part oldFit move nextFit).trans
    (lifts_eq w uniform (goal.natural (site, Quot.mk _ probe) move) faces walls
      (Cofibrations.original.pull (Cofibrations.original.pull allowed probe) move)
      (Cofibrations.original.pull allowed (probe.thenDo move)) nextFit
      (evaluated_over w goal boundary over (probe.thenDo move) (S.restrict site move)))

private theorem selected_agrees {e : Nat} (probe : CubeSub d e) (active : face.holds probe) (site : S.At e) :
    (selected w goal boundary over uniform allowed probe site).value = named (boundary.value probe active) CubeSub.identity site := by
  let chosen := selected w goal boundary over uniform allowed probe site
  have visible : (face.pull probe).holds CubeSub.identity := by
    change face.holds (probe.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  exact ((U.identity chosen.value).symm.trans (chosen.agrees CubeSub.identity visible)).trans
    ((congrArg (fun cube => named cube CubeSub.identity (S.restrict site CubeSub.identity))
      (boundary.congruent (syntaxEq (cube_right_identity probe)) visible active)).trans
      (congrArg (named (boundary.value probe active) CubeSub.identity) (S.identity site)))

private theorem selected_pull {e f : Nat} (front : CubeSub d e) (probe : CubeSub e f) (site : S.At f)
    (moved : CubeLifting.OnCube (postcompose S w) (restrict goal front) (boundary.pull front)) :
    (selected w (restrict goal front) (boundary.pull front) moved uniform (Cofibrations.original.pull allowed front) probe site).value =
      (selected w goal boundary over uniform allowed (front.thenDo probe) site).value := by
  have faces := Extent.pull_compose_extent face front probe
  have walls : HEq (evaluated (boundary.pull front) probe site) (evaluated boundary (front.thenDo probe) site) := by
    apply Partial.values_heq faces
    intro g further old next
    exact congrArg (fun cube => named cube CubeSub.identity (S.restrict site further))
      (boundary.congruent (syntaxEq (cube_compose front probe further).symm) old next)
  exact lifts_eq w uniform rfl faces walls
    (Cofibrations.original.pull (Cofibrations.original.pull allowed front) probe)
    (Cofibrations.original.pull allowed (front.thenDo probe))
    (evaluated_over w (restrict goal front) (boundary.pull front) moved probe site)
    (evaluated_over w goal boundary over (front.thenDo probe) site)

def fill : Cube S U d where
  apply point := Quot.lift (fun probe => (selected w goal boundary over uniform allowed probe point.1).value)
    (fun _ _ same => selected_congruent w goal boundary over uniform allowed same point.1) point.2
  natural point sub := by
    rcases point with ⟨site, probe⟩
    induction probe using Quot.ind with
    | mk actual => exact selected_natural w goal boundary over uniform allowed actual site sub

theorem fill_over : (postcompose S w).apply (fill w goal boundary over uniform allowed) = goal := by
  apply Map.equal_of_apply_eq
  rintro e ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk actual => exact (selected w goal boundary over uniform allowed actual site).over

theorem fill_agrees {e : Nat} (sub : CubeSub d e) (active : face.holds sub) :
    restrict (fill w goal boundary over uniform allowed) sub = boundary.value sub active := by
  apply Map.equal_of_apply_eq
  rintro f ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk actual =>
    have visible := face.stable active actual
    exact (selected_agrees w goal boundary over uniform allowed (sub.thenDo actual) visible site).trans
      ((congrArg (fun cube => named cube CubeSub.identity site) (boundary.natural sub actual active visible)).symm.trans
        (congrArg (fun name => named (boundary.value sub active) name site) (cube_right_identity actual)))

theorem fill_natural {e : Nat} (sub : CubeSub d e)
    (moved : CubeLifting.OnCube (postcompose S w) (restrict goal sub) (boundary.pull sub)) :
    restrict (fill w goal boundary over uniform allowed) sub =
      fill w (restrict goal sub) (boundary.pull sub) moved uniform (Cofibrations.original.pull allowed sub) := by
  apply Map.equal_of_apply_eq
  rintro f ⟨site, probe⟩
  induction probe using Quot.ind with
  | mk actual => exact (selected_pull w goal boundary over uniform allowed sub actual site moved).symm

end Lifts

/-- The full cubical map presheaf inherits uniform lifting by evaluating
    the boundary at every generalized source argument and parameter. -/
def postcomposeUniform (S : Presheaf.{u}) (w : Map U V) (uniform : UniformFillers (over := w) Cofibrations.original) :
    UniformFillers (over := postcompose S w) Cofibrations.original where
  lifts _ allowed goal boundary over := ⟨fill w goal boundary over uniform allowed,
    fill_over w goal boundary over uniform allowed, fill_agrees w goal boundary over uniform allowed⟩
  natural allowed goal boundary over sub next := fill_natural w goal boundary over uniform allowed sub next

section Choices

variable (S : Presheaf.{u}) (w : Map U V) {E : Presheaf.{u}} (condition : Map E (maps S V))

/-- Choose a lift of the prescribed entire map at each external parameter. -/
abbrev choices := (postcompose S w).pullback condition

abbrev choiceProjection := (postcompose S w).pullbackProjection condition

abbrev readChoice (value : (choices S w condition).At d) : Cube S U d := value.val.2

theorem readChoice_exact (value : (choices S w condition).At d) :
    (readChoice S w condition value).thenMap w = condition.apply value.val.1 := value.property

def choiceUniform (uniform : UniformFillers (over := w) Cofibrations.original) :
    UniformFillers (over := choiceProjection S w condition) Cofibrations.original :=
  (postcomposeUniform S w uniform).pullback condition

def choiceContracted (uniform : UniformFillers (over := w) Cofibrations.original) : ContractedFibres (choiceProjection S w condition) :=
  (choiceUniform S w condition uniform).contractedFibres

end Choices

end NatCubical.Glue.Sections.SignatureNativePointedChoiceFilling
