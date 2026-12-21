import CubicalSignatureNativeBooleanAdjoinedGraph

namespace NatCubical.Glue.Sections.SignatureNativeBooleanPathChoice

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeBooleanPathBodyGraph (tablePaths)
open SignatureNativePrefixProductBinderSections (curryMap)
open SmallDisplayedProducts (fibrant encodeMap decodeMap)
open Russell.UATransport (intervalProduct intervalEndpoint)
open VertexLabelKernel (Vertex evaluate pre evaluate_subst pre_congruent)

noncomputable section
set_option maxHeartbeats 700000

variable {Q A : Presheaf.{1}} (U : Fibrant.{1,0} A)

abbrev Body := tablePaths U.family.total
abbrev Compact := fibrant U (Body U)

variable (parameter : Map Q A)

private def forget : Map (intervalProduct Q) Q := ⟨Prod.fst, fun _ _ => rfl⟩
private abbrev chart := forget.thenMap parameter
private abbrev Open := U.family.projection.pullback (chart parameter)

private def atVertex (position : (representable 1).At d) (vertex : Vertex d) : Bool :=
  Quot.lift (fun sub : CubeSub 1 d => evaluate vertex (sub 0))
    (fun _ _ agrees => congrArg (fun vertices => vertices 0) (pre_congruent agrees vertex)) position

private theorem atVertex_natural (position : (representable 1).At d) (sub : CubeSub d e) (vertex : Vertex e) :
    atVertex ((representable 1).restrict position sub) vertex = atVertex position (pre sub vertex) := by
  induction position using Quot.ind with
  | mk name => exact evaluate_subst (name 0) sub vertex

private theorem atVertex_endpoint (side : Bool) (vertex : Vertex d) : atVertex (intervalEndpoint side) vertex = side := by
  cases side <;> rfl

def readBody (sectionValue : Map Q (Compact U).family.total)
    (over : sectionValue.thenMap (Compact U).family.projection = parameter) : Map (Open U parameter) (Body U).family.total where
  apply point := DependentProduct.evaluate ((encodeMap U.family (Body U).family).apply (sectionValue.apply point.val.1.1))
    point.val.2 (point.property.trans (congrArg (fun map => map.apply point.val.1.1) over).symm)
  natural point sub := by
    let named := sectionValue.thenMap (encodeMap U.family (Body U).family)
    let value := named.apply point.val.1.1
    let arg := point.val.2
    have fit : U.family.projection.apply arg = value.1 :=
      point.property.trans (congrArg (fun map => map.apply point.val.1.1) over).symm
    have moved : U.family.projection.apply (U.family.total.restrict arg sub) =
        ((DependentProduct.displayed U.family.projection (Body U).family.projection).total.restrict value sub).1 :=
      (U.family.projection.natural arg sub).symm.trans (congrArg (A.restrict · sub) fit)
    exact (DependentProduct.evaluate_natural value arg fit sub moved).trans
      (DependentProduct.evaluate_eq (named.natural point.val.1.1 sub) rfl moved _)

private theorem readBody_over (sectionValue : Map Q (Compact U).family.total)
    (over : sectionValue.thenMap (Compact U).family.projection = parameter) (point : (Open U parameter).At d) :
    ((readBody U parameter sectionValue over).apply point).1 = point.val.2 :=
  DependentProduct.evaluate_at (b := (Body U).family.projection) _ _ _

variable (first next : Map Q (Compact U).family.total)
  (firstOver : first.thenMap (Compact U).family.projection = parameter)
  (nextOver : next.thenMap (Compact U).family.projection = parameter)

/-- Interpolate the entire table at each vertex. Either table is
queried at the very same actual dependent argument. -/
def blendBody : Map (Open U parameter) (Body U).family.total where
  apply point := ⟨point.val.2, fun vertex =>
    if atVertex point.val.1.2 vertex then ((readBody U parameter next nextOver).apply point).2 vertex
    else ((readBody U parameter first firstOver).apply point).2 vertex⟩
  natural point sub := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext vertex
    have lhs := congrArg (fun value : (Body U).family.total.At _ => value.2 vertex)
      ((readBody U parameter first firstOver).natural point sub)
    have rhs := congrArg (fun value : (Body U).family.total.At _ => value.2 vertex)
      ((readBody U parameter next nextOver).natural point sub)
    change (if atVertex point.val.1.2 (pre sub vertex) then _ else _) =
      (if atVertex ((representable 1).restrict point.val.1.2 sub) vertex then _ else _)
    rw [atVertex_natural]
    split <;> assumption

theorem blendBody_of_equal {d : Nat} (point : (Open U parameter).At d)
    (agrees : (readBody U parameter first firstOver).apply point = (readBody U parameter next nextOver).apply point) :
    (blendBody U parameter first next firstOver nextOver).apply point = (readBody U parameter first firstOver).apply point := by
  refine Sigma.ext (readBody_over U parameter first firstOver point).symm (heq_of_eq ?_)
  funext vertex
  change (if atVertex point.val.1.2 vertex then ((readBody U parameter next nextOver).apply point).2 vertex
    else ((readBody U parameter first firstOver).apply point).2 vertex) = _
  rw [← agrees]
  split <;> rfl

private abbrev blendOver : (blendBody U parameter first next firstOver nextOver).thenMap (Body U).family.projection =
    U.family.projection.pullbackForget (chart parameter) := rfl

def interpolate : Map (intervalProduct Q) (Compact U).family.total :=
  (curryMap U.family.projection (Body U).family.projection (chart parameter)
    (blendBody U parameter first next firstOver nextOver) (blendOver U parameter first next firstOver nextOver)).thenMap
    (decodeMap U.family (Body U).family)

theorem interpolate_over : (interpolate U parameter first next firstOver nextOver).thenMap (Compact U).family.projection =
    chart parameter := rfl

private def atEnd (Q : Presheaf.{1}) (side : Bool) : Map Q (intervalProduct Q) where
  apply point := (point, intervalEndpoint side)
  natural _ sub := Prod.ext rfl (by cases side <;> rfl)

private theorem readBody_probe (sectionValue : Map Q (Compact U).family.total)
    (over : sectionValue.thenMap (Compact U).family.projection = parameter)
    (point : Q.At d) (sub : CubeSub d e) (argument : U.family.total.At e) (position : (representable 1).At e)
    (fit : U.family.projection.apply argument = A.restrict (sectionValue.apply point).1 sub)
    (fits : U.family.projection.apply argument = parameter.apply (Q.restrict point sub)) :
    (readBody U parameter sectionValue over).apply ⟨((Q.restrict point sub, position), argument), fits⟩ =
      ((encodeMap U.family (Body U).family).apply (sectionValue.apply point)).2.apply sub argument fit := by
  let named := sectionValue.thenMap (encodeMap U.family (Body U).family)
  let value := named.apply point
  have moved : U.family.projection.apply argument = A.restrict value.1 (sub.thenDo CubeSub.identity) :=
    fit.trans (congrArg (A.restrict value.1) (cube_right_identity sub).symm)
  have actual : U.family.projection.apply argument = (named.apply (Q.restrict point sub)).1 :=
    fits.trans (congrArg (fun map => map.apply (Q.restrict point sub)) over).symm
  change DependentProduct.evaluate (named.apply (Q.restrict point sub)) argument actual = value.2.apply sub argument fit
  refine (DependentProduct.evaluate_eq (named.natural point sub).symm rfl actual fit).trans ?_
  have agrees : CubeEquivalent (sub.thenDo CubeSub.identity) sub := by
    rw [cube_right_identity]
    intro name valuation
    rfl
  exact value.2.congruent agrees argument moved fit

private def sectionAt (side : Bool) : Map Q (Compact U).family.total := if side then next else first

include firstOver nextOver in
private theorem sectionAt_over (side : Bool) :
    (sectionAt U first next side).thenMap (Compact U).family.projection = parameter := by
  cases side
  · exact firstOver
  · exact nextOver

theorem interpolate_endpoint (side : Bool) : (atEnd Q side).thenMap (interpolate U parameter first next firstOver nextOver) =
    sectionAt U first next side := by
  apply Map.equal_of_apply_eq
  intro d point
  let selected := sectionAt U first next side
  let value := (encodeMap U.family (Body U).family).apply (selected.apply point)
  let curried := curryMap U.family.projection (Body U).family.projection (chart parameter)
    (blendBody U parameter first next firstOver nextOver) (blendOver U parameter first next firstOver nextOver)
  have base : parameter.apply point = value.1 :=
    (congrArg (fun map => map.apply point) (sectionAt_over U parameter first next firstOver nextOver side)).symm
  have compared : curried.apply (point, intervalEndpoint side) = value := by
    refine Sigma.ext base (DependentProduct.Section.dependent_ext base ?_)
    intro e sub arg before after
    have real : U.family.projection.apply arg = parameter.apply (Q.restrict point sub) :=
      before.trans (parameter.natural point sub)
    let input : (Open U parameter).At e :=
      ⟨((Q.restrict point sub, (representable 1).restrict (intervalEndpoint side) sub), arg), real⟩
    have localRead := readBody_probe U parameter selected (sectionAt_over U parameter first next firstOver nextOver side)
      point sub arg input.val.1.2 after real
    refine Eq.trans ?_ localRead
    change (blendBody U parameter first next firstOver nextOver).apply input =
      (readBody U parameter selected (sectionAt_over U parameter first next firstOver nextOver side)).apply input
    refine Sigma.ext (readBody_over U parameter selected _ input).symm (heq_of_eq ?_)
    funext vertex
    change (if atVertex ((representable 1).restrict (intervalEndpoint side) sub) vertex then _ else _) = _
    rw [atVertex_natural, atVertex_endpoint]
    cases side <;> rfl
  exact (congrArg (decodeMap U.family (Body U).family).apply compared).trans
    (SmallDisplayedProducts.decodeMap_encodeMap _ _ _)

private def generic (point : Q.At d) : (intervalProduct Q).At (d+1) :=
  (Q.restrict point CubeSub.weaken, Quot.mk _ (fun _ => .literal 0 true))

/-- A natural cubical line of whole compact sections, with both
literal endpoint maps and stationary parameters. -/
def choiceLine : NamedLine Q (Compact U).family.total where
  value point := (interpolate U parameter first next firstOver nextOver).apply (generic point)
  natural point sub :=
    ((interpolate U parameter first next firstOver nextOver).natural (generic point) sub.lift).trans
      (congrArg (interpolate U parameter first next firstOver nextOver).apply
        (Prod.ext (restrict_weaken_lift Q point sub) rfl))
  endpoint := sectionAt U first next
  end_at point side :=
    ((interpolate U parameter first next firstOver nextOver).natural (generic point) (CubeSub.close side)).trans
      ((congrArg (interpolate U parameter first next firstOver nextOver).apply
        (Prod.ext (restrict_weaken_close Q point side) (by cases side <;> rfl))).trans
        (congrArg (fun map => map.apply point) (interpolate_endpoint U parameter first next firstOver nextOver side)))

theorem choiceLine_over (point : Q.At d) :
    (Compact U).family.projection.apply ((choiceLine U parameter first next firstOver nextOver).value point) =
      A.restrict (parameter.apply point) CubeSub.weaken :=
  parameter.natural point CubeSub.weaken |>.symm

abbrev forgetDirection (sub : CubeSub (d+1) e) : CubeSub d e := CubeSub.weaken.thenDo sub

/-- Equality of the two old body reads at any signed probe forces
the corresponding new entire body table to be stationary. -/
theorem choiceLine_stationary_probe (point : Q.At d) (sub : CubeSub (d+1) e) (argument : U.family.total.At e)
    (atLine : U.family.projection.apply argument = A.restrict
      ((choiceLine U parameter first next firstOver nextOver).value point).1 sub)
    (atFirst : U.family.projection.apply argument = A.restrict (first.apply point).1 (forgetDirection sub))
    (atNext : U.family.projection.apply argument = A.restrict (next.apply point).1 (forgetDirection sub))
    (same : ((encodeMap U.family (Body U).family).apply (first.apply point)).2.apply (forgetDirection sub) argument atFirst =
      ((encodeMap U.family (Body U).family).apply (next.apply point)).2.apply (forgetDirection sub) argument atNext) :
    ((encodeMap U.family (Body U).family).apply ((choiceLine U parameter first next firstOver nextOver).value point)).2.apply
      sub argument atLine = ((encodeMap U.family (Body U).family).apply (first.apply point)).2.apply (forgetDirection sub) argument atFirst := by
  let site := generic point
  let moved := (intervalProduct Q).restrict site sub
  have fits : U.family.projection.apply argument = parameter.apply moved.1 :=
    atLine.trans (parameter.natural (Q.restrict point CubeSub.weaken) sub)
  let input : (Open U parameter).At e := ⟨(moved, argument), fits⟩
  have projects : moved.1 = Q.restrict point (forgetDirection sub) := Q.compose point CubeSub.weaken sub
  have landed : U.family.projection.apply argument = parameter.apply (Q.restrict point (forgetDirection sub)) :=
    fits.trans (congrArg parameter.apply projects)
  let oldInput : (Open U parameter).At e := ⟨((Q.restrict point (forgetDirection sub), moved.2), argument), landed⟩
  have inputEq : input = oldInput := Subtype.ext (Prod.ext (Prod.ext projects rfl) rfl)
  have firstRead := (congrArg (readBody U parameter first firstOver).apply inputEq).trans
    (readBody_probe U parameter first firstOver point (forgetDirection sub) argument moved.2 atFirst landed)
  have nextRead := (congrArg (readBody U parameter next nextOver).apply inputEq).trans
    (readBody_probe U parameter next nextOver point (forgetDirection sub) argument moved.2 atNext landed)
  let curried := curryMap U.family.projection (Body U).family.projection (chart parameter)
    (blendBody U parameter first next firstOver nextOver) (blendOver U parameter first next firstOver nextOver)
  have decoded := SmallDisplayedProducts.encodeMap_decodeMap U.family (Body U).family (curried.apply site)
  have sectionEq : ((encodeMap U.family (Body U).family).apply
      ((choiceLine U parameter first next firstOver nextOver).value point)).2 = (curried.apply site).2 :=
    eq_of_heq (Sigma.mk.inj decoded).2
  have selected := congrArg (fun row => row.apply sub argument atLine) sectionEq
  exact selected.trans ((blendBody_of_equal U parameter first next firstOver nextOver input
    (firstRead.trans (same.trans nextRead.symm))).trans firstRead)

end
end NatCubical.Glue.Sections.SignatureNativeBooleanPathChoice
