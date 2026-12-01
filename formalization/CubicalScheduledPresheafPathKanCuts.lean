import CubicalPresheafPathKan
import CubicalHeterogeneousPathCuts

namespace NatCubical.Glue.Sections.ScheduledPathKanCuts

open BoundSides (CubeSub Dimension)

universe u

variable {base context family : Presheaf.{u}} {over : Map family context}
  {data : PathLine base over} {d : Nat}

abbrev PathBox (data : PathLine base over) (d : Nat) := Box data.displayed.projection d

/-- Independently scheduled cap and whole-wall computations, each
    certified against the same actual checked box. -/
structure PathBoxFields (box : PathBox data d) where
  cap : ReadyCuts.Rooted {value : data.displayed.total.At d // value = box.cap}
  side : ReadyCuts.Rooted {value : Wall data.displayed.total box.extent // value = box.side}

def PathBoxFields.ofBox (box : PathBox data d) : PathBoxFields box :=
  ⟨.atom ⟨box.cap, rfl⟩, .atom ⟨box.side, rfl⟩⟩

private def install (box : PathBox data d)
    (cap : {value : data.displayed.total.At d // value = box.cap})
    (side : {value : Wall data.displayed.total box.extent // value = box.side}) :
    PathBox data d where
  parameter := box.parameter
  extent := box.extent
  cap := cap.val
  side := side.val
  capAt := cap.property.symm ▸ box.capAt
  sideAt := side.property.symm ▸ box.sideAt
  lower := by
    rw [cap.property, side.property]
    exact box.lower

/-- The result node invokes the actual PathP Kan construction on the
    read cap and whole wall. There is no requirement that the extent
    be full at the generic cube. -/
def composeGraph {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent) :
    ReadyCuts.Rooted (data.Member box.upper) :=
  fields.cap.map₂ fields.side fun cap side => data.composeMember (install box cap side) ambient allowed

private theorem installed_member {box : PathBox data d}
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (cap : {value : data.displayed.total.At d // value = box.cap})
    (side : {value : Wall data.displayed.total box.extent // value = box.side}) :
    (show data.Member box.upper from data.composeMember (install box cap side) ambient allowed) =
      data.composeMember box ambient allowed := by
  obtain ⟨cap, equalCap⟩ := cap
  obtain ⟨side, equalSide⟩ := side
  cases equalCap
  cases equalSide
  rfl

theorem composeGraph_canonical {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent) :
    (composeGraph fields ambient allowed).canonical = data.composeMember box ambient allowed := by
  unfold composeGraph
  erw [ReadyCuts.Rooted.canonical_map₂]
  exact installed_member ambient allowed _ _

/-- The typed continuation is a separate compiled dependency. Its
    variable has the actual upper path fibre of the original input. -/
def cutGraph {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (body : ReadyCuts.Rooted (data.Member box.upper → result)) : ReadyCuts.Rooted result :=
  (composeGraph fields ambient allowed).map₂ body (fun value continuation => continuation value)

theorem cutGraph_canonical {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (body : ReadyCuts.Rooted (data.Member box.upper → result)) :
    (cutGraph fields ambient allowed body).canonical = body.canonical (data.composeMember box ambient allowed) := by
  simp only [cutGraph, ReadyCuts.Rooted.canonical_map₂, composeGraph_canonical]

theorem cutGraph_terminal {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (body : ReadyCuts.Rooted (data.Member box.upper → result))
    {state : ReadyCuts.State (cutGraph fields ambient allowed body).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (cutGraph fields ambient allowed body).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := cutGraph fields ambient allowed body
    (state.values graph.root).map (cast graph.resultType) =
      some (body.canonical (data.composeMember box ambient allowed)) :=
  ((cutGraph fields ambient allowed body).terminal_value reachable terminal).trans
    (congrArg some (cutGraph_canonical fields ambient allowed body))

theorem composedEndpoint {box : PathBox data d}
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (side : Bool) :
    (data.composeMember box ambient allowed).evaluate (if side then .top else .bottom) =
      (data.endpoint side).apply box.upper :=
  (data.composeMember box ambient allowed).evaluate_endpoint side

private theorem sigmaSecond {index : Type u} {fibre : index → Type u} {first next : Sigma fibre}
    (equal : first = next) : HEq first.2 next.2 := by
  cases equal
  rfl

theorem composeMember_reindex {box : PathBox data d}
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) :
    HEq ((data.composeMember box ambient allowed).restrict sub)
      (data.composeMember (box.pull sub) ambient (Cofibrations.original.pull allowed sub)) :=
  sigmaSecond ((data.kan ambient).natural box allowed sub)

namespace SyntacticCut

open NatCubical.DependentVectors.HeterogeneousPathCuts

/-- An explicit readback into a checked syntax signature links the
    presheaf operation to the existing heterogeneous path-cut
    scheduler. The readback is supplied, not inferred from the type. -/
def compile {base context family : Presheaf.{0}} {over : Map family context}
    {data : PathLine base over} {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (readback : data.Member box.upper → signature.Path) (body : Batch (signature :: scope) requests) :
    ReadyCuts.Rooted (NormalBatch scope requests) :=
  cutGraph fields ambient allowed ((body.compile scope).map fun continuation path =>
    continuation (Assignment.extend PathHead.hyp (.ready (readback path))))

theorem compile_canonical {base context family : Presheaf.{0}} {over : Map family context}
    {data : PathLine base over} {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (readback : data.Member box.upper → signature.Path) (body : Batch (signature :: scope) requests) :
    (compile fields ambient allowed readback body).canonical =
      body.eliminate (Assignment.extend PathHead.hyp (.ready (readback (data.composeMember box ambient allowed)))) := by
  simp only [compile, cutGraph_canonical, ReadyCuts.Rooted.canonical_map, Batch.compile_canonical]

theorem compile_terminal {base context family : Presheaf.{0}} {over : Map family context}
    {data : PathLine base over} {box : PathBox data d} (fields : PathBoxFields box)
    (ambient : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)
    (readback : data.Member box.upper → signature.Path) (body : Batch (signature :: scope) requests)
    {graph : ReadyCuts.Rooted (NormalBatch scope requests)}
    (compiled : graph = compile fields ambient allowed readback body)
    {state : ReadyCuts.State graph.program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial graph.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values graph.root).map (cast graph.resultType) =
      some (body.eliminate (Assignment.extend PathHead.hyp (.ready (readback (data.composeMember box ambient allowed))))) :=
  (graph.terminal_value reachable terminal).trans (congrArg some
    ((congrArg ReadyCuts.Rooted.canonical compiled).trans (compile_canonical fields ambient allowed readback body)))

end SyntacticCut

namespace Graded

private abbrev appendDiscrete (base : Presheaf.{0}) (payload : Type) : Presheaf.{0} where
  At d := base.At d × payload
  restrict value sub := (base.restrict value.1 sub, value.2)
  identity value := Prod.ext (base.identity value.1) rfl
  compose value first next := Prod.ext (base.compose value.1 first next) rfl
  congruent := by
    intro d e value first next same
    exact Prod.ext (base.congruent value.1 same) rfl

private abbrev product (left right : Presheaf.{0}) : Presheaf.{0} where
  At d := left.At d × right.At d
  restrict value sub := (left.restrict value.1 sub, right.restrict value.2 sub)
  identity value := Prod.ext (left.identity value.1) (right.identity value.2)
  compose value first next := Prod.ext (left.compose value.1 first next) (right.compose value.2 first next)
  congruent := by
    intro d e value first next same
    exact Prod.ext (left.congruent value.1 same) (right.congruent value.2 same)

private def projection (base : Presheaf.{0}) (fibres : Nat → Type) :
    Map (appendDiscrete base (Sigma fibres)) (appendDiscrete base Nat) where
  apply value := (value.1, value.2.1)
  natural _ _ := rfl

/-- The fibre varies with the discrete grade. Composition transports
    the actual payload over the chosen upper base coordinate. -/
private def kan (base : Presheaf.{0}) (fibres : Nat → Type) :
    Kan Cofibrations.original (projection base fibres) where
  compose box _ := (box.upper.1, box.cap.2)
  atUpper box _ := by
    have same := congrArg (fun point : (appendDiscrete base Nat).At _ => point.2) box.capAt
    exact Prod.ext rfl same
  natural box _ sub := by
    have same := congrArg (fun point : (appendDiscrete base Nat).At _ => point.1)
      (Box.end_restrict box.parameter sub true)
    exact Prod.ext same rfl
  full box _ active := by
    have onBase := congrArg Prod.fst (box.sideAt CubeSub.identity active)
    rw [cube_lift_identity, (appendDiscrete base Nat).identity] at onBase
    have payload := congrArg Prod.snd (box.lower CubeSub.identity active)
    exact Prod.ext (congrArg (fun point => base.restrict point (CubeSub.close true)) onBase).symm payload.symm

namespace Example

private abbrev interval : Presheaf.{0} := representable 1
private abbrev square : Presheaf.{0} := product interval interval
private abbrev vector (n : Nat) := Fin n → Nat
private abbrev payload := Sigma vector
private abbrev parameters : Presheaf.{0} := appendDiscrete interval payload
private abbrev vectorBase : Presheaf.{0} := appendDiscrete square Nat
private abbrev vectorTotal : Presheaf.{0} := appendDiscrete square payload
private def vectorProjection : Map vectorTotal vectorBase := projection square vector

private def pathAxis (d : Nat) : interval.At (d+1) :=
  Quot.mk _ (fun _ => .literal 0 true)

private def endAxis (d : Nat) (side : Bool) : interval.At d :=
  Quot.mk _ (fun _ => if side then .top else .bottom)

private theorem axis_natural (sub : CubeSub d e) :
    interval.restrict (pathAxis d) sub.lift = pathAxis e := rfl

private theorem axis_endpoint (d : Nat) (side : Bool) :
    interval.restrict (pathAxis d) (CubeSub.close side) = endAxis d side := rfl

private theorem endAxis_natural (side : Bool) (sub : CubeSub d e) :
    interval.restrict (endAxis d side) sub = endAxis e side := by cases side <;> rfl

private def pathData : PathLine parameters vectorProjection where
  line {d} p := ((interval.restrict p.1 CubeSub.weaken, pathAxis d), p.2.1)
  natural p sub := Prod.ext
    (Prod.ext (restrict_weaken_lift interval p.1 sub) (axis_natural sub)) rfl
  endpoint side :=
    ⟨fun {d} p => ((p.1, endAxis d side), p.2), fun _ sub =>
      Prod.ext (Prod.ext rfl (endAxis_natural side sub)) rfl⟩
  endpoint_at side p := Prod.ext
    (Prod.ext (restrict_weaken_close interval p.1 side).symm (axis_endpoint _ side).symm) rfl

private def sectionAt {d : Nat} (p : parameters.At d) : pathData.displayed.total.At d :=
  ⟨p, ⟨( (interval.restrict p.1 CubeSub.weaken, pathAxis d), p.2), rfl,
    fun side => Prod.ext
      (Prod.ext (restrict_weaken_close interval p.1 side) (axis_endpoint _ side)) rfl⟩⟩

-- The first ambient coordinate moves along the composition dimension;
-- the second records the actual path parameter.
private def tube : parameters.At 2 :=
  ⟨pathAxis 1, 2, fun i => if i.val = 0 then 3 else 7⟩

private def extent : Extent 1 := Extent.newest 0 false

private def walls : Wall pathData.displayed.total extent where
  value sub _ := pathData.displayed.total.restrict (sectionAt tube) sub.lift
  natural sub next _ _ := by
    rw [pathData.displayed.total.compose, CubeSub.lift_compose]
  congruent same _ _ := pathData.displayed.total.congruent _ same.lift

private def tubeBox : PathBox pathData 1 where
  parameter := tube
  extent := extent
  cap := pathData.displayed.total.restrict (sectionAt tube) (CubeSub.close false)
  side := walls
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := (Box.end_restrict (sectionAt tube) sub false).symm

private theorem allowed : Cofibrations.original.allows tubeBox.extent := Extent.newest_allowed 0 false
private def fieldGraph : PathBoxFields tubeBox := PathBoxFields.ofBox tubeBox
private def vectorKan : Kan Cofibrations.original vectorProjection := kan square vector

private def readVector : ReadyCuts.Rooted (pathData.Member tubeBox.upper → payload) :=
  .atom fun path => (path.evaluate (.literal 0 true)).2

private def selected : ReadyCuts.Rooted payload := cutGraph fieldGraph vectorKan allowed readVector

theorem properRetainedWall : ¬ tubeBox.extent.holds CubeSub.identity := by
  intro impossible
  have rejects := (Extent.newest_holds false (CubeSub.identity : CubeSub 1 1)).mp impossible
  change false = true at rejects
  cases rejects

theorem hasActualWall : tubeBox.extent.holds (CubeSub.close (d := 0) false) :=
  Extent.newest_close_active 0 false

/-- A non-full exterior box in an actual dependent vector family:
    the selected canonical vector has the original grade and payload. -/
theorem selectedVector : selected.canonical = tube.2 := by
  unfold selected
  rw [cutGraph_canonical]
  unfold readVector
  rw [ReadyCuts.Rooted.canonical_atom]
  rfl

#guard selected.canonical.1 == 2
#guard match selected.canonical with
  | ⟨2, entries⟩ => entries ⟨1, by decide⟩ == 7
  | _ => false

theorem baseMoves :
    (pathData.line (parameters.restrict tube (CubeSub.close false))).1.1 ≠
      (pathData.line tubeBox.upper).1.1 := by
  intro equal
  let seesTop (value : interval.At 2) := (representableFaceTest (.literal 0 true)).exposed value
  have impossible := congrArg seesTop equal
  change false = true at impossible
  cases impossible

open NatCubical.DependentVectors
open NatCubical.DependentVectors.HeterogeneousPathCuts (Signature Batch NormalBatch Request)

private theorem actualPayload (value : pathData.Member tubeBox.upper) : value.value.2 = tube.2 :=
  congrArg (fun point : vectorTotal.At 1 => point.2) (value.endpoint false)

private def gradeTwo (value : payload) (grade : value.1 = 2) : vector 2 :=
  fun i => value.2 (Fin.cast grade.symm i)

private theorem gradeTwo_payload {value : payload} (equal : value = tube.2) :
    gradeTwo value (congrArg Sigma.fst equal) = tube.2.2 := by
  cases equal
  rfl

private def quoteNat {d : Nat} : Nat → NatIndex [] d
  | 0 => natZero
  | n+1 => natSucc (quoteNat n)

private def two {d : Nat} : NatIndex [] d := natSucc (natSucc natZero)

private def vectorTerm (value : vector 2) (d : Nat) : LocalTerm [] d [] (.vec two) :=
  .cons (.inherited (.base (quoteNat (value 0))))
    (.cons (.inherited (.base (quoteNat (value 1)))) (.inherited Term.nil))

private def declarations : PathBoundary ([] : LocalContext [] 2) (.vec two) :=
  ⟨fun side => (vectorTerm tube.2.2 2).reindex (CubeSub.close side)⟩

private def vectorSignature : Signature := ⟨[], 1, [], .vec two, declarations⟩

private def reifyMember (value : pathData.Member tubeBox.upper) : vectorSignature.Path where
  line := vectorTerm (gradeTwo value.value.2 (congrArg Sigma.fst (actualPayload value))) 2
  endpointEq side := by
    change LocalDirectedConversion
      ((vectorTerm (gradeTwo value.value.2 (congrArg Sigma.fst (actualPayload value))) 2).reindex
        (CubeSub.close side)) ((vectorTerm tube.2.2 2).reindex (CubeSub.close side))
    rw [gradeTwo_payload (actualPayload value)]
    exact .refl _

private def natLocalLine : LocalTerm [] 1 [] (.base .nat) := .inherited (.base natZero)

private def natBoundary : PathBoundary ([] : LocalContext [] 1) (.base .nat) :=
  ⟨fun side => natLocalLine.reindex (CubeSub.close side)⟩

private def natSignature : Signature := ⟨[], 0, [], .base .nat, natBoundary⟩

private def natPath : natSignature.Path := ⟨natLocalLine, fun _ => .refl _⟩

private def signedArgument : Dimension vectorSignature.dims := .literal (show Fin 1 from 0) true

private def questions : List Request := [⟨vectorSignature, signedArgument⟩, ⟨natSignature, .bottom⟩]

private def body : Batch [vectorSignature] questions :=
  let read : HeterogeneousPathCuts.PathTerm [vectorSignature] vectorSignature := .hyp .here
  .use read signedArgument (.use (.abs natPath) .bottom .nil)

private def heterogeneousResult : ReadyCuts.Rooted (NormalBatch [] questions) :=
  SyntacticCut.compile fieldGraph vectorKan allowed reifyMember body

private def sameVectorCode : NormalBatch [] questions → Bool
  | .cons (.computed term _) _ =>
    checkLocalDirectedConversion term ((vectorTerm tube.2.2 2).reindex (pathArgument signedArgument))
  | .cons (.neutral _ _) _ => false

#guard sameVectorCode heterogeneousResult.canonical

end Example

end Graded

end NatCubical.Glue.Sections.ScheduledPathKanCuts
