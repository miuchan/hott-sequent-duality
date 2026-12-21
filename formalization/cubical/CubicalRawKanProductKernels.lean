import CubicalRawKanKernel
import CubicalCheckedPiComposition
import CubicalCheckedSigmaComposition

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel

open ScheduledRussellProducts (Small)
open BoundSides (CubeSub)
open JudgementCompiler (ValueAt)

variable {base : Presheaf.{0}} (domain : Small base) (codomain : Small domain.family.total)

section Pi

variable (box : DependentProduct.ProductBox domain.family.projection codomain.family.projection d)
  (allowed : Cofibrations.original.allows box.extent)
  (arg : domain.family.total.At d) (atUpper : domain.family.projection.apply arg = box.upper)

def piArgumentGraph :
    ReadyCuts.Rooted (ValueAt (family := domain.family.total)
      (DependentProduct.argumentLine domain.kan box arg atUpper)) :=
  (ReadyCuts.Rooted.atom (⟨arg, rfl⟩ : ValueAt (family := domain.family.total) arg)).map fun picked =>
    ⟨DependentProduct.argumentLine domain.kan box picked.val ((congrArg domain.family.projection.apply
        picked.property).trans atUpper), by
      obtain ⟨_, rfl⟩ := picked
      rfl⟩

/-- Evaluate the actual cap and whole side along the recorded backwards
argument filler. The certified box retains the same argument in its upper fibre. -/
def piBoxGraph :
    ReadyCuts.Rooted {evaluated : Box codomain.family.projection d //
      evaluated = DependentProduct.codomainBox domain.kan box arg atUpper} :=
  (piArgumentGraph domain codomain box arg atUpper).map fun line =>
    let named := (congrArg domain.family.projection.apply line.property).trans
      (domain.kan.lineBackwardFill_at box.parameter arg atUpper)
    ⟨DependentProduct.evaluateBox box line.val named, DependentProduct.evaluateBox_eq box line.property _ _⟩

def piGraph :
    ReadyCuts.Rooted {value : codomain.family.total.At d // codomain.family.projection.apply value = arg} :=
  (piBoxGraph domain codomain box arg atUpper).map fun evaluated =>
    let permission := evaluated.property.symm ▸ allowed
    ⟨codomain.kan.compose evaluated.val permission,
      (codomain.kan.atUpper evaluated.val permission).trans
        ((congrArg Box.upper evaluated.property).trans (domain.kan.lineBackwardFill_upper box.parameter arg atUpper))⟩

theorem piGraph_canonical :
    (piGraph domain codomain box allowed arg atUpper).canonical.val =
      DependentProduct.pointwise domain.kan codomain.kan box allowed arg atUpper := by
  unfold piGraph
  rw [ReadyCuts.Rooted.canonical_map]
  exact codomain.kan.compose_equal (piBoxGraph domain codomain box arg atUpper).canonical.property _ _

theorem piGraph_terminal
    {state : ReadyCuts.State (piGraph domain codomain box allowed arg atUpper).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (piGraph domain codomain box allowed arg atUpper).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := piGraph domain codomain box allowed arg atUpper
    ((state.values graph.root).map (cast graph.resultType)).map Subtype.val =
      some (DependentProduct.pointwise domain.kan codomain.kan box allowed arg atUpper) := by
  intro graph
  rw [graph.terminal_value reachable terminal, Option.map_some, piGraph_canonical]

end Pi

section PiFunction

variable (box : DependentProduct.ProductBox domain.family.projection codomain.family.projection d)
  (allowed : Cofibrations.original.allows box.extent)

abbrev piUpper {e : Nat} (sub : CubeSub d e) (arg : domain.family.total.At e)
    (over : domain.family.projection.apply arg = base.restrict box.upper sub) :
    domain.family.projection.apply arg = (box.pull sub).upper :=
  over.trans (Box.end_restrict box.parameter sub true)

private def scheduledAt {e : Nat} (sub : CubeSub d e) (arg : domain.family.total.At e)
    (over : domain.family.projection.apply arg = base.restrict box.upper sub) : codomain.family.total.At e :=
  (piGraph domain codomain (box.pull sub) (Cofibrations.original.pull allowed sub) arg
    (piUpper domain codomain box sub arg over)).canonical.val

private theorem scheduledAt_exact {e : Nat} (sub : CubeSub d e) (arg : domain.family.total.At e)
    (over : domain.family.projection.apply arg = base.restrict box.upper sub) :
    scheduledAt domain codomain box allowed sub arg over =
      (DependentProduct.composeFunction domain.kan codomain.kan box allowed).apply sub arg over :=
  piGraph_canonical domain codomain _ _ _ _

/-- The product composite stores a generalized function. Applying it
at any incoming cube runs the dependent pointwise schedule at the actual argument. -/
def piFunction : DependentProduct.Section domain.family.projection codomain.family.projection box.upper where
  apply := scheduledAt domain codomain box allowed
  atArgument sub arg over := (piGraph domain codomain (box.pull sub)
    (Cofibrations.original.pull allowed sub) arg (piUpper domain codomain box sub arg over)).canonical.property
  natural sub arg over next after := by
    rw [scheduledAt_exact, scheduledAt_exact]
    exact (DependentProduct.composeFunction domain.kan codomain.kan box allowed).natural sub arg over next after
  congruent same arg over after := by
    rw [scheduledAt_exact, scheduledAt_exact]
    exact (DependentProduct.composeFunction domain.kan codomain.kan box allowed).congruent same arg over after

end PiFunction

def pi : KanKernel (domain.pi codomain) where
  run box allowed := ⟨box.upper, piFunction domain codomain box allowed⟩
  exact box allowed := Sigma.ext rfl (heq_of_eq
    (DependentProduct.Section.ext fun sub arg over => scheduledAt_exact domain codomain box allowed sub arg over))

theorem pi_apply (box : DependentProduct.ProductBox domain.family.projection codomain.family.projection d)
    (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (arg : domain.family.total.At e)
    (over : domain.family.projection.apply arg = base.restrict box.upper sub) :
    ((pi domain codomain).run box allowed).2.apply sub arg over =
      (piGraph domain codomain (box.pull sub) (Cofibrations.original.pull allowed sub) arg
        (piUpper domain codomain box sub arg over)).canonical.val :=
  rfl

section Sigma

variable (box : Box (codomain.family.projection.thenMap domain.family.projection) d)
  (allowed : Cofibrations.original.allows box.extent)

def sigmaFirstGraph :
    ReadyCuts.Rooted (ValueAt (family := domain.family.total)
      (domain.kan.cchmFilling.fill (DependentSum.firstBox box) allowed)) :=
  (ReadyCuts.Rooted.atom (⟨DependentSum.firstBox box, rfl⟩ : {first : Box domain.family.projection d //
      first = DependentSum.firstBox box})).map fun picked =>
    ⟨domain.kan.cchmFilling.fill picked.val (picked.property.symm ▸ allowed), by
      obtain ⟨_, rfl⟩ := picked
      rfl⟩

private def indexedSecond
    (line : ValueAt (family := domain.family.total) (domain.kan.cchmFilling.fill (DependentSum.firstBox box) allowed)) :
    Box codomain.family.projection d where
  parameter := line.val
  extent := box.extent
  cap := box.cap
  side := box.side
  capAt := ((congrArg (fun value => domain.family.total.restrict value (CubeSub.close false)) line.property).trans
    (domain.kan.cchmFilling.lower (DependentSum.firstBox box) allowed)).symm
  sideAt sub active := ((congrArg (fun value => domain.family.total.restrict value sub.lift) line.property).trans
    (domain.kan.cchmFilling.onSide (DependentSum.firstBox box) allowed sub active)).symm
  lower := box.lower

private theorem indexedSecond_exact
    (line : ValueAt (family := domain.family.total) (domain.kan.cchmFilling.fill (DependentSum.firstBox box) allowed)) :
    indexedSecond domain codomain box allowed line = DependentSum.secondBox domain.kan box allowed := by
  obtain ⟨_, rfl⟩ := line
  rfl

/-- Pass the whole scheduled first filler to the dependent second box,
with the actual paired cap and walls from the input box. -/
def sigmaSecondGraph :
    ReadyCuts.Rooted {second : Box codomain.family.projection d //
      second = DependentSum.secondBox domain.kan box allowed} :=
  (sigmaFirstGraph domain codomain box allowed).map fun line =>
    ⟨indexedSecond domain codomain box allowed line, indexedSecond_exact domain codomain box allowed line⟩

def sigmaGraph :
    ReadyCuts.Rooted {value : codomain.family.total.At d //
      codomain.family.projection.apply value = domain.kan.compose (DependentSum.firstBox box) allowed} :=
  (sigmaSecondGraph domain codomain box allowed).map fun second =>
    let permission := second.property.symm ▸ allowed
    ⟨codomain.kan.compose second.val permission,
      (codomain.kan.atUpper second.val permission).trans
        ((congrArg Box.upper second.property).trans (domain.kan.cchmFilling.upper (DependentSum.firstBox box) allowed))⟩

theorem sigmaGraph_canonical :
    (sigmaGraph domain codomain box allowed).canonical.val =
      codomain.kan.compose (DependentSum.secondBox domain.kan box allowed) allowed := by
  unfold sigmaGraph
  rw [ReadyCuts.Rooted.canonical_map]
  exact codomain.kan.compose_equal (sigmaSecondGraph domain codomain box allowed).canonical.property _ _

theorem sigmaGraph_terminal {state : ReadyCuts.State (sigmaGraph domain codomain box allowed).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (sigmaGraph domain codomain box allowed).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := sigmaGraph domain codomain box allowed
    ((state.values graph.root).map (cast graph.resultType)).map Subtype.val =
      some (codomain.kan.compose (DependentSum.secondBox domain.kan box allowed) allowed) := by
  intro graph
  rw [graph.terminal_value reachable terminal, Option.map_some, sigmaGraph_canonical]

end Sigma

private def packSigma (value : codomain.family.total.At d) : (domain.sigma codomain).family.total.At d :=
  ⟨value.1.1, ⟨value.1.2, value.2⟩⟩

def sigma : KanKernel (domain.sigma codomain) where
  run box allowed :=
    packSigma domain codomain (sigmaGraph domain codomain
      ((domain.family.sigmaNested codomain.family).mapBox box) allowed).canonical.val
  exact box allowed :=
    (congrArg (packSigma domain codomain) (sigmaGraph_canonical domain codomain
      ((domain.family.sigmaNested codomain.family).mapBox box) allowed)).trans
      (congrArg (packSigma domain codomain) (domain.family.sigmaKan_nested codomain.family domain.kan codomain.kan
        box allowed)).symm

theorem sigma_fst (box : Box (domain.sigma codomain).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    let output := (sigma domain codomain).run box allowed
    (⟨output.1, output.2.1⟩ : domain.family.total.At d) =
      domain.kan.compose (DependentSum.firstBox ((domain.family.sigmaNested codomain.family).mapBox box)) allowed :=
  (sigmaGraph domain codomain ((domain.family.sigmaNested codomain.family).mapBox box) allowed).canonical.property

theorem sigma_unpack (box : Box (domain.sigma codomain).family.projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (domain.family.sigmaNested codomain.family).value.apply ((sigma domain codomain).run box allowed) =
      (sigmaGraph domain codomain ((domain.family.sigmaNested codomain.family).mapBox box) allowed).canonical.val :=
  rfl

section CheckedGraphs

open AnnotatedJudgementCheck (Language CodedMap RawBox)

/-- When a finite code presentation is available, its original checked
graph and the graph on the interpreted native box return the same
certified value at the same upper argument. -/
theorem piGraph_checked {functions arguments target : Language}
    {functionCode : CodedMap functions target} {argumentCode : CodedMap arguments target}
    {raw : RawBox functions target d} {argument : arguments.Code d}
    (input : CheckedPiComposition.Input functionCode argumentCode raw argument)
    (model : CheckedPiComposition.Model functionCode argumentCode
      domain.family.projection codomain.family.projection) :
    (piGraph domain codomain (input.functionBox model) input.box.allowed
        (input.upperArgument model) (input.argument_at model)).canonical =
      (input.compile model domain.kan codomain.kan).canonical := by
  apply Subtype.ext
  exact (piGraph_canonical domain codomain _ _ _ _).trans
    (input.compile_canonical model domain.kan codomain.kan).symm

/-- The finite-code sum graph records the upper end of the first
filler as its output index. Relating that end to the first composite
identifies both certified dependent outputs. -/
theorem sigmaGraph_checked {source target : Language} {coded : CodedMap source target}
    {parameter : Map target.family base} {raw : RawBox source target d}
    (model : CheckedSigmaComposition.Interpretation coded domain.family.projection codomain.family.projection parameter)
    (input : RawBox.Checked coded raw) :
    let computed := (sigmaGraph domain codomain (CheckedSigmaComposition.interpretedBox model input) input.allowed).canonical
    (⟨computed.val, computed.property.trans (CheckedSigmaComposition.selectedFirst_eq model input domain.kan).symm⟩ :
      {value : codomain.family.total.At d //
        codomain.family.projection.apply value = CheckedSigmaComposition.selectedFirst model input domain.kan}) =
      (CheckedSigmaComposition.compile model input domain.kan codomain.kan).canonical := by
  intro computed
  apply Subtype.ext
  exact (sigmaGraph_canonical domain codomain _ _).trans
    (congrArg Subtype.val (CheckedSigmaComposition.compile_canonical model input domain.kan codomain.kan)).symm

end CheckedGraphs

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanKernel
