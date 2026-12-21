import CubicalFreeCircleEliminatorComputation

namespace NatCubical.Glue.Sections.FreeCircleRuleDispatcher

open BoundSides (CubeSub)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr systemTyped_atom)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems.OpenPrograms
  (OpenExpr OpenLines Environment MixedSubstitution SourceComputationStep sourceComputationSteps_sound)
open FreeCircleEffectiveElimination (Presentation)
open FaithfulCodeQuotient (SourceQuotient quote quoteOpen)
open FreeChosenCircle (space)

noncomputable section

abbrev carrier := FreeChosenCircleFamily.family

/-- The dispatcher distinguishes ordinary output families from a
    dependent result at the stored, checked Circle scrutinee. -/
inductive Target where
  | ordinary (family : Family)
  | selected (motive : Presentation)

/-- A call uses the independent written Circle constructors, original
    guarded homogeneous rule, or an already typed general scrutinee. -/
inductive Request (Γ : List Family) (d : Nat) : Target → Type 1 where
  | atom (constructor : CircleAtom d) : Request Γ d (.ordinary carrier)
  | hcomp (cap : OpenExpr Γ carrier d) (sides : OpenLines Γ carrier d) :
      Request Γ d (.ordinary carrier)
  | eliminate (motive : Presentation) (scrutinee : OpenExpr Γ carrier d) :
      Request Γ d (.ordinary motive.family)
  | dependent (motive : Presentation) (scrutinee : OpenExpr Γ carrier d) :
      Request Γ d (.selected motive)

def Output (Γ : List Family) (d : Nat) : Target → Type 1
  | .ordinary family => OpenExpr Γ family d
  | .selected motive => OpenDependentResult.Source motive.dependentMotive Γ d

/-- All routes lower to the actual recursive typing and cut calculus.
    The homogeneous rule retains its written side system. -/
def dispatch : {target : Target} → Request Γ d target → Output Γ d target
  | _, .atom constructor => Presentation.constructorTerm constructor
  | _, .hcomp cap sides => .compose () cap sides
  | _, .eliminate motive scrutinee => motive.eliminateCut scrutinee
  | _, .dependent motive scrutinee => motive.dependentCut scrutinee

variable {Γ Δ : List Family} {d e : Nat} (morphism : MixedSubstitution Γ Δ d e)

def substitute : {target : Target} → Request Γ d target → Request Δ e target
  | _, .atom constructor => .atom (constructor.reindex morphism.cube)
  | _, .hcomp cap sides => .hcomp (morphism.act cap)
      ((sides.reindex morphism.cube).substVars morphism.ordinary)
  | _, .eliminate motive scrutinee => .eliminate motive (morphism.act scrutinee)
  | _, .dependent motive scrutinee => .dependent motive (morphism.act scrutinee)

private theorem atom_reads (constructor : CircleAtom d) (probe : CubeSub d e) :
    space.restrict (FreeChosenCircle.quote (FreeChosenCircleFamily.atom constructor).property) probe =
      FreeChosenCircle.quote (FreeChosenCircleFamily.atom (constructor.reindex probe)).property :=
  FreeChosenCircle.embed_substitute (.atom constructor) (systemTyped_atom _) probe

private theorem atom_substituted (constructor : CircleAtom d) :
    SourceQuotient.present (Presentation.constructorTerm (Γ := Δ) (constructor.reindex morphism.cube)) =
      SourceQuotient.present (morphism.act (Presentation.constructorTerm (Γ := Γ) constructor)) := by
  apply SourceQuotient.written_injective
  have same :
      quote carrier.codes.language (FreeChosenCircleFamily.atom (constructor.reindex morphism.cube)) =
      quote carrier.codes.language (carrier.codes.rename (FreeChosenCircleFamily.atom constructor) morphism.cube) := by
    apply FaithfulCodeQuotient.denote_injective carrier.codes.language
    exact congrArg FreeChosenCircleFamily.pack.apply (atom_reads constructor morphism.cube).symm
  exact congrArg (fun code => (.closed (.ordinary (.given code)) :
    OpenExpr (Δ.map FaithfulCodeQuotient.family) (FaithfulCodeQuotient.family carrier) e)) same

/-- Mixed substitution in a rule request commutes with lowering on
    faithful code classes. Atomic loop coordinates use actual signed
    substitution, with the same generalized cubical interpretation. -/
theorem dispatch_substitute {family : Family} (request : Request Γ d (.ordinary family)) :
    SourceQuotient.present (dispatch (substitute morphism request)) =
      SourceQuotient.act morphism (SourceQuotient.present (dispatch request)) := by
  cases request with
  | atom constructor => exact atom_substituted morphism constructor
  | hcomp cap sides => rfl
  | eliminate motive input => rfl

def substituteSelected (motive : Presentation) (source : OpenDependentResult.Source motive.dependentMotive Γ d) :
    OpenDependentResult.Source motive.dependentMotive Δ e :=
  ⟨morphism.act source.argument, (morphism.liftOrdinary carrier).act source.body⟩

/-- Replacing the scrutinee also transports the actual dependent body
    using the lifted ordinary substitution at its stored-argument slot. -/
theorem dispatch_substituteSelected (motive : Presentation) (input : OpenExpr Γ carrier d) :
    dispatch (substitute morphism (.dependent motive input)) =
      substituteSelected morphism motive (dispatch (.dependent motive input)) := rfl

/-- Apply mixed substitution and compute on the original source
    classes, including any newly exposed principal constructor cut. -/
def hereditary {family : Family} (request : Request Γ d (.ordinary family)) :
    SourceQuotient Δ family e :=
  (SourceQuotient.act morphism (SourceQuotient.present (dispatch request))).normalize

theorem hereditary_dispatch {family : Family} (request : Request Γ d (.ordinary family)) :
    hereditary morphism request = (SourceQuotient.present (dispatch (substitute morphism request))).normalize :=
  congrArg SourceQuotient.normalize (dispatch_substitute morphism request).symm

/-- Earlier normalization can be reused even for arbitrary ordinary
    replacement terms and arbitrary signed cube substitution. -/
theorem hereditary_after_normal {family : Family} (request : Request Γ d (.ordinary family)) :
    (SourceQuotient.act morphism (SourceQuotient.present (dispatch request)).normalize).normalize =
      hereditary morphism request :=
  SourceQuotient.normalize_act morphism _

private theorem substituted_method (motive : Presentation) (constructor : CircleAtom d) :
    SourceQuotient.act morphism (SourceQuotient.present (motive.methodTerm (Γ := Γ) constructor)) =
      SourceQuotient.present (motive.methodTerm (constructor.reindex morphism.cube)) := by
  apply SourceQuotient.written_injective
  have renamed : motive.codes.denote (motive.codes.rename (motive.constructorMethod constructor) morphism.cube) =
      motive.codes.denote (motive.constructorMethod (constructor.reindex morphism.cube)) := by
    exact (motive.codes.rename_denote _ _).trans
      ((congrArg (fun value => motive.type.family.total.restrict value morphism.cube)
        (motive.method_reads constructor)).trans
        ((motive.sectionMap.natural (FreeChosenCircle.quote (FreeChosenCircleFamily.atom constructor).property)
          morphism.cube).trans
            ((congrArg motive.sectionMap.apply (atom_reads constructor morphism.cube)).trans
              (motive.method_reads (constructor.reindex morphism.cube)).symm)))
  have code : quote motive.codes.language (motive.codes.rename (motive.constructorMethod constructor) morphism.cube) =
      quote motive.codes.language (motive.constructorMethod (constructor.reindex morphism.cube)) :=
    FaithfulCodeQuotient.denote_injective motive.codes.language renamed
  exact congrArg (fun written => (.closed (.ordinary (.given written)) :
    OpenExpr (Δ.map FaithfulCodeQuotient.family) (FaithfulCodeQuotient.family motive.family) e)) code

private theorem atomic_terminal {family : Family} {code : family.Code d} {next : OpenExpr Γ family d} :
    ¬ SourceComputationStep (.closed (.ordinary (.given code))) next := by
  intro impossible
  rcases impossible with cut | read
  · cases cut
  · cases read with
    | principal _ positive _ => exact Nat.not_lt_zero _ positive

private theorem quote_options {family : Family} {left right : Option (family.Code d)}
    (same : left.map family.codes.denote = right.map family.codes.denote) :
    left.map (quote family.codes.language) = right.map (quote family.codes.language) := by
  cases left with
  | none => cases right with
    | none => rfl
    | some code => cases same
  | some before => cases right with
    | none => cases same
    | some after =>
      exact congrArg some (FaithfulCodeQuotient.denote_injective family.codes.language (Option.some.inj same))

/-- A previous hereditary action may be reused without evaluating an
    intermediate environment. Successive and composite substitutions
    synthesize the same faithful checked code at every target probe. -/
theorem hereditary_thenDo {Θ : List Family} {f g : Nat}
    (next : MixedSubstitution Δ Θ e f) {family : Family} (request : Request Γ d (.ordinary family))
    (env : Environment Θ f) (probe : CubeSub f g) :
    ((SourceQuotient.act next (hereditary morphism request)).normalize).inferAt env probe =
      (hereditary (morphism.thenDo next) request).inferAt env probe := by
  let term : OpenExpr Γ family d := dispatch request
  let source : SourceQuotient Γ family d := SourceQuotient.present term
  change ((SourceQuotient.act next (SourceQuotient.act morphism source).normalize).normalize).inferAt env probe =
    ((SourceQuotient.act (morphism.thenDo next) source).normalize).inferAt env probe
  calc
    _ = ((SourceQuotient.act next (SourceQuotient.act morphism source)).normalize).inferAt env probe :=
      congrArg (fun written : SourceQuotient Θ family f => written.inferAt env probe)
        (SourceQuotient.normalize_act next (SourceQuotient.act morphism source))
    _ = (SourceQuotient.act next (SourceQuotient.act morphism source)).inferAt env probe :=
      SourceQuotient.normalize_inferAt _ env probe
    _ = (SourceQuotient.act (morphism.thenDo next) source).inferAt env probe := by
      change (SourceQuotient.present (next.act (morphism.act term))).inferAt env probe =
        (SourceQuotient.present ((morphism.thenDo next).act term)).inferAt env probe
      rw [SourceQuotient.inferAt_present, SourceQuotient.inferAt_present]
      exact quote_options ((morphism.act_compose next term).observe env probe)
    _ = _ := (SourceQuotient.normalize_inferAt _ env probe).symm

/-- A recently substituted actual point or whole-loop call normalizes
    to its original method evaluated at the substituted constructor. -/
theorem hereditary_beta (motive : Presentation) (constructor : CircleAtom d) :
    hereditary morphism (.eliminate motive (Presentation.constructorTerm constructor)) =
      SourceQuotient.present (motive.methodTerm (constructor.reindex morphism.cube)) := by
  have moved := SourceQuotient.mixed_paths morphism (motive.beta_cut_steps (Γ := Γ) constructor)
  rw [substituted_method morphism motive constructor] at moved
  exact SourceQuotient.normalize_unique _ moved (fun _ => atomic_terminal)

/-- Read the hereditary general call under independently supplied,
    compatible ordinary environments. The result is the exact scheduled
    dependent member before any external change of its family. -/
theorem hereditary_reads {family : Family} (request : Request Γ d (.ordinary family))
    {old : Environment Γ d} {next : Environment Δ e} (along : morphism.Along old next) (probe : CubeSub e f) :
    ((hereditary morphism request).inferAt next probe).map (FaithfulCodeQuotient.denote family.codes.language) =
      ((dispatch request).inferAt old (morphism.cube.thenDo probe)).map family.codes.denote := by
  unfold hereditary
  rw [SourceQuotient.normalize_inferAt]
  change ((SourceQuotient.present (morphism.act (dispatch request))).inferAt next probe).map
    (FaithfulCodeQuotient.denote family.codes.language) = _
  rw [SourceQuotient.inferAt_present, Option.map_map]
  exact morphism.inferAt_along (dispatch request) along probe

/-- Hereditary substitution in a selected dependent call keeps the
    lifted body. It normalizes the argument before capture and execution
    in the actual selected Russell family. -/
def hereditarySelected (motive : Presentation) (input : OpenExpr Γ carrier d) :
    OpenDependentResult.Source motive.dependentMotive Δ e :=
  motive.dependentCut (morphism.act input).normalizeComputations.normal

theorem hereditarySelected_reads (motive : Presentation) (input : OpenExpr Γ carrier d)
    {old : Environment Γ d} {next : Environment Δ e} (along : morphism.Along old next)
    (probe : CubeSub e f) :
    (OpenDependentResult.execute motive.dependentMotive (hereditarySelected morphism motive input)
      next probe).run.map (OpenDependentResult.Result.read motive.dependentMotive) =
      (OpenDependentResult.execute motive.dependentMotive (dispatch (.dependent motive input))
        old (morphism.cube.thenDo probe)).run.map (OpenDependentResult.Result.read motive.dependentMotive) := by
  unfold hereditarySelected
  change _ = (OpenDependentResult.execute motive.dependentMotive (motive.dependentCut input)
    old (morphism.cube.thenDo probe)).run.map _
  rw [motive.executeDependent, motive.executeDependent]
  have normal := (sourceComputationSteps_sound (morphism.act input).normalizeComputations.path).observe next probe
  have evaluated := morphism.inferAt_along input along probe
  let observe (value : carrier.At f) := (value, motive.dependentRule.value.apply value)
  exact (Option.map_map (g := carrier.codes.denote) (h := observe) _).symm.trans
    ((congrArg (Option.map observe) (normal.symm.trans evaluated)).trans
      (Option.map_map (g := carrier.codes.denote) (h := observe) _))

private theorem selected_atom_read (motive : Presentation) (constructor : CircleAtom d)
    (env : Environment Δ e) (probe : CubeSub e f) :
    (OpenDependentResult.execute motive.dependentMotive
      (hereditarySelected morphism motive (Presentation.constructorTerm constructor)) env probe).run.map
      (OpenDependentResult.Result.read motive.dependentMotive) =
      (OpenDependentResult.execute motive.dependentMotive
        (motive.dependentCut (Presentation.constructorTerm (constructor.reindex morphism.cube))) env probe).run.map
      (OpenDependentResult.Result.read motive.dependentMotive) := by
  have literal := congrArg (fun term : SourceQuotient Δ carrier e =>
      (term.inferAt env probe).map (FaithfulCodeQuotient.denote carrier.codes.language))
    (atom_substituted morphism constructor)
  rw [SourceQuotient.inferAt_present, SourceQuotient.inferAt_present, Option.map_map, Option.map_map] at literal
  have normal := (sourceComputationSteps_sound
    (morphism.act (Presentation.constructorTerm (Γ := Γ) constructor)).normalizeComputations.path).observe env probe
  unfold hereditarySelected
  rw [motive.executeDependent, motive.executeDependent]
  let observe (value : carrier.At f) := (value, motive.dependentRule.value.apply value)
  exact (Option.map_map (g := carrier.codes.denote) (h := observe) _).symm.trans
    ((congrArg (Option.map observe) (normal.symm.trans literal.symm)).trans
      (Option.map_map (g := carrier.codes.denote) (h := observe) _))

/-- Capture the actual hereditary result in its selected type. Reading
    it into the original motive computes precisely the point or the
    pulled whole-loop method, at any further signed probe. -/
theorem hereditarySelected_beta (motive : Presentation) (constructor : CircleAtom d)
    (env : Environment Δ e) (probe : CubeSub e f) :
    (OpenDependentResult.execute motive.dependentMotive
      (hereditarySelected morphism motive (Presentation.constructorTerm constructor)) env probe).run.map
      (fun output => (motive.type.family.reindexFamilyMap FreeChosenCircleFamily.unpack).value.apply
        (output.project motive.dependentMotive)) =
      some (motive.codes.denote (motive.codes.rename
        (motive.constructorMethod (constructor.reindex morphism.cube)) probe)) := by
  let back := (motive.type.family.reindexFamilyMap FreeChosenCircleFamily.unpack).value
  let project (reading : OpenDependentResult.Reading motive.dependentMotive f) := back.apply reading.2
  change (OpenDependentResult.execute motive.dependentMotive
      (hereditarySelected morphism motive (Presentation.constructorTerm constructor)) env probe).run.map
    (project ∘ OpenDependentResult.Result.read motive.dependentMotive) = _
  rw [← Option.map_map, selected_atom_read morphism motive constructor, Option.map_map]
  exact motive.executeDependent_beta (constructor.reindex morphism.cube) env probe

end
end NatCubical.Glue.Sections.FreeCircleRuleDispatcher
