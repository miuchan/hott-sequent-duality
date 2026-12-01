import CubicalScheduledRussellProducts
import CubicalDisplayedGlue
import CubicalPresheafPathKan

namespace NatCubical.Glue.Sections.FormationCompiler

open ScheduledRussellProducts (Small)
open Russell (decodeFibrant)

/-- A finite, checked formation tree. The codomain of a binder is
formed in the actual domain's extended context. Endpoint and Glue
equivalence data are checked fields of their formation rules. -/
inductive Derivation : (context : Presheaf.{0}) → Small.{0} context → Type 1
  | given (value : Small.{0} context) : Derivation context value
  | universeTerm (value : Map context russellUniverse.{0}) : Derivation context (decodeFibrant value)
  | pi {domain : Small.{0} context} {codomain : Small.{0} domain.family.total}
      (first : Derivation context domain)
      (next : Derivation domain.family.total codomain) : Derivation context (domain.pi codomain)
  | sigma {domain : Small.{0} context} {codomain : Small.{0} domain.family.total}
      (first : Derivation context domain)
      (next : Derivation domain.family.total codomain) : Derivation context (domain.sigma codomain)
  | path {base : Presheaf.{0}} {ambient : Small.{0} context}
      (family : Derivation context ambient) (data : PathLine base ambient.family.projection) :
      Derivation base (data.fibrant ambient.kan)
  | glue {input : DisplayedGlueInput.{0} context}
      (base : Derivation context input.base) (onFace : Derivation input.face.context input.part)
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
      Derivation context (input.normalizedGlueCode extension)
  | pull {context new : Presheaf.{0}} {type : Small.{0} context}
      (body : Derivation context type) (change : Map new context) :
      Derivation new (type.reindex change)

abbrev Selected {context : Presheaf.{0}} (type : Small.{0} context) :=
  {value : Small.{0} context // value = type}

private def takeDependentPair {context : Presheaf.{0}} {domain : Small.{0} context}
    {codomain : Small.{0} domain.family.total} (former : ScheduledRussellProducts.Former)
    (dom : Selected domain) (cod : Selected codomain) :
    Selected (ScheduledRussellProducts.form former domain codomain) :=
  let actual := cast (congrArg (fun family : Small.{0} context => Small.{0} family.family.total)
    dom.property.symm) cod.val
  ⟨ScheduledRussellProducts.form former dom.val actual, by
    obtain ⟨dom, rfl⟩ := dom
    obtain ⟨cod, rfl⟩ := cod
    rfl⟩

private def takePath {context base : Presheaf.{0}} {ambient : Small.{0} context}
    (input : PathLine base ambient.family.projection) (family : Selected ambient) :
    Selected (input.fibrant ambient.kan) :=
  let actual := cast (congrArg (fun code : Small.{0} context => PathLine base code.family.projection)
    family.property.symm) input
  ⟨actual.fibrant family.val.kan, by obtain ⟨family, rfl⟩ := family; rfl⟩

private def rebuildGlue {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context)
    (base : Selected input.base) (part : Selected input.part) : DisplayedGlueInput.{0} context where
  face := input.face
  base := base.val
  part := part.val
  forward :=
    cast ((congrArg (fun b : Small.{0} context => Map input.part.family.total b.family.total)
      base.property.symm).trans (congrArg (fun p : Small.{0} input.face.context => Map p.family.total base.val.family.total)
        part.property.symm)) input.forward
  over := by
    obtain ⟨base, rfl⟩ := base
    obtain ⟨part, rfl⟩ := part
    exact input.over
  test := input.test
  presented := input.presented

private theorem rebuildGlue_eq {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context)
    (base : Selected input.base) (part : Selected input.part) :
    rebuildGlue input base part = input := by
  obtain ⟨base, rfl⟩ := base
  obtain ⟨part, rfl⟩ := part
  cases input
  rfl

private def takeGlue {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context)
    (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))
    (base : Selected input.base) (part : Selected input.part) :
    Selected (input.normalizedGlueCode extension) :=
  let rebuilt := rebuildGlue input base part
  let ext := cast (congrArg (fun spec : DisplayedGlueInput.{0} context =>
    Data.FibreExtension (data := spec.glueData) (cof := Cofibrations.original))
    (rebuildGlue_eq input base part).symm) extension
  ⟨rebuilt.normalizedGlueCode ext, by
    obtain ⟨base, rfl⟩ := base
    obtain ⟨part, rfl⟩ := part
    cases input
    rfl⟩

namespace Derivation

def rootIsPull : Derivation context type → Bool
  | .pull _ _ => true
  | _ => false

/-- Every maximal chain of adjacent structural pulls is represented
by a single pull, including inside formation premises. -/
def separated : Derivation context type → Prop
  | .given _ | .universeTerm _ => True
  | .pi first next | .sigma first next => first.separated ∧ next.separated
  | .path family _ => family.separated
  | .glue base part _ => base.separated ∧ part.separated
  | .pull body _ => body.rootIsPull = false ∧ body.separated

private theorem separated_cast {context : Presheaf.{0}} {first next : Small.{0} context}
    (same : first = next) (body : Derivation context first) :
    (cast (congrArg (Derivation context) same) body).separated ↔ body.separated := by
  subst next
  rfl

private def absorbPull :
    {context : Presheaf.{0}} → {type : Small.{0} context} → Derivation context type →
    {new : Presheaf.{0}} → (change : Map new context) → Derivation new (type.reindex change)
  | _, _, .pull (type := root) body earlier, new, change =>
    cast (congrArg (Derivation new) (root.reindex_compose earlier change).symm)
      (absorbPull body (change.thenMap earlier))
  | _, _, body, _, change => .pull body change
termination_by structural _ _ body => body

private theorem absorbPull_separated {context new : Presheaf.{0}} {type : Small.{0} context}
    (body : Derivation context type) (change : Map new context) (prepared : body.separated) :
    (absorbPull body change).separated := by
  induction body generalizing new with
  | given value => exact ⟨rfl, prepared⟩
  | universeTerm value => exact ⟨rfl, prepared⟩
  | pi first next ihFirst ihNext => exact ⟨rfl, prepared⟩
  | sigma first next ihFirst ihNext => exact ⟨rfl, prepared⟩
  | path family data ih => exact ⟨rfl, prepared⟩
  | glue base part extension ihBase ihPart => exact ⟨rfl, prepared⟩
  | @pull old previous root body earlier ih =>
    rw [absorbPull]
    exact (separated_cast (root.reindex_compose earlier change).symm _).mpr
      (ih (change.thenMap earlier) prepared.2)

/-- Prepare checked type formation by composing successive explicit
substitutions in every premise. The type index remains literally the
original selected record by the split reindexing law. -/
def prepare : {context : Presheaf.{0}} → {type : Small.{0} context} →
    Derivation context type → Derivation context type
  | _, _, .given value => .given value
  | _, _, .universeTerm value => .universeTerm value
  | _, _, .pi first next => .pi first.prepare next.prepare
  | _, _, .sigma first next => .sigma first.prepare next.prepare
  | _, _, .path family data => .path family.prepare data
  | _, _, .glue base part extension => .glue base.prepare part.prepare extension
  | _, _, .pull body change => absorbPull body.prepare change

theorem prepare_separated (derivation : Derivation context type) : derivation.prepare.separated := by
  induction derivation with
  | given value => exact True.intro
  | universeTerm value => exact True.intro
  | pi first next ihFirst ihNext => exact ⟨ihFirst, ihNext⟩
  | sigma first next ihFirst ihNext => exact ⟨ihFirst, ihNext⟩
  | path family data ih => exact ih
  | glue base part extension ihBase ihPart => exact ⟨ihBase, ihPart⟩
  | pull body change ih => exact absorbPull_separated body.prepare change ih

def size : Derivation context type → Nat
  | .given _ | .universeTerm _ => 1
  | .pi first next | .sigma first next => first.size + next.size + 1
  | .path family _ => family.size + 1
  | .glue base part _ => base.size + part.size + 1
  | .pull body _ => body.size + 1

private theorem size_cast {context : Presheaf.{0}} {first next : Small.{0} context}
    (same : first = next) (body : Derivation context first) :
    (cast (congrArg (Derivation context) same) body).size = body.size := by
  subst next
  rfl

private theorem absorbPull_size {context new : Presheaf.{0}} {type : Small.{0} context}
    (body : Derivation context type) (change : Map new context) :
    (absorbPull body change).size ≤ body.size + 1 := by
  induction body generalizing new with
  | given _ | universeTerm _ | pi _ _ _ _ | sigma _ _ _ _ | path _ _ _ | glue _ _ _ _ _ =>
    exact Nat.le_refl _
  | @pull old previous root body earlier ih =>
    rw [absorbPull, size_cast (root.reindex_compose earlier change).symm, size]
    exact Nat.le_trans (ih _) (Nat.le_succ _)

theorem prepare_size (derivation : Derivation context type) : derivation.prepare.size ≤ derivation.size := by
  induction derivation with
  | given _ | universeTerm _ => exact Nat.le_refl _
  | pi first next ihFirst ihNext | sigma first next ihFirst ihNext =>
    change first.prepare.size + next.prepare.size + 1 ≤ first.size + next.size + 1
    omega
  | path family data ih =>
    change family.prepare.size + 1 ≤ family.size + 1
    omega
  | glue base part extension ihBase ihPart =>
    change base.prepare.size + part.prepare.size + 1 ≤ base.size + part.size + 1
    omega
  | pull body change ih =>
    exact Nat.le_trans (absorbPull_size body.prepare change) (Nat.add_le_add_right ih 1)

private theorem absorbPull_of_nonpull {old new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (change : Map new old) (notPull : body.rootIsPull = false) :
    absorbPull body change = .pull body change := by
  cases body <;> first | rfl | contradiction

theorem prepare_of_separated (derivation : Derivation context type) (ready : derivation.separated) :
    derivation.prepare = derivation := by
  induction derivation with
  | given _ | universeTerm _ => rfl
  | pi first next ihFirst ihNext =>
    simp only [prepare, ihFirst ready.1, ihNext ready.2]
  | sigma first next ihFirst ihNext =>
    simp only [prepare, ihFirst ready.1, ihNext ready.2]
  | path family data ih => simp only [prepare, ih ready]
  | glue base part extension ihBase ihPart =>
    simp only [prepare, ihBase ready.1, ihPart ready.2]
  | pull body change ih =>
    rw [prepare, ih ready.2]
    exact absorbPull_of_nonpull body change ready.1

theorem prepare_idempotent (derivation : Derivation context type) :
    derivation.prepare.prepare = derivation.prepare :=
  prepare_of_separated _ (prepare_separated derivation)

theorem prepare_pull_of_separated_nonpull {old new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (change : Map new old)
    (ready : body.separated) (notPull : body.rootIsPull = false) :
    (Derivation.pull body change).prepare = Derivation.pull body change := by
  rw [prepare, prepare_of_separated body ready]
  exact absorbPull_of_nonpull body change notPull

abbrev FormationWithType (context : Presheaf.{0}) := (type : Small context) × Derivation context type

def withType {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) :
    FormationWithType context :=
  ⟨type, form⟩

private theorem withType_cast {context : Presheaf.{0}} {first next : Small context}
    (same : first = next) (form : Derivation context first) :
    withType (cast (congrArg (Derivation context) same) form) = withType form := by
  cases same
  rfl

private def absorbAt {old new : Presheaf.{0}} (change : Map new old) (form : FormationWithType old) :
    FormationWithType new :=
  withType (absorbPull form.2 change)

private theorem absorbAt_pull {origin old new : Presheaf.{0}} {type : Small origin}
    (body : Derivation origin type) (first : Map old origin) (next : Map new old) :
    absorbAt next (withType (.pull body first)) = absorbAt (next.thenMap first) (withType body) := by
  change withType (absorbPull (.pull body first) next) = _
  rw [absorbPull]
  exact withType_cast (type.reindex_compose first next).symm _

private theorem absorbAt_compose {old middle new : Presheaf.{0}} {type : Small old}
    (form : Derivation old type) (first : Map middle old) (next : Map new middle) :
    absorbAt next (absorbAt first (withType form)) = absorbAt (next.thenMap first) (withType form) := by
  induction form generalizing middle new with
  | pull body before inductionHypothesis =>
    rw [absorbAt_pull body before first, inductionHypothesis (first.thenMap before) next,
      absorbAt_pull body before (next.thenMap first)]
    rfl
  | _ => exact absorbAt_pull _ first next

/-- Literal preparation commutes with pulling an already prepared
formation. The type index and chosen Kan operations are retained. -/
theorem prepare_pull_prepare {old new : Presheaf.{0}} {type : Small old} (form : Derivation old type)
    (change : Map new old) :
    (Derivation.pull form.prepare change).prepare = (Derivation.pull form change).prepare := by
  simp only [prepare, prepare_idempotent]

/-- Adjacent written pulls and their composed map have the same
prepared formation, including the actual fibrant type. -/
theorem prepare_pull_compose {old middle new : Presheaf.{0}} {type : Small old}
    (form : Derivation old type) (first : Map middle old) (next : Map new middle) :
    withType (Derivation.pull (.pull form first) next).prepare =
      withType (Derivation.pull form (next.thenMap first)).prepare :=
  absorbAt_compose form.prepare first next

/-- The directed fusion used by preparation is indexed over the same
fibrant type as the original pair of pulls. -/
def fusedPull {old middle new : Presheaf.{0}} {type : Small old} (form : Derivation old type)
    (first : Map middle old) (next : Map new middle) :
    Derivation new ((type.reindex first).reindex next) :=
  cast (congrArg (Derivation new) (type.reindex_compose first next).symm)
    (.pull form (next.thenMap first))

theorem fusedPull_size {old middle new : Presheaf.{0}} {type : Small old} (form : Derivation old type)
    (first : Map middle old) (next : Map new middle) :
    (fusedPull form first next).size = form.size + 1 :=
  size_cast (type.reindex_compose first next).symm _

theorem prepare_pull_separated_pull {old middle new : Presheaf.{0}} {type : Small old}
    (body : Derivation old type) (first : Map middle old) (next : Map new middle)
    (ready : body.separated) (notPull : body.rootIsPull = false) :
    (Derivation.pull (.pull body first) next).prepare = fusedPull body first next := by
  rw [prepare, prepare_of_separated (.pull body first) ⟨notPull, ready⟩, absorbPull,
    absorbPull_of_nonpull body (next.thenMap first) notPull]
  rfl

theorem prepare_fusedPull {old middle new : Presheaf.{0}} {type : Small old}
    (form : Derivation old type) (first : Map middle old) (next : Map new middle) :
    (fusedPull form first next).prepare = (Derivation.pull (.pull form first) next).prepare := by
  have preparedCast {c : Presheaf.{0}} {a b : Small c} (equal : a = b) (d : Derivation c a) :
      (cast (congrArg (Derivation c) equal) d).prepare = cast (congrArg (Derivation c) equal) d.prepare := by
    cases equal
    rfl
  apply eq_of_heq
  apply (Sigma.mk.inj ?_).2
  change withType (fusedPull form first next).prepare = _
  rw [fusedPull, preparedCast (type.reindex_compose first next).symm,
    withType_cast (type.reindex_compose first next).symm]
  exact (prepare_pull_compose form first next).symm

/-- Compile all proper formation premises before assembling the actual
record and its chosen operations. Neither endpoint nor codomain typing
is reconstructed by comparing unrelated semantic functions. -/
def compile : {context : Presheaf.{0}} → {type : Small.{0} context} →
    Derivation context type → ReadyCuts.Rooted (Selected type)
  | _, _, .given value => .atom ⟨value, rfl⟩
  | _, _, .universeTerm value => .atom ⟨decodeFibrant value, rfl⟩
  | _, _, .pi first next => first.compile.map₂ next.compile (takeDependentPair .pi)
  | _, _, .sigma first next => first.compile.map₂ next.compile (takeDependentPair .sigma)
  | _, _, .path family data => family.compile.map (takePath data)
  | _, _, .glue (input := input) base part extension => base.compile.map₂ part.compile (takeGlue input extension)
  | _, _, .pull body change => body.compile.map fun value =>
    ⟨value.val.reindex change, congrArg (fun family => family.reindex change) value.property⟩

theorem compile_count (derivation : Derivation context type) : derivation.compile.program.count = derivation.size := by
  induction derivation <;>
    simp only [compile, size, ReadyCuts.Rooted.atom, ReadyCuts.Rooted.map, ReadyCuts.Rooted.map₂,
      ReadyCuts.AppendSink.program, ReadyCuts.DisjointGraph.program, *]

def codeGraph {context : Presheaf.{0}} {type : Small.{0} context} (derivation : Derivation context type) :
    ReadyCuts.Rooted (Map context russellUniverse.{0}) :=
  derivation.compile.map (fun checked => checked.val.classify)

theorem codeGraph_canonical {context : Presheaf.{0}} {type : Small.{0} context} (derivation : Derivation context type) :
    derivation.codeGraph.canonical = type.classify := by
  rw [codeGraph, ReadyCuts.Rooted.canonical_map, derivation.compile.canonical.property]

def decodedGraph {context : Presheaf.{0}} {type : Small.{0} context}
    (derivation : Derivation context type) : ReadyCuts.Rooted (Small.{0} context) :=
  derivation.codeGraph.map decodeFibrant

theorem decodedGraph_canonical {context : Presheaf.{0}} {type : Small.{0} context}
    (derivation : Derivation context type) : derivation.decodedGraph.canonical = type := by
  rw [decodedGraph, ReadyCuts.Rooted.canonical_map, derivation.codeGraph_canonical, Russell.decodeFibrant_classify]

theorem prepare_sound (derivation : Derivation context type) :
    derivation.prepare.decodedGraph.canonical = derivation.decodedGraph.canonical :=
  derivation.prepare.decodedGraph_canonical.trans derivation.decodedGraph_canonical.symm

theorem terminal {context : Presheaf.{0}} {type : Small.{0} context}
    (derivation : Derivation context type)
    {state : ReadyCuts.State derivation.decodedGraph.program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial derivation.decodedGraph.program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values derivation.decodedGraph.root).map (cast derivation.decodedGraph.resultType) = some type :=
  (derivation.decodedGraph.terminal_value reachable terminal).trans (congrArg some derivation.decodedGraph_canonical)

end Derivation

end NatCubical.Glue.Sections.FormationCompiler
