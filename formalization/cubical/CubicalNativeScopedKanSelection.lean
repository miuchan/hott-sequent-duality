import CubicalNativeScopedNatElimination
import CubicalNativeKanGuardStage

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedKanSelection

open BoundSides (Dimension)
open NativeCutProof (ofReading)
open NativeJudgement.StepSearch (Inspection)
open CutBoundary (FullWall)
open DependentPaths (Ambient endpointSite)
open ExtendedHeadDecision (KanHead)
open FormationCompiler (Derivation)
open GeneratedFormation (Certificate Descriptor Names Resolver certify)
open Lexical (SubstitutionContext)
open NativeCutProof.NatNormalization
open NestedKanFull (Chain)
open ResidualReceiptCatalogue (ScopedProof View)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1600000

/-- The named fields of native Kan. The proof names apply to premises,
while the enclosing composition is compared by its actual native rule. -/
inductive Atom where
  | scope {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n)
  | exterior {c : Presheaf.{0}} (face : DependentKan.Exterior c)
  | premise (site : ScopedProof)
  | iso {c : Presheaf.{0}} {A B : Small c} (value : FibrantIso A B)

structure Atoms where
  lookup : Nat → Option Atom

structure Named (atoms : Atoms) (atom : Atom) where
  index : Nat
  exact : atoms.lookup index = some atom

abbrev AtomReader (atoms : Atoms) := ∀ atom, Option (Named atoms atom)

theorem Named.same {atoms : Atoms} {left right : Atom} (first : Named atoms left) (second : Named atoms right)
    (same : first.index = second.index) : left = right :=
  Option.some.inj (first.exact.symm.trans ((congrArg atoms.lookup same).trans second.exact))

inductive TreeCode where
  | kan (formation : Descriptor) (cap : Nat) (walls : List (Nat × Nat))
  | convert (formation : Descriptor) (iso : Nat) (body : TreeCode)
  deriving DecidableEq

inductive Coded (names : Names) (atoms : Atoms) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement true scope a → Type 1 where
  | kan {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n}
      {faces : Fin width → DependentKan.Exterior c} {ambient : Ambient c}
      {form : Derivation _ ambient} {capMember : Section (ambient.reindex (endpointSite c false))}
      {sideMembers : DependentKan.Sides faces ambient}
      {cap : NativeJudgement true scope capMember}
      {walls : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (sideMembers i)}
      {fits : DependentKan.Valid faces capMember sideMembers}
      (formation : Certificate names form) (capName : Named atoms (.premise (ScopedProof.ofProof (pack cap))))
      (rows : ∀ i, Named atoms (.exterior (faces i)) × Named atoms (.premise (ScopedProof.ofProof (pack (walls i))))) :
      Coded names atoms (.kan faces form cap walls fits)
  | convert {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      {A B : Small c} {value : Section A} {form : Derivation c B}
      {iso : FibrantIso A B} {proof : NativeJudgement true scope value}
      (formation : Certificate names form) (isoName : Named atoms (.iso iso)) (operand : Coded names atoms proof) :
      Coded names atoms (.convert form iso proof)

namespace Coded

variable {names : Names} {atoms : Atoms}

def key : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    {proof : NativeJudgement true scope a} → Coded names atoms proof → TreeCode
  | _, _, _, _, _, _, .kan formation cap rows =>
    .kan formation.descriptor cap.index (List.ofFn fun i => ((rows i).1.index, (rows i).2.index))
  | _, _, _, _, _, _, .convert formation iso child => .convert formation.descriptor iso.index child.key

private theorem formation_same {c : Presheaf.{0}} {A B : Small c}
    {first : Derivation c A} {next : Derivation c B}
    (left : Certificate names first) (right : Certificate names next) (same : left.descriptor = right.descriptor) :
    A = B ∧ HEq first next :=
  ExpectedType.mk.inj (eq_of_heq (Sigma.mk.inj ((Certificate.compare_exact left right).mp same)).2)

private theorem scoped_same {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c}
    {a : Section A} {b : Section B} {first : NativeJudgement true scope a} {next : NativeJudgement true scope b}
    (left : Named atoms (.premise (ScopedProof.ofProof (pack first))))
    (right : Named atoms (.premise (ScopedProof.ofProof (pack next)))) (same : left.index = right.index) :
    pack first = pack next :=
  eq_of_heq (ScopedProof.mk.inj (Atom.premise.inj (left.same right same))).2.2.2

private theorem ofFn_inj {I : Type u} {width : Nat} {first next : Fin width → I}
    (same : List.ofFn first = List.ofFn next) : ∀ i, first i = next i := by
  intro i
  have row := congrArg (fun values : List I => values[i.val]?) same
  simpa only [List.getElem?_ofFn, dite_eq_left i.isLt, Option.some.injEq] using row

/-- Matching a structural code identifies every actual guarded premise
and reflects the entire native proof at the stated telescope. -/
theorem reflects {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c}
    {a : Section A} {b : Section B} {first : NativeJudgement true scope a} {next : NativeJudgement true scope b}
    (left : Coded names atoms first) (right : Coded names atoms next) (same : left.key = right.key) :
    pack first = pack next := by
  induction left generalizing B with
  | @kan width oldScope faces ambient form capMember sideMembers cap walls fits formation capName rows =>
    cases right <;> simp only [key, TreeCode.kan.injEq, reduceCtorEq] at same
    rename_i nextWidth nextFaces nextAmbient nextForm nextCapMember nextSideMembers nextFits nextFormation nextCap
      nextWalls nextCapName nextRows
    obtain ⟨sameAmbient, sameForm⟩ := formation_same formation nextFormation same.1
    subst nextAmbient
    have sameForm := eq_of_heq sameForm
    subst nextForm
    obtain ⟨_, capValue, capProof⟩ := NativeCutProof.mk.inj (scoped_same capName nextCapName same.2.1)
    have capValue := eq_of_heq capValue
    subst nextCapMember
    have capProof := eq_of_heq capProof
    subst nextCap
    have sameWidth : width = nextWidth := by
      simpa only [List.length_ofFn] using congrArg List.length same.2.2
    subst nextWidth
    have sameRows := ofFn_inj same.2.2
    have sameFaces : faces = nextFaces := funext fun i =>
      eq_of_heq (Atom.exterior.inj ((rows i).1.same (nextRows i).1 (congrArg Prod.fst (sameRows i)))).2
    subst nextFaces
    have sameWallProofs (i : Fin width) : pack (walls i) = pack (nextWalls i) :=
      scoped_same (rows i).2 (nextRows i).2 (congrArg Prod.snd (sameRows i))
    have sameSides : sideMembers = nextSideMembers := funext fun i =>
      eq_of_heq (NativeCutProof.mk.inj (sameWallProofs i)).2.1
    subst nextSideMembers
    have sameWalls : walls = nextWalls := funext fun i =>
      eq_of_heq (NativeCutProof.mk.inj (sameWallProofs i)).2.2
    subst nextWalls
    rfl
  | @convert oldScope A B a form iso child formation isoName coded ih =>
    cases right <;> simp only [key, TreeCode.convert.injEq, reduceCtorEq] at same
    rename_i nextB nextA nextValue nextChild nextCoded nextForm nextIso nextFormation nextIsoName
    obtain ⟨sameBefore, sameValue, sameChild⟩ := NativeCutProof.mk.inj (ih nextCoded same.2.2)
    subst nextA
    have sameValue := eq_of_heq sameValue
    subst nextValue
    have sameChild := eq_of_heq sameChild
    subst nextChild
    obtain ⟨sameAfter, sameForm⟩ := formation_same formation nextFormation same.1
    subst nextB
    have sameForm := eq_of_heq sameForm
    subst nextForm
    have sameIso : iso = nextIso :=
      eq_of_heq (Atom.iso.inj (isoName.same nextIsoName same.2.1)).2.2.2
    subst nextIso
    rfl

end Coded

section Reflect

variable {names : Names} {atoms : Atoms} (forms : Resolver names) (read : AtomReader atoms)

private def withField {A : Type u} {B : Type v} (option : Option A) (use : A → Option B) : Option B :=
  match option with
  | none => none
  | some value => use value

/-- Inspect the actual composition and all its ordered fields, including
each conversion around a pushed native Kan expression. -/
def quote : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (Coded names atoms proof)
  | _, _, _, _, _, .kan faces form cap walls _ =>
    withField (certify forms form) fun formation =>
      withField (read (.premise (ScopedProof.ofProof (pack cap)))) fun capName =>
        withField (allTable fun i =>
          (read (.exterior (faces i))).bind fun face =>
            (read (.premise (ScopedProof.ofProof (pack (walls i))))).map fun wall => (face, wall)) fun rows =>
          some (.kan formation capName rows)
  | _, _, _, _, _, .convert form iso proof =>
    withField (certify forms form) fun formation =>
      withField (read (.iso iso)) fun isoName =>
        (quote proof).map (.convert formation isoName)
  | _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ proof => proof

structure Key where
  scope : Nat
  tree : TreeCode
  deriving DecidableEq

private structure NamedSite (site : ScopedProof) where
  scopeName : Named atoms (.scope site.scope)
  proofCode : Coded names atoms site.proof.proof

private def NamedSite.key {site : ScopedProof} (coded : NamedSite (names := names) (atoms := atoms) site) : Key :=
  ⟨coded.scopeName.index, coded.proofCode.key⟩

private def nameSite (site : ScopedProof) : Option (NamedSite (names := names) (atoms := atoms) site) :=
  withField (read (.scope site.scope)) fun scopeName =>
    (quote forms read site.proof.proof).map fun code => ⟨scopeName, code⟩

private theorem named_same {first next : ScopedProof}
    (left : NamedSite (names := names) (atoms := atoms) first)
    (right : NamedSite (names := names) (atoms := atoms) next) (same : left.key = right.key) :
    first = next := by
  cases first with
  | mk leftContext leftCount leftScope leftProof =>
    cases next with
    | mk nextContext nextCount nextScope nextProof =>
      obtain ⟨contextEq, countEq, scopeEq⟩ := Atom.scope.inj
        (left.scopeName.same right.scopeName (congrArg Key.scope same))
      change leftContext = nextContext at contextEq
      change leftCount = nextCount at countEq
      subst nextContext
      subst nextCount
      change HEq leftScope nextScope at scopeEq
      have scopeEq := eq_of_heq scopeEq
      subst nextScope
      exact congrArg (ScopedProof.ofProof (scope := leftScope))
        (left.proofCode.reflects right.proofCode (congrArg Key.tree same))

/-- Sound lookup uses exact structural proof keys. Only registered
components have names, and there is no arbitrary semantic equality test. -/
def view : View Key where
  key site := (nameSite forms read site).map NamedSite.key
  reflects := by
    intro first next code left right
    obtain ⟨lhs, _, leftName⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨rhs, _, rightName⟩ := Option.map_eq_some_iff.mp right
    exact named_same lhs rhs (leftName.trans rightName.symm)

end Reflect

section Head

open NativeCutProof (KanFullBeta fullKanCut)
open NativeJudgement.StepSearch (Inspection)
open PrincipalHeadDecision (finiteKanQuery)

/-- Keep the checked original wall table independently of its comparison
key. A pushed entry is indexed by the exact cut-eliminated native proof. -/
inductive Head : ScopedProof → Type 1 where
  | raw {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {host : Host} {recognizer : Recognizer}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
      {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
      {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      (head : KanHead host recognizer decls family cap guards walls) :
      Head (ScopedProof.ofProof (ofReading head.reading))
  | pushed {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
      {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
      {cap : Source .synth ctx.n ctx.source.dimensionCount}
      {guards : Fin width → Dimension ctx.source.dimensionCount}
      {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
      (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
      Head (ScopedProof.ofProof (NestedKanFull.pushed chain head))

structure Hit (site : ScopedProof) where
  target : NativeCutProof site.scope
  fullRoot : KanFullBeta site.proof target ∨ NestedKanFull.Root site.proof target

theorem Hit.exact {site : ScopedProof} (hit : Hit site) : Integrated.Exact site.proof hit.target := by
  rcases hit.fullRoot with raw | pushed
  · exact .inl (.inl (raw.contextual.imp id (fun moved =>
      moved.weakenRoots (larger := Rebuilt.exactRoots) (fun root => .inl (.inl root)))))
  · exact .inr ((NestedKanFull.roots.compatible pushed pushed.reads).weakenRoots
      (larger := Integrated.additionalRoots) (fun root => .inr (.inr (.inl (.inl (.inr root))))))

theorem Hit.decreases {site : ScopedProof} (hit : Hit site) :
    sizeOf hit.target.proof.tree < sizeOf site.proof.proof.tree :=
  hit.fullRoot.elim KanFullBeta.treeSize_lt
    (fun pushed => (NestedKanFull.roots.compatible pushed pushed.reads).decreases_tree NestedKanFull.decreasesTree)

theorem Hit.reads {site : ScopedProof} (hit : Hit site) : hit.target.inferredMember = site.proof.inferredMember :=
  (Integrated.exact_reads hit.exact).symm

private def selectMixedHead {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount}
    {guards : Fin width → Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (chain : Chain ctx) (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)
    (basis : FiniteGenerators ctx.new) : Option (Hit (ScopedProof.ofProof (NestedKanFull.pushed chain head))) :=
  match MixedKanFull.decide ctx guards (.finite basis) with
  | .full index full =>
    let target := NestedKanFull.wallReduct (ctx := ctx) chain head index full
    have step : NestedKanFull.Root (NestedKanFull.pushed chain head) target :=
      NestedKanFull.Root.pushed (ctx := ctx) chain head index full
    some ⟨target, .inr step⟩
  | .none _ => none

def Head.selectMixed {site : ScopedProof} : Head site → FiniteGenerators site.context → Option (Hit site)
  | .raw _, _ => none
  | .pushed chain head, basis => selectMixedHead chain head basis

def Head.MixedFull {site : ScopedProof} : Head site → Prop
  | .raw _ => False
  | .pushed (ctx := ctx) (guards := guards) _ _ => ∃ i, FullWall (MixedKanFull.movedGuard ctx (guards i))

theorem Head.selectMixed_iff {site : ScopedProof} (head : Head site) (basis : FiniteGenerators site.context) :
    (head.selectMixed basis).isSome = true ↔ head.MixedFull := by
  cases head with
  | raw _ => exact ⟨fun impossible => by contradiction, False.elim⟩
  | @pushed ctx host recognizer width family cap guards walls chain checked =>
    simp only [Head.selectMixed, selectMixedHead, Head.MixedFull]
    cases MixedKanFull.decide ctx guards (.finite basis) with
    | full i full => exact ⟨fun _ => ⟨i, full⟩, fun _ => rfl⟩
    | none denied => exact ⟨fun impossible => by contradiction, fun ⟨i, full⟩ => (denied i full).elim⟩

theorem Head.selectMixed_none_iff {site : ScopedProof} (head : Head site) (basis : FiniteGenerators site.context) :
    head.selectMixed basis = none ↔ ¬ head.MixedFull := by
  constructor
  · intro absent full
    have available := (head.selectMixed_iff basis).mpr full
    rw [absent] at available
    contradiction
  · intro denied
    cases found : head.selectMixed basis with
    | none => rfl
    | some result => exact (denied ((head.selectMixed_iff basis).mp (by rw [found]; rfl))).elim

/-- Raw local strategy inspection with the existing exact negative
certificate. A specialized entry is handled in the mixed Kan lane. -/
def Head.strategyInspection {site : ScopedProof} : Head site → FiniteGenerators site.context →
    Option (Inspection strategyRoots.moves site.proof.proof)
  | .raw (decls := decls) head, basis => some (finiteKanQuery decls head.boundary basis)
  | .pushed _ _, _ => none

/-- A proper-cover alternative retains its own directed relation and
original conversion. It does not enter the integrated hints. -/
def Head.properCover {site : ScopedProof} : Head site → FiniteGenerators site.context →
    Option {next // CoveringKan.Root site.proof next}
  | .raw _, _ => none
  | .pushed (ctx := ctx) (guards := guards) chain head, basis =>
    (CoveringKan.testJoint ctx guards basis).map fun cover =>
      ⟨CoveringKan.assembled chain head cover.down.covers, .pushed chain head cover.down.covers⟩

theorem Head.properCover_replays {site : ScopedProof} (head : Head site) (basis : FiniteGenerators site.context)
    {reply : {next // CoveringKan.Root site.proof next}} (_found : head.properCover basis = some reply) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization site.proof reply.val :=
  reply.property.replays

end Head


section Registry

variable {names : Names} {atoms : Atoms} (forms : Resolver names) (read : AtomReader atoms)

/-- Bind the emitted structural code to the checked original source, not
to a preselected result. The guard decision runs again upon lookup. -/
structure Binding where
  site : ScopedProof
  head : Head site
  code : Key
  named : (view forms read).key site = some code

def register {site : ScopedProof} (head : Head site) : Option (Binding forms read) :=
  match seen : (view forms read).key site with
  | none => none
  | some code => some ⟨site, head, code, seen⟩

theorem register_exact {site : ScopedProof} (head : Head site) {code : Key}
    (known : (view forms read).key site = some code) :
    register forms read head = some ⟨site, head, code, known⟩ := by
  unfold register
  split
  · rename_i noKey
    rw [known] at noKey
    contradiction
  · rename_i found actual
    have same := Option.some.inj (actual.symm.trans known)
    subst found
    rfl

/-- Every registered context can choose its own finite generators. -/
structure Registry where
  entries : List (Binding forms read)
  generators : ∀ {c : Presheaf.{0}} {n : Nat}, Telescope c n → Option (FiniteGenerators c)

variable (registry : Registry forms read)

structure Match (site : ScopedProof) where
  entry : Binding forms read
  listed : entry ∈ registry.entries
  anchor : entry.site = site

def Match.head {site : ScopedProof} (found : Match forms read registry site) : Head site :=
  found.anchor ▸ found.entry.head

private def candidate (site : ScopedProof) (code : Key)
    (actual : (view forms read).key site = some code)
    (entry : {entry // entry ∈ registry.entries}) : Option (Match forms read registry site) :=
  if same : entry.val.code = code then
    some ⟨entry.val, entry.property, (view forms read).reflects (same ▸ entry.val.named) actual⟩
  else none

/-- Compare only reflected finite keys. A positive match transports the
whole checked original head to the exact queried native proof. -/
def lookup (site : ScopedProof) : Option (Match forms read registry site) :=
  match seen : (view forms read).key site with
  | none => none
  | some code => registry.entries.attach.findSome? (candidate forms read registry site code seen)

theorem lookup_of_named (site : ScopedProof) (entry : Binding forms read) (listed : entry ∈ registry.entries)
    (named : (view forms read).key site = some entry.code) : (lookup forms read registry site).isSome = true := by
  unfold lookup
  split
  · rename_i noKey
    rw [named] at noKey
    contradiction
  · rename_i actual seen
    have same := Option.some.inj (named.symm.trans seen)
    exact List.findSome?_isSome_iff.mpr ⟨⟨entry, listed⟩, List.mem_attach _ _, by simp [candidate, same]⟩

def findMixed (site : ScopedProof) : Option (Hit site) :=
  (lookup forms read registry site).bind fun found =>
    withField (registry.generators site.scope) fun basis => found.head.selectMixed basis

theorem findMixed_available {site : ScopedProof} {known : Match forms read registry site}
    {basis : FiniteGenerators site.context}
    (matched : lookup forms read registry site = some known) (available : registry.generators site.scope = some basis) :
    (findMixed forms read registry site).isSome = true ↔ known.head.MixedFull := by
  simp only [findMixed, matched, Option.bind_some, available, withField]
  exact known.head.selectMixed_iff basis

theorem findMixed_none_of_noFull {site : ScopedProof} {known : Match forms read registry site}
    {basis : FiniteGenerators site.context}
    (matched : lookup forms read registry site = some known) (available : registry.generators site.scope = some basis)
    (noneFull : ¬ known.head.MixedFull) : findMixed forms read registry site = none := by
  simp only [findMixed, matched, Option.bind_some, available, withField]
  exact (known.head.selectMixed_none_iff basis).mpr noneFull

/-- A successful mixed lookup retains the actual matched head and the
    generating basis used to select its exact reply. -/
theorem findMixed_reads {site : ScopedProof} {hit : Hit site}
    (selected : findMixed forms read registry site = some hit) :
    ∃ matched basis, lookup forms read registry site = some matched ∧
      registry.generators site.scope = some basis ∧ matched.head.selectMixed basis = some hit := by
  unfold findMixed at selected
  obtain ⟨matched, named, offered⟩ := Option.bind_eq_some_iff.mp selected
  cases supplied : registry.generators site.scope with
  | none => simp only [supplied, withField, reduceCtorEq] at offered
  | some basis => exact ⟨matched, basis, named, rfl, by simpa only [supplied, withField] using offered⟩

private theorem different {site : ScopedProof} (reply : Hit site) : site.proof ≠ reply.target := by
  intro same
  exact (Nat.ne_of_lt reply.decreases) (congrArg (fun proof => sizeOf proof.proof.tree) same.symm)

def strategyInspection {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    {A : Small c} {a : Section A} (proof : NativeJudgement true scope a) :
    Option (Inspection strategyRoots.moves proof) :=
  let site := ScopedProof.ofProof (pack proof)
  (lookup forms read registry site).bind fun found =>
    withField (registry.generators site.scope) (found.head.strategyInspection)

private theorem exact_different {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    {before after : NativeCutProof scope} (step : Integrated.Exact before after) : before ≠ after := by
  intro same
  subst after
  have reachable := Integrated.exact_stronglyNormalizing.apply before
  induction reachable with
  | intro current _ descend => exact descend current step step

/-- Raw entries use the exact original strategy inspection. Pushed entries
provide a mixed full-wall root in the additional exact relation. -/
def hints : ResidualReceiptDiscovery.Hints := fun proof =>
  match strategyInspection forms read registry proof with
  | some (.found ⟨reduct, move⟩) =>
    let native : NativeCutProof.Compatible strategyRoots (pack proof) (pack reduct) :=
      .atProof (.root move)
    let step : Integrated.Exact (pack proof) (pack reduct) :=
      .inl (.inl (.inr (native.weakenRoots (larger := Rebuilt.exactRoots) (.inl ·))))
    some (CertifiedResidualReplay.PrefixReceipt.ofPacked (.single step) (exact_different step))
  | _ => (findMixed forms read registry (ScopedProof.ofProof (pack proof))).map fun reply =>
    CertifiedResidualReplay.PrefixReceipt.ofPacked (.single reply.exact) (different reply)

def findProperCover (site : ScopedProof) :
    Option {next // CoveringKan.Root site.proof next} :=
  (lookup forms read registry site).bind fun found =>
    withField (registry.generators site.scope) (found.head.properCover)

end Registry


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedKanSelection
