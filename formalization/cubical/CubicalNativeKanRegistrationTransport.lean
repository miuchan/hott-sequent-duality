import CubicalNativeSourceFormationRegistration
import CubicalNativeWrittenKanRegistrations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.NameRetention

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

variable {old extended : Names} {c : Presheaf.{0}} {A : Small c} {form : Derivation c A}

/-- Old numeric names keep their exact primitive meanings. -/
abbrev Retains (old extended : Names) : Prop :=
  ∀ {index : Nat} {payload : Payload}, old.lookup index = some payload → extended.lookup index = some payload

def Retains.located (retains : Retains old extended) {payload : Payload}
    (known : Located old payload) : Located extended payload :=
  ⟨known.name, retains known.reads⟩

theorem Retains.ofRegistered {probe : SourceRegistration.Compare} {initial : SourceRegistration.Table}
    {input : List Payload} (registration : SourceRegistration.Registered probe initial input) :
    Retains initial.names registration.registry.table.names :=
  fun found => registration.retains_name found

/-- A retained certificate has the same actual native formation, with
    the same primitive names at every constructor. -/
def lift (retains : Retains old extended) :
    {c : Presheaf.{0}} → {A : Small c} → {form : Derivation c A} →
      Certificate old form → Certificate extended form
  | _, _, _, .given key => .given (retains.located key)
  | _, _, _, .code key => .code (retains.located key)
  | _, _, _, .pi domain body => .pi (lift retains domain) (lift retains body)
  | _, _, _, .sigma domain body => .sigma (lift retains domain) (lift retains body)
  | _, _, _, .path body key => .path (lift retains body) (retains.located key)
  | _, _, _, .glue base part key => .glue (lift retains base) (lift retains part) (retains.located key)
  | _, _, _, .pull body key => .pull (lift retains body) (retains.located key)
termination_by structural _ _ _ certificate => certificate

theorem lift_descriptor (retains : Retains old extended) (certificate : Certificate old form) :
    (lift retains certificate).descriptor = certificate.descriptor := by
  induction certificate <;> simp only [lift, Certificate.descriptor, Retains.located, *]

/-- The new resolver may read additional formations. A previously
    certified formation is read with its original descriptor. -/
theorem certify_retained (retains : Retains old extended) (resolve : Resolver extended)
    (complete : resolve.Complete) (certificate : Certificate old form) :
    ∃ found, certify resolve form = some found ∧ found.descriptor = certificate.descriptor := by
  let moved := lift retains certificate
  obtain ⟨found, reads⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete moved)
  exact ⟨found, reads, ((Certificate.compare_exact found moved).mpr rfl).trans (lift_descriptor retains certificate)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation.NameRetention

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.KanRegistrationTransport

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver certify)
open GeneratedFormation.NameRetention (Retains certify_retained)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedKanSelection (Atoms AtomReader Coded Key)
open DependentPaths (Ambient endpointSite)

variable {old extended : Names} {atoms : Atoms} {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- Keep the formation code, cap, ordered walls and conversion
    envelope at their original native proofs. -/
def liftCode (retains : Retains old extended) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    {proof : NativeJudgement true scope a} → Coded old atoms proof → Coded extended atoms proof
  | _, _, _, _, _, _, .kan formation cap rows => .kan (GeneratedFormation.NameRetention.lift retains formation) cap rows
  | _, _, _, _, _, _, .convert formation iso operand =>
    .convert (GeneratedFormation.NameRetention.lift retains formation) iso (liftCode retains operand)
termination_by _ _ _ _ _ proof _ => proof.conversionCount
decreasing_by exact Nat.lt_succ_self _

theorem liftCode_key (retains : Retains old extended) {proof : NativeJudgement true scope a}
    (coded : Coded old atoms proof) : (liftCode retains coded).key = coded.key := by
  induction coded with
  | kan formation cap rows =>
    rw [liftCode.eq_def]
    simp only [Coded.key, GeneratedFormation.NameRetention.lift_descriptor]
  | convert formation iso operand ih =>
    rw [liftCode.eq_def]
    simp only [Coded.key, GeneratedFormation.NameRetention.lift_descriptor, ih]

private def withField {X : Type u} {Y : Type v} (value : Option X) (next : X → Option Y) : Option Y :=
  match value with
  | none => none
  | some answer => next answer

variable (forms : Resolver old) (resolve : Resolver extended) (read : AtomReader atoms)

private theorem quote_kan {names : Names} (reader : Resolver names)
    {width : Nat} (faces : Fin width → DependentKan.Exterior c) {ambient : Ambient c}
    (form : Derivation _ ambient) {capMember : Section (ambient.reindex (endpointSite c false))}
    {sideMembers : DependentKan.Sides faces ambient}
    (cap : NativeJudgement true scope capMember)
    (walls : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (sideMembers i))
    (fits : DependentKan.Valid faces capMember sideMembers) :
    ScopedKanSelection.quote reader read (.kan faces form cap walls fits) =
      withField (certify reader form) fun formation =>
        withField (read (.premise (ScopedProof.ofProof (pack cap)))) fun capName =>
          withField (allTable fun i =>
            (read (.exterior (faces i))).bind fun face =>
              (read (.premise (ScopedProof.ofProof (pack (walls i))))).map fun wall => (face, wall)) fun rows =>
            some (.kan formation capName rows) :=
  rfl

private theorem quote_convert {names : Names} (reader : Resolver names) {B : Small c}
    (form : Derivation c B) (iso : FibrantIso A B) (proof : NativeJudgement true scope a) :
    ScopedKanSelection.quote reader read (.convert form iso proof) =
      withField (certify reader form) fun formation =>
        withField (read (.iso iso)) fun isoName =>
          (ScopedKanSelection.quote reader read proof).map (.convert formation isoName) :=
  rfl

/-- Re-reading a previously coded Kan proof preserves its key using the
    same cap, ordered wall names and conversion observations. -/
theorem quote_retained (retains : Retains old extended) (complete : resolve.Complete) {proof : NativeJudgement true scope a} {coded : Coded old atoms proof}
    (seen : ScopedKanSelection.quote forms read proof = some coded) :
    ∃ found, ScopedKanSelection.quote resolve read proof = some found ∧ found.key = coded.key := by
  induction coded with
  | @kan width site faces ambient form capMember sides cap walls fits formation capName rows =>
    rw [quote_kan] at seen ⊢
    cases oldForm : certify forms form with
    | none => simp only [oldForm, withField, reduceCtorEq] at seen
    | some oldCertificate =>
      obtain ⟨newCertificate, newForm, same⟩ := certify_retained retains resolve complete oldCertificate
      rw [newForm]
      cases oldCap : read (.premise (ScopedProof.ofProof (pack cap))) with
      | none => simp only [oldForm, oldCap, withField, reduceCtorEq] at seen
      | some capKey =>
        cases oldRows : allTable (fun i =>
          (read (.exterior (faces i))).bind fun face =>
            (read (.premise (ScopedProof.ofProof (pack (walls i))))).map fun wall => (face, wall)) with
        | none => simp only [oldForm, oldCap, oldRows, withField, reduceCtorEq] at seen
        | some rowKeys =>
          simp only [oldForm, oldCap, oldRows, withField] at seen
          simp only [withField]
          exact ⟨_, rfl, by rw [← Option.some.inj seen]; simp only [Coded.key, same]⟩
  | @convert site A B a form iso operand formation isoName previous ih =>
    rw [quote_convert] at seen ⊢
    cases oldForm : certify forms form with
    | none => simp only [oldForm, withField, reduceCtorEq] at seen
    | some oldCertificate =>
      obtain ⟨newCertificate, newForm, same⟩ := certify_retained retains resolve complete oldCertificate
      rw [newForm]
      cases oldIso : read (.iso iso) with
      | none => simp only [oldForm, oldIso, withField, reduceCtorEq] at seen
      | some isoKey =>
        simp only [oldForm, oldIso, withField] at seen
        obtain ⟨oldChild, childFound, oldCode⟩ := Option.map_eq_some_iff.mp seen
        have sameChild : oldChild = previous := by
          cases oldCode
          rfl
        subst oldChild
        obtain ⟨newChild, childRead, childCode⟩ := ih childFound
        simp only [withField, childRead, Option.map_some]
        exact ⟨_, rfl, by rw [← oldCode]; simp only [Coded.key, same, childCode]⟩

private theorem view_shape {names : Names} (reader : Resolver names) (site : ScopedProof) :
    (ScopedKanSelection.view reader read).key site =
      withField (read (.scope site.scope)) fun scopeName =>
        (ScopedKanSelection.quote reader read site.proof.proof).map
          (fun code => (⟨scopeName.index, code.key⟩ : Key)) := by
  unfold ScopedKanSelection.view
  change Option.map _ (withField (read (.scope site.scope)) _) = _
  cases read (.scope site.scope) with
  | none => rfl
  | some named => cases ScopedKanSelection.quote reader read site.proof.proof <;> rfl

/-- A previously named native Kan premise is named by the same exact
    structural key after extending its formation name table. -/
theorem key_retained (retains : Retains old extended) (complete : resolve.Complete)
    {site : ScopedProof} {key : Key} (seen : (ScopedKanSelection.view forms read).key site = some key) :
    (ScopedKanSelection.view resolve read).key site = some key := by
  rw [view_shape] at seen ⊢
  cases namedScope : read (.scope site.scope) with
  | none => simp only [namedScope, withField, reduceCtorEq] at seen
  | some scopeKey =>
    rw [namedScope] at seen
    change (ScopedKanSelection.quote forms read site.proof.proof).map (fun code => ⟨scopeKey.index, code.key⟩) =
      some key at seen
    obtain ⟨prior, priorRead, keyRead⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨next, nextRead, same⟩ := quote_retained forms resolve read retains complete priorRead
    simp only [withField, nextRead, Option.map_some, same, keyRead]

section Rebind

variable (retains : Retains old extended) (complete : resolve.Complete)

/-- The checked head, exact key and position in the table are reused. -/
def rebindBinding (entry : ScopedKanSelection.Binding forms read) : ScopedKanSelection.Binding resolve read :=
  ⟨entry.site, entry.head, entry.code, key_retained forms resolve read retains complete entry.named⟩

def rebind (table : ScopedKanSelection.Registry forms read) : ScopedKanSelection.Registry resolve read :=
  ⟨table.entries.map (rebindBinding forms resolve read retains complete), table.generators⟩

theorem rebind_codes (table : ScopedKanSelection.Registry forms read) :
    (rebind forms resolve read retains complete table).entries.map ScopedKanSelection.Binding.code =
      table.entries.map ScopedKanSelection.Binding.code := by
  simp only [rebind, List.map_map, Function.comp_def, rebindBinding]

theorem rebind_generators (table : ScopedKanSelection.Registry forms read) (site : Telescope c n) :
    (rebind forms resolve read retains complete table).generators site = table.generators site :=
  rfl

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : WrittenNat.Recognizer} {written : Written scope decls goal}

def rebindSource (entry : WrittenKanRegistrations.SourceBinding forms read host recognizer written) :
    WrittenKanRegistrations.SourceBinding resolve read host recognizer written :=
  ⟨entry.checked, entry.key, key_retained forms resolve read retains complete entry.named⟩

theorem rebindSource_bind (entry : WrittenKanRegistrations.SourceBinding forms read host recognizer written) :
    WrittenKanRegistrations.bind resolve read entry.checked = some (rebindSource forms resolve read retains complete entry) :=
  WrittenKanRegistrations.bind_exact resolve read entry.checked
    (key_retained forms resolve read retains complete entry.named)

private theorem rebind_filter (items : List (ScopedKanSelection.Binding forms read)) (key : Key) :
    (items.filter (fun entry => decide (entry.code ≠ key))).map (rebindBinding forms resolve read retains complete) =
      (items.map (rebindBinding forms resolve read retains complete)).filter (fun entry => decide (entry.code ≠ key)) := by
  rw [List.filter_map]
  rfl

/-- Source replacement continues to put the new head first and
    retains the exact relative order of all other keys. -/
theorem rebind_add (table : ScopedKanSelection.Registry forms read)
    (entry : WrittenKanRegistrations.SourceBinding forms read host recognizer written) :
    rebind forms resolve read retains complete (WrittenKanRegistrations.add forms read table entry) =
      WrittenKanRegistrations.add resolve read (rebind forms resolve read retains complete table)
        (rebindSource forms resolve read retains complete entry) := by
  apply congrArg (fun items => ScopedKanSelection.Registry.mk items table.generators)
  change (entry.binding forms read :: table.entries.filter (fun other => decide (other.code ≠ entry.key))).map
      (rebindBinding forms resolve read retains complete) =
    (rebindSource forms resolve read retains complete entry).binding resolve read ::
      (table.entries.map (rebindBinding forms resolve read retains complete)).filter
        (fun other => decide (other.code ≠ entry.key))
  rw [List.map_cons, rebind_filter forms resolve read retains complete]
  rfl

private theorem lookup_binding {names : Names} (reader : Resolver names)
    (table : ScopedKanSelection.Registry reader read) {site : ScopedProof} {key : Key}
    (known : (ScopedKanSelection.view reader read).key site = some key) :
    (ScopedKanSelection.lookup reader read table site).map ScopedKanSelection.Match.entry =
      table.entries.find? (fun item => decide (item.code = key)) := by
  unfold ScopedKanSelection.lookup
  split
  · rename_i absent
    rw [known] at absent
    contradiction
  · rename_i observed exactKey
    have same : observed = key := Option.some.inj (exactKey.symm.trans known)
    subst observed
    rw [List.map_findSome?]
    calc
      _ = table.entries.attach.findSome? (fun item =>
          Option.guard (fun entry : ScopedKanSelection.Binding reader read => decide (entry.code = key)) item.val) := by
        apply congrArg (fun select => table.entries.attach.findSome? select)
        funext item
        change (if same : item.val.code = key then
          some (⟨item.val, item.property,
            (ScopedKanSelection.view reader read).reflects (same ▸ item.val.named) exactKey⟩ :
              ScopedKanSelection.Match reader read table site)
          else none).map ScopedKanSelection.Match.entry = _
        by_cases agrees : item.val.code = key <;> simp [agrees, Option.guard]
      _ = _ := by
        rw [← List.findSome?_guard]
        have selection := List.findSome?_map
          (p := Option.guard (fun item : ScopedKanSelection.Binding reader read => decide (item.code = key)))
          (f := Subtype.val) (l := table.entries.attach)
        rw [List.attach_map_subtype_val] at selection
        exact selection.symm

theorem rebind_lookup_binding (table : ScopedKanSelection.Registry forms read) {site : ScopedProof} {key : Key}
    (known : (ScopedKanSelection.view forms read).key site = some key) :
    (ScopedKanSelection.lookup resolve read (rebind forms resolve read retains complete table) site).map
        ScopedKanSelection.Match.entry =
      ((ScopedKanSelection.lookup forms read table site).map ScopedKanSelection.Match.entry).map
        (rebindBinding forms resolve read retains complete) := by
  rw [lookup_binding read forms table known, lookup_binding read resolve (rebind forms resolve read retains complete table)
    (key_retained forms resolve read retains complete known)]
  change ((table.entries.map (rebindBinding forms resolve read retains complete)).find?
    (fun item => decide (item.code = key))) = _
  rw [List.find?_map]
  rfl

/-- Rebinding keeps the entire selected source head at every earlier
    successful lookup, including its position among repeated keys. -/
theorem rebind_lookup (table : ScopedKanSelection.Registry forms read) {site : ScopedProof}
    {found : ScopedKanSelection.Match forms read table site}
    (seen : ScopedKanSelection.lookup forms read table site = some found) :
    ScopedKanSelection.lookup resolve read (rebind forms resolve read retains complete table) site =
      some ⟨rebindBinding forms resolve read retains complete found.entry,
        List.mem_map.mpr ⟨found.entry, found.listed, rfl⟩, found.anchor⟩ := by
  have known : (ScopedKanSelection.view forms read).key site = some found.entry.code :=
    (congrArg (fun anchor => (ScopedKanSelection.view forms read).key anchor) found.anchor).symm.trans
      found.entry.named
  have sameBinding := rebind_lookup_binding forms resolve read retains complete table known
  rw [seen] at sameBinding
  obtain ⟨moved, movedRead, exactBinding⟩ := Option.map_eq_some_iff.mp sameBinding
  rw [movedRead]
  apply congrArg some
  cases moved
  cases exactBinding
  rfl

end Rebind

/-- A successful source registration supplies the complete target
    resolver as well as exact retention of every earlier name. -/
def rebindRegistered {probe : GeneratedFormation.SourceRegistration.Compare}
    {initial : GeneratedFormation.SourceRegistration.Table} {input : List GeneratedFormation.Payload}
    (registration : GeneratedFormation.SourceRegistration.Registered probe initial input)
    (forms : Resolver initial.names) (read : AtomReader atoms) (table : ScopedKanSelection.Registry forms read) :
    ScopedKanSelection.Registry registration.registry.resolve read :=
  rebind forms registration.registry.resolve read (Retains.ofRegistered registration) registration.registry.complete table

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.KanRegistrationTransport
