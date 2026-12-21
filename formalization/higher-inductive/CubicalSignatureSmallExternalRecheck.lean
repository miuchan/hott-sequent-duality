import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignatureSmallExternalRecheck

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt SectionAt Synthesized Term)
open SignatureExternalProducts (Argument Host Product ProductHead)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart observeMember decodedMap_observe)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

section SmallCut

variable (product : Product Γ)

private theorem cast_section_name
    {F G : Fibrant.{u+1,u} Γ} (same : F = G) (value : SectionAt F) :
    (cast (congrArg SectionAt same) value).term.name =
      value.term.name.thenMap ((congrArg (fun t : Fibrant.{u+1,u} Γ => Map t.family.total G.family.total) same).mpr
        (Map.identityMap G.family.total)) := by
  cases same
  exact Map.equal_of_apply_eq fun _ => rfl

private abbrev encoded (value : MemberAt product.form.name) :=
  value.term.name.thenMap product.encodeNative

private theorem encoded_at (value : MemberAt product.form.name) {d : Nat} (point : Γ.At d) :
    ((encoded product value).apply point).1 = point := by
  let selected := cast (congrArg SectionAt product.form_decodes) value
  let compress := SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family
  have name : selected.term.name.thenMap compress = encoded product value :=
    (congrArg (fun map => map.thenMap compress) (cast_section_name product.form_decodes value)).trans
      (Map.equal_of_apply_eq fun _ => rfl)
  exact (congrArg (fun map => (map.apply point).1) name).symm.trans (selected.atParameter point)

/-- The ordinary branch of the checker opens exactly its selected
small function, including the original bound external argument. -/
theorem apply_projected (function : MemberAt product.form.name) (argument : Argument product.domain)
    {d : Nat} (point : Γ.At d) :
    (SignatureLexical.decodedMap argument.term.name product.body.name).value.apply
      ((product.apply function argument).term.name.apply point) =
    DependentProduct.evaluate ((encoded product function).apply point) (argument.term.name.apply point)
      ((argument.over point).trans (encoded_at product function point).symm) := by
  let selected := cast (congrArg SectionAt product.form_decodes) function
  let compress := SmallDisplayedProducts.encodeMap product.domain.family product.codomain.family
  let entry := argument.term.name.apply point
  have exactFunction : (selected.term.name.thenMap compress).apply (product.domain.family.projection.apply entry) =
      (encoded product function).apply point := by
    exact (congrArg (selected.term.name.thenMap compress).apply (argument.over point)).trans
      (congrArg (fun map => (map.thenMap compress).apply point) (cast_section_name product.form_decodes function))
  have cut := (product.apply_reads function argument point).trans
    (congrArg (fun map => map.apply point) (product.cut_executes function argument))
  exact cut.trans (DependentProduct.evaluate_eq exactFunction rfl
    (selected.atParameter (product.domain.family.projection.apply entry)).symm
    ((argument.over point).trans (encoded_at product function point).symm))

theorem apply_observe_congr {first next : MemberAt product.form.name}
    (named : first.term.name = next.term.name) (argument : Argument product.domain) :
    observeMember (product.apply first argument) = observeMember (product.apply next argument) := by
  apply Map.equal_of_apply_eq
  intro d point
  let read := (Russell.decoded.reindexFamilyMap product.body.name).value
  have observe (fn : MemberAt product.form.name) :
      (observeMember (product.apply fn argument)).apply point =
        read.apply ((SignatureLexical.decodedMap argument.term.name product.body.name).value.apply
          ((product.apply fn argument).term.name.apply point)) :=
    congrArg (fun map => map.apply ((product.apply fn argument).term.name.apply point))
      (decodedMap_observe argument.term.name product.body.name).symm
  have exactFunction : (encoded product first).apply point = (encoded product next).apply point :=
    congrArg (fun (map : Map Γ (Russell.decodeFibrant product.form.name).family.total) =>
      product.encodeNative.apply (map.apply point)) named
  exact (observe first).trans ((congrArg read.apply ((apply_projected product first argument point).trans
    ((DependentProduct.evaluate_eq
      exactFunction rfl
      ((argument.over point).trans (encoded_at product first point).symm)
      ((argument.over point).trans (encoded_at product next point).symm)).trans
      (apply_projected product next argument point).symm))).trans (observe next).symm)

variable (change : Map Δ Γ)

/-- Move the selected current function to the original product's
transported code through its Kan-preserving Π comparison. -/
def forwardFunction (fn : MemberAt (product.reindex change).form.name) :
    MemberAt (change.thenMap product.form.name) :=
  let iso := product.form_reindexIso change
  ⟨Term.named (fn.term.name.thenMap iso.forward.value), fun point =>
    (iso.forward.over (fn.term.name.apply point)).trans (fn.atParameter point)⟩

private theorem member_cast_at {code nextCode : Map Δ russellUniverse.{u}} (same : code = nextCode) (fn : MemberAt code)
    {d : Nat} (point : Δ.At d) :
    (show MemberAt nextCode from same ▸ fn).term.name.apply point =
      cast (congrArg (fun code => (Russell.decodeFibrant code).family.total.At d) same) (fn.term.name.apply point) := by
  cases same
  rfl

/-- The native function observation of the canonical product map is
that of transport at the strict transported code name. -/
theorem forwardFunction_observe (fn : MemberAt (product.reindex change).form.name) :
    observeMember (forwardFunction product change fn) =
      observeMember (show MemberAt (change.thenMap product.form.name) from product.form_reindex change ▸ fn) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply congrArg (Russell.decoded.reindexFamilyMap (change.thenMap product.form.name)).value.apply
  exact (product.form_reindexIso_forward_cast change (fn.term.name.apply point)).trans
    (member_cast_at (product.form_reindex change) fn point).symm

theorem forward_cut (fn : MemberAt (product.reindex change).form.name)
    (argument : Argument (product.domain.reindex change)) :
    observeMember (product.applyAlong change (forwardFunction product change fn) argument) =
      observeMember ((product.reindex change).apply fn argument) := by
  let iso := product.form_reindexIso change
  let moved := forwardFunction product change fn
  let restored : MemberAt (product.reindex change).form.name :=
    ⟨Term.named (moved.term.name.thenMap iso.backward.value), fun point =>
      (iso.backward.over (moved.term.name.apply point)).trans (moved.atParameter point)⟩
  have named : restored.term.name = fn.term.name := by
    apply Map.equal_of_apply_eq
    intro d point
    exact iso.backward_forward (fn.term.name.apply point)
  exact apply_observe_congr (product.reindex change) named argument


/-- Matching function charts and actual checked arguments imply small
application naturality between the two ordinary current-headed cuts. -/
theorem smallCut_chart
    (old : MemberAt product.form.name) (next : MemberAt (product.reindex change).form.name)
    (function : MemberChart change old (forwardFunction product change next))
    (argument : Argument product.domain) (supplied : Argument (product.domain.reindex change))
    (named : product.originalArgument change supplied = change.thenMap argument.term.name) :
    MemberChart change (product.apply old argument) ((product.reindex change).apply next supplied) := by
  let pulled := forwardFunction product change next
  let lifted := SignatureLexical.member change product.form.name (change.thenMap old.term.name)
    (fun point => old.atParameter (change.apply point))
  have exactFunction := function.recovers change
  change pulled.term.name = lifted.term.name at exactFunction
  let origin := SignatureLexical.decodedMap change product.form.name
  have oldName : pulled.term.name.thenMap origin.value = change.thenMap old.term.name := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => origin.value.apply (map.apply point)) exactFunction).trans
      (SignatureLexical.member_reads change product.form.name (change.thenMap old.term.name)
        (fun p => old.atParameter (change.apply p)) point)
  have historical : product.originalFunction change pulled = change.thenMap (encoded product old) :=
    (congrArg (fun map => map.thenMap product.encodeNative) oldName).trans
      (Map.equal_of_apply_eq fun _ => rfl)
  constructor
  · exact (congrArg (fun map => map.thenMap product.body.name) named).trans (Map.equal_of_apply_eq fun _ => rfl)
  · rw [← forward_cut product change next supplied]
    apply Map.equal_of_apply_eq
    intro d point
    let projection := (product.domain.family.reindexFamilyMap change).value
    let localBody := (product.reindex change).body.name
    let value := product.applyAlong change pulled supplied
    let localRead := SignatureLexical.decodedMap supplied.term.name localBody
    let originRead := SignatureLexical.decodedMap projection product.body.name
    let observe := (Russell.decoded.reindexFamilyMap product.body.name).value
    have nextObserve : (observeMember value).apply point =
        observe.apply ((product.originalResult change supplied value).apply point) := by
      let localValue := localRead.value.apply (value.term.name.apply point)
      exact (congrArg (fun map => map.apply (value.term.name.apply point))
        (decodedMap_observe supplied.term.name localBody)).symm.trans
        (congrArg (fun map => map.apply localValue) (decodedMap_observe projection product.body.name)).symm
    let source := change.apply point
    have oldObserve : (observeMember (product.apply old argument)).apply source =
        observe.apply ((SignatureLexical.decodedMap argument.term.name product.body.name).value.apply
          ((product.apply old argument).term.name.apply source)) :=
      (congrArg (fun map => map.apply ((product.apply old argument).term.name.apply source))
        (decodedMap_observe argument.term.name product.body.name)).symm
    refine nextObserve.trans ((congrArg observe.apply ?_).trans oldObserve.symm)
    exact (product.applyAlong_projected change pulled supplied point).trans
      ((DependentProduct.evaluate_eq
        (congrArg (fun map => map.apply point) historical) (congrArg (fun map => map.apply point) named)
        (product.originalApplication_fits change pulled supplied point)
        ((argument.over source).trans (encoded_at product old source).symm)).trans
          (apply_projected product old argument source).symm)

end SmallCut

section Reads

/-- The actual erasure and both native host reads for a small application. -/
structure CutRead (host : Host.{u}) (entry : Value Γ) (token : Nat) where
  code : Map Γ russellUniverse.{u}
  member : MemberAt code
  erased : entry.eraseCore = some (.member code member)
  head : ProductHead code
  productRead : host.product Γ code = some head
  argument : Argument head.product.domain
  argumentRead : host.argument Γ head.product.domain token = some argument

namespace CutRead

variable {host : Host.{u}} {entry : Value Γ} {token : Nat} (read : CutRead host entry token)

def function : MemberAt read.head.product.form.name :=
  read.head.formed.symm ▸ read.member

abbrev resultCode := read.argument.term.name.thenMap read.head.product.body.name

def result : MemberAt read.resultCode :=
  read.head.product.apply read.function read.argument

abbrev value : Value Γ := .core (.member read.resultCode read.result)

end CutRead

variable {host : Host.{u}} {nextHost : Host.{u}} {entry : Value Γ} {shifted : Value Δ} {token : Nat}
  (change : Map Δ Γ) (old : CutRead host entry token) (next : CutRead nextHost shifted token)

/-- Compare just the source data selected by each checker: the
reindexed product, matched function after the canonical comparison,
and the original name of the independently checked external section. -/
structure CutChart : Prop where
  product : next.head.product = old.head.product.reindex change
  function : MemberChart change old.function
    (forwardFunction old.head.product change
      (cast (congrArg (fun p : Product Δ => MemberAt p.form.name) product) next.function))
  argument : old.head.product.originalArgument change
      (cast (congrArg (fun p : Product Δ => Argument p.domain) product) next.argument) =
    change.thenMap old.argument.term.name

/-- Checkers whose external argument read returns the genuine
Cartesian section can obtain the required argument chart directly. -/
theorem CutChart.ofCartesianArgument
    (product : next.head.product = old.head.product.reindex change)
    (function : MemberChart change old.function
      (forwardFunction old.head.product change
        (cast (congrArg (fun p : Product Δ => MemberAt p.form.name) product) next.function)))
    (argument : cast (congrArg (fun p : Product Δ => Argument p.domain) product) next.argument =
      SignatureKaposiKovacsSyntax.ExternalTheory.pullArgument change old.argument) :
    CutChart change old next :=
  ⟨product, function, (congrArg (old.head.product.originalArgument change) argument).trans
    (SignatureKaposiKovacsSyntax.ExternalTheory.pulledArgument_over change old.argument)⟩

private theorem compare_cut (product : Product Γ) {target : Product Δ}
    (same : target = product.reindex change) (f : MemberAt product.form.name) (g : MemberAt target.form.name)
    (a : Argument product.domain) (b : Argument target.domain)
    (functions : MemberChart change f (forwardFunction product change
      (cast (congrArg (fun p : Product Δ => MemberAt p.form.name) same) g)))
    (arguments : product.originalArgument change
        (cast (congrArg (fun p : Product Δ => Argument p.domain) same) b) = change.thenMap a.term.name) :
    MemberChart change (product.apply f a) (target.apply g b) := by
  subst target
  exact smallCut_chart product change f g functions a b arguments

theorem CutChart.result (chart : CutChart change old next) :
    MemberChart change old.result next.result :=
  compare_cut change old.head.product chart.product old.function next.function old.argument next.argument
    chart.function chart.argument

end Reads

section Native

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureCompleteTerms (Raw OutputReader Supplier)
open SignatureCompleteSignature (termAdapter)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value) (output : OutputReader environment Value)

set_option hygiene false in
local notation "Check" host:arg =>
  SignatureCompleteTerms.elaborateWithOutput registry environment host full supplier
    (termAdapter environment.localCompiler.identity host) output

/-- Replay the literal small application branch with the host table
and selected external argument returned by its own lookup functions. -/
theorem externalApply_of_read (host : Host.{u}) (locals : List (Value Γ)) (source : Raw registry)
    {entry : Value Γ} {token : Nat} (checked : (Check host) Γ locals source = some entry)
    (read : CutRead host entry token) :
    (Check host) Γ locals (.externalApply source token) = some read.value := by
  change (do
    let .member code actual ← ((Check host) Γ locals source).bind Value.eraseCore | none
    let head ← host.product Γ code
    let arg ← host.argument Γ head.product.domain token
    return Value.core (head.apply actual arg)) = _
  simp only [Option.bind_eq_bind, checked, Option.bind_some, read.erased, read.productRead, read.argumentRead]
  rfl

/-- The real output-aware lexical elaborator replays both actual
selected small cuts, and the selected native result reads the same
member in the transported dependent type. -/
theorem externalApply_rechecks
    (host nextHost : Host.{u}) (change : Map Δ Γ)
    (locals : List (Value Γ)) (shifted : List (Value Δ)) (source : Raw registry)
    {entry : Value Γ} {nextEntry : Value Δ} {token : Nat}
    (checked : (Check host) Γ locals source = some entry)
    (nextChecked : (Check nextHost) Δ shifted source = some nextEntry)
    (old : CutRead host entry token) (next : CutRead nextHost nextEntry token)
    (aligned : CutChart change old next) :
    (Check host) Γ locals (.externalApply source token) = some old.value ∧
      (Check nextHost) Δ shifted (.externalApply source token) = some next.value ∧
      MemberChart change old.result next.result :=
  ⟨externalApply_of_read registry environment full supplier output host locals source checked old,
    externalApply_of_read registry environment full supplier output nextHost shifted source nextChecked next,
    aligned.result change old next⟩

/-- Invert a successful small application to recover precisely the
child, product head and external argument selected by the compiler. -/
theorem externalApply_reads (host : Host.{u}) (locals : List (Value Γ)) (source : Raw registry)
    {selected : Value Γ} {token : Nat}
    (checked : (Check host) Γ locals (.externalApply source token) = some selected) :
    ∃ entry, (Check host) Γ locals source = some entry ∧
      ∃ read : CutRead host entry token, selected = read.value := by
  change (((Check host) Γ locals source).bind Value.eraseCore).bind
    (fun observed => match observed with
      | .member code member =>
        (host.product Γ code).bind fun head =>
          (host.argument Γ head.product.domain token).bind fun arg => some (Value.core (head.apply member arg))
      | _ => none) = _ at checked
  obtain ⟨observed, reached, cut⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨entry, child, erased⟩ := Option.bind_eq_some_iff.mp reached
  cases observed with
  | code _ | codePath _ _ => cases cut
  | member code member =>
    obtain ⟨head, found, application⟩ := Option.bind_eq_some_iff.mp cut
    obtain ⟨argument, checkedArgument, exactValue⟩ := Option.bind_eq_some_iff.mp application
    let read : CutRead host entry token := ⟨code, member, erased, head, found, argument, checkedArgument⟩
    exact ⟨entry, child, read, (Option.some.inj exactValue).symm⟩

/-- An accepted source application can be replayed using a new host
recheck only at the source-selected product and argument. -/
theorem externalApply_replay
    (host nextHost : Host.{u}) (change : Map Δ Γ)
    (locals : List (Value Γ)) (shifted : List (Value Δ)) (source : Raw registry)
    {oldValue : Value Γ} {token : Nat}
    (checked : (Check host) Γ locals (.externalApply source token) = some oldValue)
    (recheck : ∀ {entry : Value Γ}, (Check host) Γ locals source = some entry →
      (old : CutRead host entry token) →
      ∃ nextEntry, (Check nextHost) Δ shifted source = some nextEntry ∧
        ∃ next : CutRead nextHost nextEntry token, CutChart change old next) :
    ∃ nextValue, (Check nextHost) Δ shifted (.externalApply source token) = some nextValue ∧
      ∃ (oldCode : Map Γ russellUniverse.{u}) (old : MemberAt oldCode)
        (nextCode : Map Δ russellUniverse.{u}) (next : MemberAt nextCode),
        oldValue.eraseCore = some (.member oldCode old) ∧
        nextValue.eraseCore = some (.member nextCode next) ∧ MemberChart change old next := by
  obtain ⟨entry, child, old, rfl⟩ :=
    externalApply_reads registry environment full supplier output host locals source checked
  obtain ⟨nextEntry, nextChild, next, aligned⟩ := recheck child old
  have native := externalApply_of_read registry environment full supplier output nextHost shifted source nextChild next
  exact ⟨next.value, native, old.resultCode, old.result, next.resultCode, next.result,
    rfl, rfl, aligned.result change old next⟩


end Native

end
end NatCubical.Glue.Sections.SignatureSmallExternalRecheck
