import CubicalNativeUnifiedExtendedHeadDecision
import CubicalNativeUnifiedCCHMNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PathGlueExposure

open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches endpointSite formPath pathType)
open ExpectedType (introducePath introduceGlue)
open FormationCompiler (Derivation)
open Lexical (TypeReading IntroductionSite choosePath chooseGlue)
open NativeCutProof (ofReading declaredPathRedex glueRedex)
open NativeCutProof.NatNormalization (strategyRoots)
open NativeCutProof.NatNormalization.PrincipalHeadDecision (declaredPathQuery)
open NativeJudgement.StepSearch (Inspection)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)
open ExtendedHeadDecision (Exposure checkGlue)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

def directSite {prior selected : ExpectedType c} : IntroductionSite prior selected → Bool
  | .direct => true
  | .rebuilt => false

private theorem directFinish {prior selected : ExpectedType c} (site : IntroductionSite prior selected)
    (direct : directSite site = true) (entry : SurfaceAt scope selected.form) :
    SurfaceReading.ofDecorated (site.finish entry).term = SurfaceReading.ofDecorated entry.term := by
  cases site <;> first | rfl | contradiction

/-- A head reconstructed from a direct written introduction. The Glue
case retains the actual checked base formation, not a new equality
query on the semantic type of the whole term. -/
inductive Evidence : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → Type 1
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {ambient : Ambient c}
      {value : Section ambient} {ends : Endpoints ambient}
      (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (fits : BoundaryMatches value ends)
      (position : Map c DependentPaths.Interval) :
      Evidence (declaredPathRedex boundary body fits position).proof
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} (formed : DependentGlue.Formation c)
      (base : SurfaceAt scope formed.base) (part : SurfaceAt (.face scope formed.input.face) formed.part)
      (fits : DependentGlue.Compatible formed.input base.member part.member) :
      Evidence (glueRedex formed base.term.read part.term.read fits).proof

def Evidence.exposure {A : Small c} {a : Section A} {before : NativeJudgement true scope a} :
    Evidence before → Exposure before
  | .path boundary body fits position => .declaredPath boundary body fits position
  | .glue formed base part fits => .glue formed base.term.read part.term.read fits

def Evidence.answer {A : Small c} {a : Section A} {before : NativeJudgement true scope a} :
    Evidence before → Inspection strategyRoots.moves before
  | .path boundary body fits position => declaredPathQuery boundary body fits position
  | .glue formed base part fits => checkGlue formed base.term.read part.term.read fits (.isTrue base.formation)

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (written : Source .synth n scope.dimensionCount) where
  reading : SurfaceReading scope
  accepts : Derives host recognizer (_decls := decls) written .synth reading
  evidence : Evidence (ofReading reading).proof

namespace Packet

theorem reads {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    run host recognizer scope decls written .synth = some packet.reading :=
  (run_iff host recognizer written _ _).mpr packet.accepts

def answer {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    Inspection strategyRoots.moves (ofReading packet.reading).proof :=
  packet.evidence.answer

theorem compiled {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    NativeTerms.compile host recognizer (Written.raw written : Written scope decls .synth) = some (ofReading packet.reading) := by
  simp only [NativeTerms.compile, packet.reads, NativeTerms.termReading, Option.bind_some, Option.map_some]

end Packet

private def pathPacket
    {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n (scope.dimensionCount + 1)} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (site : IntroductionSite typeRead.expected ⟨pathType ends, formPath form ends⟩)
    (chosen : choosePath host.lexical typeRead = some ⟨_, site, .formed form ends⟩)
    (direct : directSite site = true)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (offered : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) (position : Dimension scope.dimensionCount) :
    Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position) := by
  let introduction := introducePath form ends inside fits
  let actual := WrittenPosition.ofScoped scope position
  let reading := SurfaceReading.ofDecorated (.pathApply inside.term.read.formation (DependentPaths.line ends)
    introduction.term actual actual.interpret rfl)
  have visible := SurfaceReading.pathApply_visible inside.term.read.formation (DependentPaths.line ends)
    introduction.term rfl actual
  have selected : (SurfaceReading.ofDecorated (site.finish introduction).term).pathApplyScoped position = some reading :=
    (congrArg (fun read => read.pathApplyScoped position) (directFinish site direct introduction)).trans visible
  exact ⟨reading, .pathApply (.ascribe typeAt (.path chosen bodyAt offered fits)) selected,
    .path (fun side => .supplied (.pull form (endpointSite c side)) (ends side)) inside.term.read fits actual.interpret⟩

private def gluePacket
    {type : Source (.russell .formation) n scope.dimensionCount}
    {base part : Source .check n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c)
    (site : IntroductionSite typeRead.expected ⟨formed.type, formed.tree⟩)
    (chosen : chooseGlue typeRead.expected = some ⟨_, site, .formed formed⟩)
    (direct : directSite site = true)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (offered : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    Packet host recognizer decls (.unglue (.ascribe type (.glue base part))) := by
  let introduction := introduceGlue formed whole localPart fits
  let reading := SurfaceReading.ofDecorated (.unglue formed introduction.term)
  have visible := SurfaceReading.unglue_visible formed introduction.term rfl
  have selected : (SurfaceReading.ofDecorated (site.finish introduction).term).unglue = some reading :=
    (congrArg SurfaceReading.unglue (directFinish site direct introduction)).trans visible
  exact ⟨reading, .unglue (.ascribe typeAt (.glue chosen baseAt partAt offered fits)) selected,
    .glue formed whole localPart fits⟩

private noncomputable def readSelectedPath (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {type : Source (.russell .formation) n scope.dimensionCount}
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount)
    {typeRead : TypeReading c} (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {selected : ExpectedType c} (head : ExpectedType.StandardPathHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : choosePath host.lexical typeRead = some ⟨_, site, head⟩) :
    Option (Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position)) :=
  match head, site, chosen with
  | .formed (ambient := ambient) form ends, site, chosen =>
    if direct : directSite site = true then do
      let inside ← (run host recognizer scope.dimension decls.dimensionExtension body (.check ⟨⟨_, form⟩, none⟩)).attach
      match (host.lexical.pathBoundary ambient).attach with
      | none => none
      | some boundary =>
        if passes : boundary.val.test inside.val.member ends = true then
          some (pathPacket typeAt form ends site chosen direct
            inside.val ((run_iff host recognizer _ _ _).mp inside.property) boundary.property
            ((boundary.val.exact _ _).mp passes) position)
        else none
    else none

/-- Re-read only the checked premises of the direct generated Path
head. The actual host's boundary test supplies the endpoint fit. -/
noncomputable def readPath (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount)
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount) :
    Option (Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position)) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (choosePath host.lexical found.val).attach
  readSelectedPath host recognizer decls body position ((run_iff host recognizer _ _ _).mp found.property)
    selected.val.head selected.val.site selected.property

private noncomputable def readSelectedGlue (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {type : Source (.russell .formation) n scope.dimensionCount}
    (base part : Source .check n scope.dimensionCount)
    {typeRead : TypeReading c} (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {selected : ExpectedType c} (head : ExpectedType.GlueHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : chooseGlue typeRead.expected = some ⟨_, site, head⟩) :
    Option (Packet host recognizer decls (.unglue (.ascribe type (.glue base part)))) :=
  match head, site, chosen with
  | .formed formed, site, chosen =>
    if direct : directSite site = true then do
      let whole ← (run host recognizer scope decls base (.check ⟨⟨_, formed.base⟩, none⟩)).attach
      let localPart ← (run host recognizer (scope.face formed.input.face) (decls.faceExtension formed.input.face)
        part (.check ⟨⟨_, formed.part⟩, none⟩)).attach
      match (host.lexical.glueBoundary formed.input).attach with
      | none => none
      | some boundary =>
        if passes : boundary.val.test whole.val.member localPart.val.member = true then
          some (gluePacket typeAt formed site chosen direct
            whole.val localPart.val ((run_iff host recognizer _ _ _).mp whole.property)
            ((run_iff host recognizer _ _ _).mp localPart.property) boundary.property ((boundary.val.exact _ _).mp passes))
        else none
    else none

/-- Re-read the base and partial member of the direct generated Glue
head in the real chosen face context. Both their actual literal
formations and the boundary check survive in the head response. -/
noncomputable def readGlue (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount)
    (base part : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls (.unglue (.ascribe type (.glue base part)))) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (chooseGlue found.val.expected).attach
  readSelectedGlue host recognizer decls base part ((run_iff host recognizer _ _ _).mp found.property)
    selected.val.head selected.val.site selected.property

/-- Recognize the two generated source patterns and recover the head
from the original checked premises. Other source forms remain pending. -/
noncomputable def expose (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) :
    (source : Source .synth n scope.dimensionCount) → Option (Packet host recognizer decls source)
  | .pathApply (.ascribe type (.path body)) position => readPath host recognizer decls type body position
  | .unglue (.ascribe type (.glue base part)) => readGlue host recognizer decls type base part
  | _ => none

theorem expose_reads {source : Source .synth n scope.dimensionCount}
    {packet : Packet host recognizer decls source} (_found : expose host recognizer decls source = some packet) :
    run host recognizer scope decls source .synth = some packet.reading :=
  packet.reads

/-- On the actual direct introduction branch, successful original
premises guarantee that the executable exposure returns a packet. -/
theorem readPath_complete {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n (scope.dimensionCount + 1)} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (site : IntroductionSite typeRead.expected ⟨pathType ends, formPath form ends⟩)
    (chosen : choosePath host.lexical typeRead = some ⟨_, site, .formed form ends⟩) (direct : directSite site = true)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (offered : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) (position : Dimension scope.dimensionCount) :
    ∃ packet, readPath host recognizer decls type body position = some packet := by
  unfold readPath
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, site, .formed form ends⟩, chosen⟩]
  simp only [Option.bind_some, readSelectedPath, dite_eq_left direct]
  rw [Option.attach_eq_some _ ⟨inside, (run_iff _ _ _ _ _).mpr bodyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, offered⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem readGlue_complete {type : Source (.russell .formation) n scope.dimensionCount}
    {base part : Source .check n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c) (site : IntroductionSite typeRead.expected ⟨formed.type, formed.tree⟩)
    (chosen : chooseGlue typeRead.expected = some ⟨_, site, .formed formed⟩) (direct : directSite site = true)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (offered : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    ∃ packet, readGlue host recognizer decls type base part = some packet := by
  unfold readGlue
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, site, .formed formed⟩, chosen⟩]
  simp only [Option.bind_some, readSelectedGlue, dite_eq_left direct]
  rw [Option.attach_eq_some _ ⟨whole, (run_iff _ _ _ _ _).mpr baseAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨localPart, (run_iff _ _ _ _ _).mpr partAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, offered⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open NativeJudgement.StepSearch (Answer)

abbrev Locate :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true scope a), Option (Evidence before)

/-- Dispatch a located generated head into partial native search.
An unresolved lookup stays pending. A found direct Glue introduction
needs no additional registration for its already checked base formation. -/
def query (locate : Locate) : Query :=
  fun before _ => (locate before).map Evidence.answer

theorem Evidence.answer_found {A : Small c} {a : Section A} {before : NativeJudgement true scope a}
    (head : Evidence before) : ∃ emitted, head.answer = .found emitted := by
  cases head <;> exact ⟨_, rfl⟩

theorem query_found {A : Small c} {a : Section A} {before : NativeJudgement true scope a}
    (locate : Locate) (eligible : NativeCutProof.NatNormalization.principalHead before = true)
    {head : Evidence before} (selected : locate before = some head) :
    ∃ emitted, query locate before eligible = some (.found emitted) := by
  obtain ⟨emitted, answer⟩ := head.answer_found
  change ∃ emitted, (locate before).map Evidence.answer = some (.found emitted)
  exact ⟨emitted, (congrArg (Option.map Evidence.answer) selected).trans (congrArg some answer)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PathGlueExposure
