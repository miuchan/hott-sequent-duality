import CubicalVertexLabelPiKernel
import ReadyCutDynamic

namespace NatCubical.Glue.Sections.NamedKernelPullback

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)
open ComposedKanInference (Family Term)
open ReadyCuts (Rooted)

section Pull

variable {old new : Language} {type : Small old.family}
variable (change : CodedMap new old) (codes : Codes old type)

/-- A pulled code carries its new parameter and an old member code,
with the incidence equation required by the actual pullback. -/
structure PullCode (d : Nat) where
  site : new.Code d
  source : codes.Code d
  over : type.family.projection.apply (codes.denote source) = change.map.apply (new.denote site)

def checkPair (site : new.Code d) (source : codes.Code d) :
    Option (PullCode change codes d) :=
  if checked : old.equal (codes.encode source) (change.encode site) = true then
    some ⟨site, source, (codes.sound source).symm.trans
      (((old.equal_iff _ _).mp checked).trans (change.sound site))⟩
  else none

private abbrev pullType := type.reindex change.map
private abbrev project := type.family.reindexFamilyMap change.map
private abbrev lifting := type.family.reindexLift change.map

private def denote (code : PullCode change codes d) : (pullType (type := type) change).family.total.At d :=
  (lifting (type := type) change).lift (new.denote code.site) (codes.denote code.source) code.over

theorem denotesSource (code : PullCode change codes d) :
    (project (type := type) change).value.apply (denote change codes code) = codes.denote code.source :=
  (lifting (type := type) change).lift_value _ _ _

theorem denotesSite (code : PullCode change codes d) :
    ((pullType (type := type) change).family.projection.apply (denote change codes code)) = new.denote code.site :=
  (lifting (type := type) change).lift_parameter _ _ _

private def rename (code : PullCode change codes d) (sub : CubeSub d e) : PullCode change codes e where
  site := new.rename code.site sub
  source := codes.rename code.source sub
  over := by
    rw [codes.rename_denote, new.rename_denote, ← type.family.projection.natural, code.over, change.map.natural]

abbrev pullCodes : Codes new (pullType (type := type) change) where
  Code := PullCode change codes
  denote := denote change codes
  rename := rename change codes
  rename_denote code sub := by
    apply (lifting (type := type) change).ext
    · exact (denotesSite change codes _).trans
        ((new.rename_denote code.site sub).trans
          ((congrArg (fun site => new.family.restrict site sub) (denotesSite change codes code).symm).trans
            ((pullType (type := type) change).family.projection.natural _ _)))
    · exact (denotesSource change codes _).trans
        ((codes.rename_denote code.source sub).trans
          ((congrArg (fun value => type.family.total.restrict value sub) (denotesSource change codes code).symm).trans
            ((project (type := type) change).value.natural _ _)))
  equal first next := new.equal first.site next.site && codes.equal first.source next.source
  equal_iff first next := by
    rw [Bool.and_eq_true, new.equal_iff, codes.equal_iff]
    constructor
    · rintro ⟨site, member⟩
      exact (lifting (type := type) change).ext
        ((denotesSite change codes first).trans (site.trans (denotesSite change codes next).symm))
        ((denotesSource change codes first).trans (member.trans (denotesSource change codes next).symm))
    · intro same
      exact ⟨(denotesSite change codes first).symm.trans
          ((congrArg (pullType (type := type) change).family.projection.apply same).trans (denotesSite change codes next)),
        (denotesSource change codes first).symm.trans
          ((congrArg (project (type := type) change).value.apply same).trans (denotesSource change codes next))⟩
  encode code := code.site
  sound code := (denotesSite change codes code).symm

private def pushRow (row : Row (pullCodes change codes).language d) : Row codes.language d :=
  ⟨row.guard, row.line.source⟩

def pushRaw (raw : RawBox (pullCodes change codes).language new d) :
    RawBox codes.language old d :=
  ⟨change.encode raw.parameter, raw.cap.source, raw.rows.map (pushRow change codes)⟩

private theorem push_restrict (code : PullCode change codes d) (sub : CubeSub d e) :
    (project (type := type) change).value.apply ((pullType (type := type) change).family.total.restrict (denote change codes code) sub) =
      type.family.total.restrict (codes.denote code.source) sub :=
  (((project (type := type) change).value.natural _ sub).symm.trans
    (congrArg (fun value => type.family.total.restrict value sub) (denotesSource change codes code)))

theorem push_valid (raw : RawBox (pullCodes change codes).language new d)
    (valid : RawBox.Valid (pullCodes change codes).projection raw) :
    RawBox.Valid codes.projection (pushRaw change codes raw) := by
  constructor
  · have part := (denotesSite change codes raw.cap).symm.trans valid.capAt
    calc
      type.family.projection.apply (codes.denote raw.cap.source) =
          change.map.apply (new.denote raw.cap.site) := raw.cap.over
      _ = change.map.apply (new.family.restrict (new.denote raw.parameter) (CubeSub.close false)) :=
        congrArg change.map.apply part
      _ = old.family.restrict (old.denote (change.encode raw.parameter)) (CubeSub.close false) :=
        ((change.map.natural _ _).symm.trans
          (congrArg (fun site => old.family.restrict site (CubeSub.close false)) (change.sound _).symm))
  · intro row member f sub active
    obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
    have same := congrArg (project (type := type) change).value.apply (valid.lower written listed sub active)
    exact (congrArg (fun value => type.family.total.restrict value (CubeSub.close false))
      (push_restrict change codes written.line sub.lift)).symm.trans
      (((project (type := type) change).value.natural _ _).trans (same.trans (push_restrict change codes raw.cap sub)))
  · intro row member f sub active
    obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
    have holds := valid.overLine written listed sub active
    calc
      type.family.projection.apply (type.family.total.restrict (codes.denote written.line.source) sub.lift) =
          change.map.apply ((pullType (type := type) change).family.projection.apply
            ((pullType (type := type) change).family.total.restrict (denote change codes written.line) sub.lift)) :=
        (congrArg type.family.projection.apply (push_restrict change codes written.line sub.lift)).symm.trans
          ((project (type := type) change).over _)
      _ = _ := (congrArg change.map.apply holds).trans
        (((change.map.natural _ _).symm.trans
          (congrArg (fun site => old.family.restrict site sub.lift) (change.sound _).symm)))
  · apply List.pairwise_map.mpr
    apply valid.agrees.imp
    intro first next agree f sub before after
    exact (push_restrict change codes first.line sub.lift).symm.trans
      ((congrArg (project (type := type) change).value.apply (agree sub before after)).trans
        (push_restrict change codes next.line sub.lift))

theorem push_box (raw : RawBox (pullCodes change codes).language new d)
    (pulled : RawBox.Checked (pullCodes change codes).projection raw)
    (original : RawBox.Checked codes.projection (pushRaw change codes raw)) :
    (project (type := type) change).mapBox pulled.box = original.box := by
  apply Box.ext_components
  · exact (congrArg change.map.apply pulled.parameter_exact).trans
      ((change.sound raw.parameter).symm.trans original.parameter_exact.symm)
  · apply Extent.ext_holds
    intro e sub
    change pulled.box.extent.holds sub ↔ original.box.extent.holds sub
    rw [pulled.extent_exact, original.extent_exact]
    constructor
    · rintro ⟨row, member, active⟩
      exact ⟨pushRow change codes row, List.mem_map.mpr ⟨row, member, rfl⟩, active⟩
    · rintro ⟨row, member, active⟩
      obtain ⟨written, listed, rfl⟩ := List.mem_map.mp member
      exact ⟨written, listed, active⟩
  · exact (congrArg (project (type := type) change).value.apply pulled.cap_exact).trans
      ((denotesSource change codes _).trans original.cap_exact.symm)
  · intro e sub before after
    obtain ⟨row, member, active⟩ := (pulled.extent_exact sub).mp before
    have listed : pushRow change codes row ∈ (pushRaw change codes raw).rows :=
      List.mem_map.mpr ⟨row, member, rfl⟩
    exact (congrArg (project (type := type) change).value.apply (pulled.row_exact sub before row member active)).trans
      ((push_restrict change codes row.line sub.lift).trans
        (original.row_exact sub after (pushRow change codes row) listed active).symm)

variable (kernel : Kernel codes)

private def pullResult (raw : RawBox (pullCodes change codes).language new d)
    (valid : RawBox.Valid (pullCodes change codes).projection raw) :
    PullCode change codes d where
  site := new.rename raw.parameter (CubeSub.close true)
  source := kernel.result (pushRaw change codes raw) (push_valid change codes raw valid)
  over := by
    let written := pushRaw change codes raw
    let okay := push_valid change codes raw valid
    let checked := written.certify codes.projection ((written.check_iff codes.projection).mpr okay)
    calc
      _ = type.family.projection.apply (type.kan.compose checked.box checked.allowed) :=
        congrArg type.family.projection.apply (kernel.result_exact written okay)
      _ = old.family.restrict (old.denote (change.encode raw.parameter)) (CubeSub.close true) :=
        (type.kan.atUpper checked.box checked.allowed).trans
          (congrArg (fun site => old.family.restrict site (CubeSub.close true)) checked.parameter_exact)
      _ = _ := (congrArg (fun site => old.family.restrict site (CubeSub.close true)) (change.sound _)).trans
        ((change.map.natural _ _).trans (congrArg change.map.apply (new.rename_denote _ _).symm))

/-- A presented change of context transports any exact local kernel.
Both the selected upper parameter and the projected composite are exact. -/
def pullKernel : Kernel (pullCodes change codes) where
  result := pullResult change codes kernel
  result_exact raw valid := by
    intro pulled
    let written := pushRaw change codes raw
    let okay := push_valid change codes raw valid
    let original := written.certify codes.projection ((written.check_iff codes.projection).mpr okay)
    apply (lifting (type := type) change).ext
    · exact (denotesSite change codes _).trans
        ((new.rename_denote raw.parameter (CubeSub.close true)).trans
          ((congrArg (fun site => new.family.restrict site (CubeSub.close true)) pulled.parameter_exact.symm).trans
            (((pullType (type := type) change).kan.atUpper pulled.box pulled.allowed).symm)))
    · exact (denotesSource change codes _).trans
        ((kernel.result_exact written okay).trans
          ((type.kan.compose_equal (push_box change codes raw pulled original).symm _ _).trans
            (type.reindex_preserves change.map pulled.box pulled.allowed).symm))

end Pull


private def cubeEq (first next : CubeSub d e) : Bool :=
  (List.finRange d).all fun i => CCHMGeometry.dimEqual (first i).erase (next i).erase

private theorem cubeEq_iff (first next : CubeSub d e) :
    cubeEq first next = true ↔ (Quot.mk CubeEquivalent first : (representable d).At e) = Quot.mk _ next := by
  unfold cubeEq
  rw [List.all_eq_true]
  constructor
  · intro checked
    apply Quot.sound
    intro name valuation
    exact (CCHMGeometry.dimEqual_iff _ _).mp (checked name (List.mem_finRange name)) valuation
  · intro same name _
    apply (CCHMGeometry.dimEqual_iff _ _).mpr
    intro valuation
    exact congrArg (Quot.lift (fun sub : CubeSub d e => (sub name).erase.eval valuation)
      (fun _ _ equal => equal name valuation)) same

/-- A decidable presentation of the actual representable cube. -/
abbrev cubeLanguage (d : Nat) : Language where
  family := representable d
  Code := CubeSub d
  denote := Quot.mk _
  rename sub next := sub.thenDo next
  rename_denote _ _ := rfl
  equal := cubeEq
  equal_iff := cubeEq_iff
  derivation code := .given (family := representable d) (Quot.mk _ code)

def pullFamily (family : Family) {new : Language} (change : CodedMap new family.context) : Family where
  context := new
  type := family.type.reindex change.map
  formation := .pull family.formation change.map
  codes := pullCodes change family.codes
  kernel := pullKernel change family.codes family.kernel

/-- Name an actual observed member. The finite encoder uses its
written representative, and the certificate identifies both maps. -/
def namedMap {old : Language} (site : old.Code d) (actual : old.family.At d)
    (verified : old.denote site = actual) : CodedMap (cubeLanguage d) old where
  map := nameMap actual
  encode sub := old.rename site sub
  sound sub := (old.rename_denote site sub).trans
    (congrArg (fun value => old.family.restrict value sub) verified)

section Selected

open JudgementCompiler (ValueAt)

variable {domain : Family} (first : domain.Field d)
variable {body : Small domain.type.family.total}
variable (formation : FormationCompiler.Derivation domain.type.family.total body)
variable (codes : Codes domain.codes.language body) (kernel : Kernel codes)

abbrev Stored := ValueAt (domain.codes.denote first.code)

abbrev selectedMap (observed : Stored first) : CodedMap (cubeLanguage d) domain.codes.language :=
  namedMap first.code observed.val observed.property.symm

/-- The selected family is equipped with the transported checker and
kernel over the actual generalized cube supplied by the earlier value. -/
def selectedFamily (observed : Stored first) : Family :=
  pullFamily ⟨domain.codes.language, body, formation, codes, kernel⟩ (selectedMap first observed)

theorem selected_is_russell (observed : Stored first) :
    (selectedFamily first formation codes kernel observed).type = body.classify.apply observed.val := rfl

variable (next : (observed : Stored first) → Term (selectedFamily first formation codes kernel observed) d)

def continueAt (observed : Stored first) :
    Rooted (Option ((selectedFamily first formation codes kernel observed).At d)) :=
  match (next observed).infer with
  | none => .atom none
  | some value => value.derive.compile.map (fun stored => some stored.val)

/-- Execute the earlier graph before selecting and executing a checked
continuation in the actual classified Russell family. -/
def runAfter := ReadyCuts.DynamicCut.run first.derive.compile (continueAt first formation codes kernel next)

theorem continueAt_code (observed : Stored first) :
    (continueAt first formation codes kernel next observed).canonical =
      (next observed).inferCode.map (selectedFamily first formation codes kernel observed).codes.denote := by
  rw [Term.inferCode_exact]
  unfold continueAt
  cases (next observed).infer with
  | none => exact Rooted.canonical_atom none
  | some field =>
    rw [Rooted.canonical_map]
    exact congrArg some field.derive.compile.canonical.property

end Selected


namespace Example

open VertexLabelKernel (Vertex)
open JudgementCompiler (ValueAt)

private noncomputable abbrev grades := VertexLabelPiKernel.domainFamily Bool

private noncomputable def earlier : Term grades 1 :=
  .compose () (.given fun _ => false) (.cons (.literal 0 true) (.given fun v => v 0) .nil)

private noncomputable def first : grades.Field 1 := earlier.infer.get (by rfl)

private abbrev Label : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Label grade) := by
  cases grade <;> (unfold Label; infer_instance)

private def defaultLabel : (grade : Bool) → Label grade
  | false => 0
  | true => 2

private def sideLabel (grade : Bool) : Sigma Label :=
  match grade with
  | false => ⟨false, 0⟩
  | true => ⟨true, 1⟩

private noncomputable abbrev later : Small grades.type.family.total := VertexLabelSigmaKernel.tail Label defaultLabel

private noncomputable abbrev laterFormation : FormationCompiler.Derivation grades.type.family.total later := .given later
private abbrev laterCodes : Codes grades.codes.language later := VertexLabelSigmaKernel.tailCodes Label defaultLabel
private noncomputable abbrev laterKernel : Kernel laterCodes := VertexLabelSigmaKernel.tailKernel Label defaultLabel

private abbrev Input := Stored first

private def line : CubeSub 1 2 := fun _ => .literal 0 true

private noncomputable def laterCap (observed : Input) :
    PullCode (selectedMap first observed) laterCodes 1 :=
  (checkPair (selectedMap first observed) laterCodes (fun _ => .bottom) (fun _ => sideLabel false)).get (by rfl)

private noncomputable def laterSide (observed : Input) :
    PullCode (selectedMap first observed) laterCodes 2 :=
  (checkPair (selectedMap first observed) laterCodes line (fun v => sideLabel (v 0))).get (by rfl)

private noncomputable def next (observed : Input) :
    Term (selectedFamily first laterFormation laterCodes laterKernel observed) 1 :=
  .compose line (.given (laterCap observed)) (.cons (.literal 0 true) (.given (laterSide observed)) .nil)

private noncomputable def found (observed : Input) :
    (selectedFamily first laterFormation laterCodes laterKernel observed).Field 1 :=
  (next observed).infer.get (by rfl)

private def expected (v : Vertex 1) : Sigma Label := ⟨true, if v 0 then 1 else 2⟩

private theorem found_labels (observed : Input) (v : Vertex 1) :
    (found observed).code.source v = expected v := by
  have vertex : v = fun _ => v 0 := funext (fun i => Fin.cases rfl (fun impossible => impossible.elim0) i)
  conv => lhs; rw [vertex]
  unfold expected
  cases v 0 <;> rfl

private noncomputable def projected (observed : Input)
    (member : (selectedFamily first laterFormation laterCodes laterKernel observed).At 1) : later.family.total.At 1 := by
  change (later.family.reindex (selectedMap first observed).map).total.At 1 at member
  exact (project (type := later) (selectedMap first observed)).value.apply member

private theorem continuation_value (observed : Input) :
    ((continueAt first laterFormation laterCodes laterKernel next observed).canonical.map (projected observed)) =
      some ((VertexLabelSigmaKernel.decode Label).apply ⟨(), expected⟩) := by
  refine (congrArg (Option.map (projected observed))
    (continueAt_code first laterFormation laterCodes laterKernel next observed)).trans ?_
  have written : (next observed).inferCode = some (found observed).code := rfl
  rw [written]
  let code : PullCode (selectedMap first observed) laterCodes 1 := (found observed).code
  have sourceExact := denotesSource (selectedMap first observed) laterCodes code
  exact (congrArg some sourceExact).trans
    (congrArg (fun table => some ((VertexLabelSigmaKernel.decode Label).apply ⟨(), table⟩))
      (funext (found_labels observed)))

private noncomputable def executed := runAfter first laterFormation laterCodes laterKernel next

/-- The domain graph produces a nonconstant grade table. Its actual
Russell classification selects the next local kernel. A further
composition reaches grade true at both vertices and reads 2 and 1. -/
theorem scheduled_result :
    let result := executed.value
    result.2.map (projected result.1) =
      some ((VertexLabelSigmaKernel.decode Label).apply ⟨(), expected⟩) := by
  rw [executed.value_exact]
  exact continuation_value first.derive.compile.canonical

end Example

end NatCubical.Glue.Sections.NamedKernelPullback
