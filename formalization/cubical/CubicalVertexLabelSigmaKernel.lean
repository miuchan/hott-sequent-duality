import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.VertexLabelSigmaKernel

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre display chosenKan family vertexSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

variable {a : Type} (b : a → Type)

/-- The fibre of the second display can depend on the first label at
every vertex, so its restriction must use the actual reindexed first table. -/
abbrev tailDisplay : Displayed (display a).total where
  fibre {d} point := (v : Vertex d) → b (point.2 v)
  restrict value sub v := value (pre sub v)
  identity _ := HEq.rfl
  compose {d e f point} value first next := by
    let pull (map : Vertex f → Vertex d) : (v : Vertex f) → b (point.2 (map v)) :=
      fun v => value (map v)
    have same : (fun v => pre first (pre next v)) = pre (first.thenDo next) := by
      funext v i
      exact (VertexLabelKernel.evaluate_subst (first i) next v).symm
    have agrees (left right : Vertex _ → Vertex d) (h : left = right) : HEq (pull left) (pull right) := by
      cases h
      rfl
    exact agrees _ _ same
  congruent := by
    intro d e point value first next equivalent
    let pull (map : Vertex e → Vertex d) : (v : Vertex e) → b (point.2 (map v)) :=
      fun v => value (map v)
    have same : pre first = pre next := funext (VertexLabelKernel.pre_congruent equivalent)
    have agrees (left right : Vertex _ → Vertex d) (h : left = right) : HEq (pull left) (pull right) := by
      cases h
      rfl
    exact agrees _ _ same

abbrev Flat := (display (Sigma b)).total

def headMap : Map (Flat b) (display a).total :=
  ⟨fun value => ⟨(), fun v => (value.2 v).1⟩, fun _ _ => rfl⟩

def encode : Map (tailDisplay b).total (Flat b) :=
  ⟨fun value => ⟨(), fun v => ⟨value.1.2 v, value.2 v⟩⟩, fun _ _ => rfl⟩

def decode : Map (Flat b) (tailDisplay b).total :=
  ⟨fun value => ⟨⟨(), fun v => (value.2 v).1⟩, fun v => (value.2 v).2⟩, fun _ _ => rfl⟩

theorem decode_encode (member : (tailDisplay b).total.At d) :
    (decode b).apply ((encode b).apply member) = member := by
  cases member with
  | mk base value =>
    cases base with
    | mk parameter table =>
      cases parameter
      rfl

theorem encode_decode (member : (Flat b).At d) :
    (encode b).apply ((decode b).apply member) = member := by
  cases member with
  | mk parameter table =>
    cases parameter
    apply Sigma.ext rfl
    exact heq_of_eq (funext fun v => by cases table v <;> rfl)

private def forgetHead : FamilyMap (headMap b) (display (Sigma b)).projection (display a).projection :=
  ⟨Map.identityMap (Flat b), fun _ => Unit.ext _ _⟩

private def repair (point : (display a).total.At d) (table : (Flat b).At d)
    [DecidableEq a] (default : ∀ x, b x) : (Flat b).At d :=
  ⟨(), fun v =>
    if (table.2 v).1 = point.2 v then table.2 v else ⟨point.2 v, default (point.2 v)⟩⟩

private theorem repair_head (point : (display a).total.At d) (table : (Flat b).At d)
    [DecidableEq a] (default : ∀ x, b x) :
    (headMap b).apply (repair b point table default) = point := by
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  change (if (table.2 v).1 = point.2 v then table.2 v else ⟨point.2 v, default (point.2 v)⟩).1 = point.2 v
  split
  · assumption
  · rfl

private theorem repair_eq (point : (display a).total.At d) (table : (Flat b).At d)
    [DecidableEq a] (default : ∀ x, b x) (same : (headMap b).apply table = point) :
    repair b point table default = table := by
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  have atVertex := congrArg (fun x => x.2 v) same
  change (table.2 v).1 = point.2 v at atVertex
  simp [repair, atVertex]

private theorem upper_on_side {box : Box (headMap b) d}
    (sub : CubeSub d e) (active : box.extent.holds sub) :
    (headMap b).apply ((box.side.endpoint true).value sub active) =
      (display a).total.restrict box.upper sub := by
  change (headMap b).apply ((Flat b).restrict (box.side.value sub active) (CubeSub.close true)) = _
  rw [← (headMap b).natural, box.sideAt]
  exact (Box.end_restrict box.parameter sub true).symm

/-- Repair the cap label only when the given grade genuinely changes.
On an active face the upper member already has the required grade. -/
noncomputable def flatTailKan [DecidableEq a] (default : ∀ x, b x) :
    Kan Cofibrations.original (headMap b) where
  compose box allowed :=
    repair b box.upper ((chosenKan (Sigma b)).compose ((forgetHead b).mapBox box) allowed) default
  atUpper box _ := repair_head b box.upper _ default
  natural box allowed sub := by
    change repair b ((display a).total.restrict box.upper sub)
      ((Flat b).restrict ((chosenKan (Sigma b)).compose ((forgetHead b).mapBox box) allowed) sub) default =
      repair b (box.pull sub).upper
        ((chosenKan (Sigma b)).compose ((forgetHead b).mapBox (box.pull sub)) _) default
    have index : (display a).total.restrict box.upper sub = (box.pull sub).upper :=
      Box.end_restrict box.parameter sub true
    have values :=
      ((chosenKan (Sigma b)).natural ((forgetHead b).mapBox box) allowed sub).trans
        ((chosenKan (Sigma b)).compose_equal ((forgetHead b).mapBox_pull box sub) _ (Cofibrations.original.pull allowed sub))
    exact (congrArg (fun point => repair b point _ default) index).trans
      (congrArg (fun value => repair b (box.pull sub).upper value default) values)
  full box allowed active := by
    have same := (chosenKan (Sigma b)).full ((forgetHead b).mapBox box) allowed active
    exact (congrArg (fun value => repair b box.upper value default) same).trans
      (repair_eq b box.upper _ default
        ((upper_on_side b CubeSub.identity active).trans ((display a).total.identity box.upper)))

noncomputable def tail [DecidableEq a] (default : ∀ x, b x) : Small (display a).total :=
  ⟨tailDisplay b, (flatTailKan b default).transfer (encode b) (decode b)
    (fun _ => rfl) (fun _ => rfl) (decode_encode b)⟩

noncomputable def sum [DecidableEq a] (default : ∀ x, b x) : Small terminalLanguage.family :=
  (family a).sigma (tail b default)

private def mapLabels {x y : Type} (f : x → y) : Map (display x).total (display y).total :=
  ⟨fun value => ⟨(), f ∘ value.2⟩, fun _ _ => rfl⟩

private def labelFamilyMap {x y : Type} (f : x → y) :
    FamilyMap (display x).projection (display y).projection (Map.identityMap terminalLanguage.family) :=
  ⟨mapLabels f, fun _ => rfl⟩

private theorem chosen_active (x : Type) (box : Box (display x).projection d)
    (allowed : Cofibrations.original.allows box.extent) (v : Vertex d)
    (exposed : box.extent.holds (vertexSub v)) :
    ((chosenKan x).compose box allowed).2 v =
      ((box.side.endpoint true).value (vertexSub v) exposed).2 Fin.elim0 := by
  classical
  change (if h : box.extent.holds (vertexSub v) then
    ((box.side.endpoint true).value (vertexSub v) h).2 Fin.elim0 else box.cap.2 v) = _
  rw [dite_eq_left exposed]

private theorem chosen_inactive (x : Type) (box : Box (display x).projection d)
    (allowed : Cofibrations.original.allows box.extent) (v : Vertex d)
    (absent : ¬ box.extent.holds (vertexSub v)) : ((chosenKan x).compose box allowed).2 v = box.cap.2 v := by
  classical
  change (if h : box.extent.holds (vertexSub v) then
    ((box.side.endpoint true).value (vertexSub v) h).2 Fin.elim0 else box.cap.2 v) = _
  rw [dite_eq_right absent]

private theorem mapLabels_preserves {x y : Type} (f : x → y) :
    (labelFamilyMap f).Preserves (chosenKan x) (chosenKan y) := by
  intro d box allowed
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  change f (((chosenKan x).compose box allowed).2 v) =
    ((chosenKan y).compose ((labelFamilyMap f).mapBox box) allowed).2 v
  by_cases exposed : box.extent.holds (vertexSub v)
  · exact (congrArg f (chosen_active x box allowed v exposed)).trans
      (chosen_active y ((labelFamilyMap f).mapBox box) allowed v exposed).symm
  · exact (congrArg f (chosen_inactive x box allowed v exposed)).trans
      (chosen_inactive y ((labelFamilyMap f).mapBox box) allowed v exposed).symm

/-- The full dependent sum member is recorded as a finite table of
actual dependent pairs, not as two independent tables. -/
noncomputable def flatten [DecidableEq a] (default : ∀ x, b x) :
    Map (sum b default).family.total (Flat b) :=
  ((family a).family.sigmaNested (tail b default).family).value.thenMap (encode b)

def unflatten [DecidableEq a] (default : ∀ x, b x) :
    Map (Flat b) (sum b default).family.total :=
  ⟨fun t => ⟨(), ⟨fun v => (t.2 v).1, fun v => (t.2 v).2⟩⟩, fun _ _ => rfl⟩

theorem unflatten_flatten [DecidableEq a] (default : ∀ x, b x) (value : (sum b default).family.total.At d) :
    (unflatten b default).apply ((flatten b default).apply value) = value := by
  obtain ⟨base, value⟩ := value
  cases base
  rfl

theorem flatten_unflatten [DecidableEq a] (default : ∀ x, b x) (value : (Flat b).At d) :
    (flatten b default).apply ((unflatten b default).apply value) = value :=
  encode_decode b value

noncomputable def flattenFamily [DecidableEq a] (default : ∀ x, b x) :
    FamilyMap (sum b default).family.projection (display (Sigma b)).projection
      (Map.identityMap terminalLanguage.family) :=
  ⟨flatten b default, fun _ => Unit.ext _ _⟩

/-- Over a vertex outside the side, the first chosen fill has the cap's
first label; on the side both computations use the same written upper
pair. Thus the second computation needs no repair in a full Sigma box. -/
theorem flatten_preserves [DecidableEq a] (default : ∀ x, b x) :
    (flattenFamily b default).Preserves (sum b default).kan (chosenKan (Sigma b)) := by
  intro d box allowed
  let nested := ((family a).family.sigmaNested (tail b default).family).mapBox box
  let second := DependentSum.secondBox (chosenKan a) nested allowed
  let encoded := second.map (targetOver := headMap b) (encode b) (fun _ => rfl)
  let erased := (forgetHead b).mapBox encoded
  let actual := (chosenKan (Sigma b)).compose erased allowed
  have boxesEq : erased = (flattenFamily b default).mapBox box := by
    apply Box.ext_components (Unit.ext _ _) rfl rfl
    intros
    rfl
  have firstBoxEq :
      (labelFamilyMap (fun x : Sigma b => x.1)).mapBox erased = DependentSum.firstBox nested := by
    apply Box.ext_components (Unit.ext _ _) rfl
    · exact Sigma.ext (Unit.ext _ _) HEq.rfl
    · intros
      exact Sigma.ext (Unit.ext _ _) HEq.rfl
  have grade : (headMap b).apply actual = second.upper := by
    have maps := mapLabels_preserves (fun x : Sigma b => x.1) erased allowed
    exact maps.trans (((chosenKan a).compose_equal firstBoxEq _ _).trans
      ((chosenKan a).cchmFilling.upper (DependentSum.firstBox nested) allowed).symm)
  calc
    _ = (encode b).apply ((tail b default).kan.compose second allowed) :=
      congrArg (encode b).apply
        (Displayed.sigmaKan_nested (family a).family (tail b default).family
          (chosenKan a) (tail b default).kan box allowed)
    _ = repair b second.upper actual default := encode_decode b _
    _ = actual := repair_eq b _ _ default grade
    _ = _ := (chosenKan (Sigma b)).compose_equal boxesEq _ _

section Scan

variable {source target : Language} {coded : CodedMap source target}
variable {x : Type} (read : {n : Nat} → source.Code n → Vertex n → x)

private def scan (raw : RawBox source target d) (v : Vertex d) : x :=
  match raw.rows.find? (fun row => (GeneratedGuard.face row.guard).check (vertexSub v)) with
  | none => read raw.cap v
  | some row => read row.line (Fin.cases true v)

private theorem upper_vertex (v : Vertex d) :
    pre (vertexSub v).lift (pre (CubeSub.close true) Fin.elim0) = Fin.cases true v := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change VertexLabelKernel.evaluate _ ((vertexSub v old).subst CubeSub.weaken) = v old
  cases h : v old <;> simp [vertexSub, DependentVectors.RecursiveCircle.booleanVertexSub,
    CubeSub.fromBasic, h, Dimension.subst, VertexLabelKernel.evaluate]

/-- Finite side selection executes in the actual flat label family for
any checked language whose specified reader extracts its vertex table. -/
private theorem scan_exact {raw : RawBox source target d}
    (model : FamilyMap coded.map (display x).projection
      (⟨fun _ => (), fun _ _ => rfl⟩ : Map target.family terminalLanguage.family))
    (read_exact : ∀ {n} (code : source.Code n),
      model.value.apply (source.denote code) = ⟨(), read code⟩)
    (checked : RawBox.Checked coded raw) :
    (chosenKan x).compose (model.mapBox checked.box) checked.allowed = ⟨(), scan read raw⟩ := by
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  change ((chosenKan x).compose (model.mapBox checked.box) checked.allowed).2 v = scan read raw v
  unfold scan
  cases found : raw.rows.find? (fun row => (GeneratedGuard.face row.guard).check (vertexSub v)) with
  | none =>
    have inactive : ¬ checked.box.extent.holds (vertexSub v) := by
      intro active
      obtain ⟨row, listed, activeRow⟩ := (checked.extent_exact (vertexSub v)).mp active
      exact (List.find?_eq_none.mp found row listed) ((GeneratedGuard.check_iff _ _).mpr activeRow)
    calc
      _ = (model.value.apply checked.box.cap).2 v :=
        chosen_inactive x (model.mapBox checked.box) checked.allowed v inactive
      _ = _ := congrArg (fun tbl : (display x).total.At d => tbl.2 v)
        ((congrArg model.value.apply checked.cap_exact).trans (read_exact raw.cap))
  | some row =>
    have listed := List.mem_of_find?_eq_some found
    have foundTrue : (GeneratedGuard.face row.guard).check (vertexSub v) = true :=
      List.find?_some (p := fun r : Row source d => (GeneratedGuard.face r.guard).check (vertexSub v)) found
    have onRow : (Extent.formula row.guard).holds (vertexSub v) :=
      (GeneratedGuard.check_iff (.face row.guard) (vertexSub v)).mp foundTrue
    have active := (checked.extent_exact (vertexSub v)).mpr ⟨row, listed, onRow⟩
    calc
      _ = (((model.mapBox checked.box).side.endpoint true).value (vertexSub v) active).2 Fin.elim0 :=
        chosen_active x (model.mapBox checked.box) checked.allowed v active
      _ = _ := by
        change (((display x).total.restrict
          (model.value.apply (checked.box.side.value (vertexSub v) active)) (CubeSub.close true)).2 Fin.elim0) = _
        rw [checked.row_exact (vertexSub v) active row listed onRow]
        change (((display x).total.restrict
          (model.value.apply (source.family.restrict (source.denote row.line) (vertexSub v).lift))
          (CubeSub.close true)).2 Fin.elim0) = _
        rw [← model.value.natural, read_exact]
        change read row.line (pre (vertexSub v).lift (pre (CubeSub.close true) Fin.elim0)) = _
        rw [upper_vertex]

end Scan

section Codes

variable [DecidableEq a] [BEq (Sigma b)] [LawfulBEq (Sigma b)] (default : ∀ x, b x)

abbrev SumCode (d : Nat) := Vertex d → Sigma b

abbrev sumCodes : Codes terminalLanguage (sum b default) where
  Code := SumCode b
  denote table := (unflatten b default).apply ⟨(), table⟩
  rename table sub v := table (pre sub v)
  rename_denote _ _ := rfl
  equal := (VertexLabelKernel.language (Sigma b)).equal
  equal_iff {d} first next := by
    rw [(VertexLabelKernel.language (Sigma b)).equal_iff]
    constructor
    · exact congrArg (unflatten b default).apply
    · intro same
      exact (flatten_unflatten b default ⟨(), first⟩).symm.trans
        ((congrArg (flatten b default).apply same).trans (flatten_unflatten b default ⟨(), next⟩))
  encode _ := ()
  sound _ := rfl

/-- Compiling a dependent sum box produces the actual vertex table of
dependent pairs, using the verified first-fill/second-compose operation. -/
noncomputable def sumKernel : Kernel (sumCodes b default) where
  result raw _ := scan (fun table => table) raw
  result_exact raw valid := by
    intro checked
    let flat := (chosenKan (Sigma b)).compose ((flattenFamily b default).mapBox checked.box) checked.allowed
    have chosen := flatten_preserves b default checked.box checked.allowed
    have readBack : flat = ⟨(), scan (fun table => table) raw⟩ :=
      scan_exact (fun table => table) (flattenFamily b default) (fun _ => flatten_unflatten b default _) checked
    exact (congrArg (unflatten b default).apply (readBack.symm.trans chosen.symm)).trans
      (unflatten_flatten b default _)

/-- The tail language uses complete dependent pairs to encode its
input base table as well as its fibre value. -/
abbrev tailCodes [BEq a] [LawfulBEq a] : Codes (VertexLabelKernel.language a) (tail b default) where
  Code := SumCode b
  denote table := (decode b).apply ⟨(), table⟩
  rename table sub v := table (pre sub v)
  rename_denote _ _ := rfl
  equal := (VertexLabelKernel.language (Sigma b)).equal
  equal_iff {d} first next := by
    rw [(VertexLabelKernel.language (Sigma b)).equal_iff]
    constructor
    · exact congrArg (decode b).apply
    · intro same
      exact (encode_decode b ⟨(), first⟩).symm.trans
        ((congrArg (encode b).apply same).trans (encode_decode b ⟨(), next⟩))
  encode table v := (table v).1
  sound _ := rfl

private noncomputable def tailForget :
    FamilyMap (tail b default).family.projection (display (Sigma b)).projection (display a).projection :=
  ⟨encode b, fun _ => Unit.ext _ _⟩

noncomputable def tailReify [BEq a] [LawfulBEq a] (raw : RawBox (tailCodes b default).language (VertexLabelKernel.language a) d) :
    SumCode b d :=
  fun v =>
    let item := scan (fun table => table) raw v
    let needed := raw.parameter (pre (CubeSub.close true) v)
    if item.1 = needed then item else ⟨needed, default needed⟩

/-- Dependent composition in the second display is reified in its
actual upper grade, independently of where the cap originated. -/
noncomputable def tailKernel [BEq a] [LawfulBEq a] : Kernel (tailCodes b default) where
  result raw _ := tailReify b default raw
  result_exact raw valid := by
    intro checked
    let encoded := checked.box.map (targetOver := headMap b) (encode b) (fun _ => rfl)
    have eraseEq : (forgetHead b).mapBox encoded = (tailForget b default).mapBox checked.box := by
      apply Box.ext_components (Unit.ext _ _) rfl rfl
      intros
      rfl
    have result := scan_exact (fun table => table) (tailForget b default) (fun _ => encode_decode b _) checked
    have readBack := ((chosenKan (Sigma b)).compose_equal eraseEq checked.allowed checked.allowed).trans result
    exact congrArg (fun value => (decode b).apply (repair b encoded.upper value default)) readBack.symm

/-- A projection retains the actual evaluated graph. The first result
can be consumed as cap or side in the ordinary vertex-label kernel. -/
noncomputable def firstField [BEq a] [LawfulBEq a] (field : (sumCodes b default).Field d) :
    (VertexLabelKernel.codes a).Field d :=
  ⟨fun v => (field.code v).1, field.derive.sumFirst⟩

/-- The second result has a code and graph in the checked language
over the selected actual first table. -/
noncomputable def secondField [BEq a] [LawfulBEq a] (field : (sumCodes b default).Field d) :
    (tailCodes b default).Field d :=
  ⟨field.code, field.derive.sumSecond⟩

end Codes

namespace Example

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 2

private instance (head : Bool) : DecidableEq (Grade head) := by cases head <;> (unfold Grade; infer_instance)

private def defaultLabel : (head : Bool) → Grade head
  | false => 0
  | true => 1

private def label (head payload : Bool) : Sigma Grade :=
  match head with
  | false => ⟨false, 0⟩
  | true => ⟨true, if payload then 1 else 0⟩

private def cap : SumCode Grade 1 := fun v => label (v 0) false
private def side : SumCode Grade 2 := fun v => label (v 1) (v 0)
private def activeFace : Dimension 1 := .literal 0 true

private def nested : RecursiveKanJudgements.Term (sumCodes Grade defaultLabel) 1 :=
  .compose () (.compose () (.given cap) .nil) (.cons activeFace (.given side) .nil)

private noncomputable def inferred : (sumCodes Grade defaultLabel).Field 1 :=
  (nested.infer (sumKernel Grade defaultLabel)).get (by rfl)

private theorem inferred_labels : inferred.code = fun v => label (v 0) (v 0) := by
  funext v
  cases h : v 0
  · have same : v = fun _ => false := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i)
    rw [same]
    rfl
  · have same : v = fun _ => true := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i)
    rw [same]
    rfl

private noncomputable def projected : (tailCodes Grade defaultLabel).Field 1 :=
  secondField Grade defaultLabel inferred

private def newBase : Vertex 2 → Bool := fun v => v 0 || v 1
private def newSide : SumCode Grade 2 := fun v => label true (!v 0)

private noncomputable def rowFields : (tailCodes Grade defaultLabel).RowFields 1 :=
  .cons activeFace ⟨newSide, .given ((tailCodes Grade defaultLabel).denote newSide)⟩
    (.nil (tailCodes Grade defaultLabel))

private noncomputable def nextBox :
    RawBox (tailCodes Grade defaultLabel).language (VertexLabelKernel.language Bool) 1 :=
  ⟨newBase, projected.code, rowFields.rows⟩

private theorem accepted : RawBox.Valid (tailCodes Grade defaultLabel).projection nextBox :=
  (nextBox.check_iff _).mp (by rfl)

/-- The actual second-projection graph supplies the cap of a second
checked composition. The first index moves to true off the side. -/
noncomputable def downstream : (tailCodes Grade defaultLabel).Field 1 :=
  (tailKernel Grade defaultLabel).finish newBase projected rowFields accepted

theorem downstream_labels (v : Vertex 1) :
    downstream.code v = label true (!v 0) := by
  cases h : v 0
  · have same : v = fun _ => false := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i)
    rw [same]
    rfl
  · have same : v = fun _ => true := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i)
    rw [same]
    rfl

theorem downstream_terminal
    {state : ReadyCuts.State downstream.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial downstream.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values downstream.derive.compile.root).map (cast downstream.derive.compile.resultType)).map Subtype.val =
      some (⟨⟨(), fun _ => true⟩, fun v => if v 0 then (0 : Fin 2) else 1⟩ : (tailDisplay Grade).total.At 1) := by
  rw [downstream.derive.terminal reached terminal]
  apply congrArg some
  show (decode Grade).apply ⟨(), downstream.code⟩ = _
  have same : downstream.code = fun v => label true (!v 0) := funext downstream_labels
  rw [same]
  change (⟨⟨(), fun v : Vertex 1 => (label true (!v 0)).1⟩,
      fun v => (label true (!v 0)).2⟩ : (tailDisplay Grade).total.At 1) = _
  have payloads : (fun v : Vertex 1 => (show Fin 2 from (label true (!v 0)).2)) =
      (fun v => if v 0 then (0 : Fin 2) else 1) := by
    funext v
    cases v 0 <;> rfl
  exact congrArg (fun values : Vertex 1 → Fin 2 =>
    (⟨⟨(), fun _ => true⟩, values⟩ : (tailDisplay Grade).total.At 1)) payloads

end Example

end NatCubical.Glue.Sections.VertexLabelSigmaKernel
