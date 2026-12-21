import CubicalLocalSystems

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Eqn Expr Covers Profile System Typed closeAt coversB coversB_iff liftProfile pullCube)
open SimpleFunctions (ChartImage OpenNativeCode SimpleEq natVar natVarIndex reifyOpenNat reifyOpenNat_reflected reflectedNat RelatedValuationsWith SymbolicValuation singleChart)

abbrev NatCodeTerm (v d : Nat) := NatIndex (List.replicate v .nat) d

private theorem nativeIndex_of_var (index : Fin v) : natVarIndex (natVar index) = index := by
  induction v with
  | zero => exact Fin.elim0 index
  | succ n ih =>
    refine Fin.cases rfl (fun old => ?_) index
    change (natVarIndex (natVar old)).succ = old.succ
    rw [ih]

private theorem reify_native_term (code : OpenNativeCode v d) : reifyOpenNat code.term = code := by
  apply OpenNativeCode.ext_code
  rw [reifyOpenNat_reflected]
  change BoundSides.replace (fun i => .var (natVarIndex (natVar i))) code.code = code.code
  simp only [nativeIndex_of_var, BoundSides.replace_identity]

private theorem source_eq_of_native {chart : Profile d} {left right : OpenNativeCode v d}
    (same : Eqn chart left.code right.code) : SimpleEq chart left.term right.term :=
  .payload same (fun i => .var (natVar i))

private theorem native_eq_of_source {chart : Profile d} {left right : OpenNativeCode v d}
    (same : SimpleEq chart left.term right.term) : Eqn chart left.code right.code := by
  have detected := same.reifyOpenNat_eqn
  simpa only [reify_native_term] using detected

private theorem forcesEmpty (sub : CubeSub d e) (chart : Profile e) : ChartImage sub [] chart :=
  ⟨[], List.mem_cons_self, BoundSides.covers_empty chart⟩

structure NatKanRow (v d : Nat) where
  face : Profile d
  line : NatCodeTerm v (d+1)

def NatKanRow.endpoint (row : NatKanRow v d) (side : Bool) : NatCodeTerm v d :=
  row.line.reindex (CubeSub.close side)

private def NatKanRow.compiled (row : NatKanRow v d) : OpenNativeCode v (d+1) :=
  reifyOpenNat row.line

private def NatKanRow.compiledEndpoint (row : NatKanRow v d) (side : Bool) : OpenNativeCode v d :=
  row.compiled.reindex (CubeSub.close side)

private theorem NatKanRow.compiledEndpoint_code (row : NatKanRow v d) (side : Bool) :
    (row.compiledEndpoint side).code = closeAt side row.compiled.code := by
  change BoundSides.substituteCube (CubeSub.close side) row.compiled.code = _
  rw [← CubeSub.close_fromBasic, BoundSides.substituteCube_fromBasic]
  rfl

private theorem NatKanRow.endpoint_equation (row : NatKanRow v d) (side : Bool) (chart : Profile d) :
    SimpleEq chart (row.endpoint side) (row.compiledEndpoint side).term :=
  (SimpleFunctions.reifyOpenNat_simpleEq [] row.line).reindex (CubeSub.close side)
    (forcesEmpty (CubeSub.close side) chart)

structure NatKanBox (v d : Nat) where
  cap : NatCodeTerm v d
  rows : List (NatKanRow v d)

private def nativeRows : List (NatKanRow v d) → System v d
  | [] => .empty
  | row :: tail => .cons row.face row.compiled.code (nativeRows tail)

private theorem nativeRows_entries (rows : List (NatKanRow v d)) :
    (nativeRows rows).entries = rows.map (fun row => (row.face, row.compiled.code)) := by
  induction rows with
  | nil => rfl
  | cons row tail ih => simp only [nativeRows, System.entries, List.map_cons, ih]

def NatKanBox.code (box : NatKanBox v d) : Expr v d :=
  .box (reifyOpenNat box.cap).code (nativeRows box.rows)

def NatKanBox.nativeSide (box : NatKanBox v d) : System v d :=
  nativeRows box.rows

theorem NatKanBox.nativeSide_member {box : NatKanBox v d} {row : NatKanRow v d} (member : row ∈ box.rows) :
    (row.face, (reifyOpenNat row.line).code) ∈ box.nativeSide.entries := by
  rw [nativeSide, nativeRows_entries]
  exact List.mem_map_of_mem member

/-- Source boundary conditions. They involve the actual cap and all
    checked open side terms in the fresh dimension. -/
def NatKanBox.Boundaries (box : NatKanBox v d) : Prop :=
  (∀ row ∈ box.rows, SimpleEq row.face box.cap (row.endpoint false)) ∧
  (∀ left ∈ box.rows, ∀ right ∈ box.rows, SimpleEq (liftProfile (left.face ++ right.face)) left.line right.line)

private theorem NatKanBox.lower_iff (box : NatKanBox v d) (row : NatKanRow v d) :
    Eqn row.face (reifyOpenNat box.cap).code (closeAt false row.compiled.code) ↔
      SimpleEq row.face box.cap (row.endpoint false) := by
  rw [← row.compiledEndpoint_code false]
  let cap := SimpleFunctions.reifyOpenNat_simpleEq row.face box.cap
  let side := row.endpoint_equation false row.face
  constructor
  · intro native
    exact cap.trans ((source_eq_of_native native).trans side.symm)
  · intro source
    exact native_eq_of_source (cap.symm.trans (source.trans side))

private theorem NatKanRow.overlap_iff (left right : NatKanRow v d) :
    Eqn (liftProfile (left.face ++ right.face)) left.compiled.code right.compiled.code ↔
      SimpleEq (liftProfile (left.face ++ right.face)) left.line right.line := by
  constructor
  · intro native
    exact (SimpleFunctions.reifyOpenNat_simpleEq _ left.line).trans
      ((source_eq_of_native native).trans (SimpleFunctions.reifyOpenNat_simpleEq _ right.line).symm)
  · intro same
    exact same.reifyOpenNat_eqn

theorem NatKanBox.typed_iff_boundaries (box : NatKanBox v d) :
    Typed box.code ↔ box.Boundaries := by
  constructor
  · intro typed
    change Typed (.box _ _) at typed
    cases typed with
    | box _ _ _ _ lower overlaps =>
      constructor
      · intro row member
        exact (box.lower_iff row).mp (lower _ (by
          rw [nativeRows_entries]
          exact List.mem_map_of_mem member))
      · intro left inLeft right inRight
        exact (left.overlap_iff right).mp (overlaps _ (by
          rw [nativeRows_entries]
          exact List.mem_map_of_mem inLeft) _ (by
          rw [nativeRows_entries]
          exact List.mem_map_of_mem inRight))
  · rintro ⟨lower, overlaps⟩
    refine .box (reifyOpenNat box.cap).typed ?_ ?_ ?_ ?_ ?_
    · intro branch member
      rw [nativeRows_entries] at member
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
      exact row.compiled.typed
    · intro branch member
      rw [nativeRows_entries] at member
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
      exact row.compiled.typed.substitute (BoundSides.Sub.close false)
    · intro branch member
      rw [nativeRows_entries] at member
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
      exact row.compiled.typed.substitute (BoundSides.Sub.close true)
    · intro branch member
      rw [nativeRows_entries] at member
      obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp member
      exact (box.lower_iff row).mpr (lower row inRows)
    · intro left inLeft right inRight
      rw [nativeRows_entries] at inLeft inRight
      obtain ⟨leftRow, leftMember, rfl⟩ := List.mem_map.mp inLeft
      obtain ⟨rightRow, rightMember, rfl⟩ := List.mem_map.mp inRight
      exact (leftRow.overlap_iff rightRow).mpr (overlaps leftRow leftMember rightRow rightMember)

structure CheckedNatKan (box : NatKanBox v d) : Type where
  typed : Typed box.code

/-- Reject precisely the source boxes whose lower boundaries or open
    overlaps fail native Nat conversion. -/
def checkNatKan (box : NatKanBox v d) : Option (CheckedNatKan box) :=
  if accepted : BoundSides.checkTyped box.code = true then
    some ⟨(BoundSides.checkTyped_iff _).mp accepted⟩
  else none

theorem checkNatKan_isSome_iff (box : NatKanBox v d) :
    (checkNatKan box).isSome = true ↔ box.Boundaries := by
  unfold checkNatKan
  split
  · rename_i accepted
    exact ⟨fun _ => box.typed_iff_boundaries.mp ((BoundSides.checkTyped_iff _).mp accepted), fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro boundaries
      exact (rejected ((BoundSides.checkTyped_iff _).mpr (box.typed_iff_boundaries.mpr boundaries))).elim

def CheckedNatKan.native {box : NatKanBox v d} (checked : CheckedNatKan box) : OpenNativeCode v d :=
  ⟨box.code, checked.typed⟩

def CheckedNatKan.term {box : NatKanBox v d} (checked : CheckedNatKan box) : NatCodeTerm v d :=
  checked.native.term

/-- Normalize a checked composition in the requested chart, including
    native full-face selection and recursive constructor dispatch. -/
def CheckedNatKan.normalized {box : NatKanBox v d} (checked : CheckedNatKan box) (chart : Profile d) :
    OpenNativeCode v d :=
  ⟨BoundSides.chartValue chart box.code, (BoundSides.chartValue_sound chart checked.typed).typed.right⟩

theorem CheckedNatKan.normalize_sound {box : NatKanBox v d} (checked : CheckedNatKan box) (chart : Profile d) :
    SimpleEq chart checked.term (checked.normalized chart).term :=
  source_eq_of_native (BoundSides.chartValue_sound chart checked.typed)

/-- A full side computes to the actual source line at the upper endpoint. -/
theorem CheckedNatKan.full_side {box : NatKanBox v d} (checked : CheckedNatKan box)
    {row : NatKanRow v d} (member : row ∈ box.rows) {chart : Profile d} (full : Covers chart row.face) :
    SimpleEq chart checked.term (row.endpoint true) := by
  have chosen : Eqn chart box.code (closeAt true row.compiled.code) :=
    .full checked.typed (branch := (row.face, row.compiled.code)) (by
      rw [nativeRows_entries]
      exact List.mem_map_of_mem member) full
  rw [← row.compiledEndpoint_code true] at chosen
  exact (source_eq_of_native chosen).trans (row.endpoint_equation true chart).symm

theorem CheckedNatKan.normalize_full_side {box : NatKanBox v d} (checked : CheckedNatKan box)
    {row : NatKanRow v d} (member : row ∈ box.rows) {chart : Profile d} (full : Covers chart row.face) :
    SimpleEq chart (checked.normalized chart).term (row.endpoint true) :=
  (checked.normalize_sound chart).symm.trans (checked.full_side member full)

def NatKanBox.chooseSide (box : NatKanBox v d) (chart : Profile d) : Option (NatKanRow v d) :=
  box.rows.find? (fun row => coversB chart row.face)

theorem CheckedNatKan.normalize_chosen_side {box : NatKanBox v d} (checked : CheckedNatKan box)
    {row : NatKanRow v d} {chart : Profile d} (chosen : box.chooseSide chart = some row) :
    SimpleEq chart (checked.normalized chart).term (row.endpoint true) :=
  checked.normalize_full_side (List.mem_of_find?_eq_some chosen)
    ((coversB_iff _ _).mp (List.find?_some (p := fun candidate : NatKanRow v d => coversB chart candidate.face) chosen))

def CheckedNatKan.asLocalTerm {box : NatKanBox v d} (checked : CheckedNatKan box) (chart : Profile d)
    {ctx : LocalContext (List.replicate v .nat) d} : LocalTerm (List.replicate v .nat) d ctx (.base .nat) :=
  .inherited (.base (checked.normalized chart).term)

theorem CheckedNatKan.local_eval_full_side {box : NatKanBox v d} (checked : CheckedNatKan box)
    {row : NatKanRow v d} (member : row ∈ box.rows) {chart : Profile d} (full : Covers chart row.face)
    {ctx : LocalContext (List.replicate v .nat) d}
    (numbers : Fin w → Nat) (ordinary : SymbolicValuation w d (List.replicate v .nat))
    (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    Eqn chart ((checked.asLocalTerm chart).eval numbers ordinary locals).code
      ((row.endpoint true).evalSymbolic ordinary).code :=
  (checked.normalize_full_side member full).evalSymbolic_soundWith (fun _ member => member) stable

def NatKanRow.image (row : NatKanRow v d) (sub : CubeSub d e) (face : Profile e) : NatKanRow v e :=
  ⟨face, row.line.reindex sub.lift⟩

theorem NatKanRow.image_endpoint (row : NatKanRow v d) (sub : CubeSub d e) (face : Profile e) (side : Bool) :
    (row.image sub face).endpoint side = (row.endpoint side).reindex sub :=
  Family.vec.inj ((Family.vec row.line).reindex_endpoint_natural side sub)

/-- Pull back every guard and reindex the whole open line below its own binder. -/
def NatKanBox.reindex (box : NatKanBox v d) (sub : CubeSub d e) : NatKanBox v e :=
  ⟨box.cap.reindex sub, box.rows.flatMap fun row => (pullCube sub row.face).map (row.image sub)⟩

private theorem reindexRow_iff {box : NatKanBox v d} {sub : CubeSub d e} {row : NatKanRow v e} :
    row ∈ (box.reindex sub).rows ↔ ∃ old ∈ box.rows, ∃ face ∈ pullCube sub old.face, old.image sub face = row := by
  simp only [NatKanBox.reindex, List.mem_flatMap, List.mem_map]

theorem NatKanBox.boundaries_reindex {box : NatKanBox v d} (boundaries : box.Boundaries) (sub : CubeSub d e) :
    (box.reindex sub).Boundaries := by
  constructor
  · intro row member
    obtain ⟨old, inBox, face, hit, rfl⟩ := reindexRow_iff.mp member
    rw [NatKanRow.image_endpoint]
    exact (boundaries.1 old inBox).reindex sub ⟨face, hit, fun _ visible => visible⟩
  · intro left inLeft right inRight
    obtain ⟨oldLeft, inOldLeft, leftFace, leftHit, rfl⟩ := reindexRow_iff.mp inLeft
    obtain ⟨oldRight, inOldRight, rightFace, rightHit, rfl⟩ := reindexRow_iff.mp inRight
    exact (boundaries.2 oldLeft inOldLeft oldRight inOldRight).reindex sub.lift
      ⟨liftProfile (leftFace ++ rightFace), BoundSides.pullCube_overlap sub leftHit rightHit,
        fun _ visible => visible⟩

def CheckedNatKan.reindex {box : NatKanBox v d} (checked : CheckedNatKan box) (sub : CubeSub d e) :
    CheckedNatKan (box.reindex sub) :=
  ⟨(box.reindex sub).typed_iff_boundaries.mpr
    (NatKanBox.boundaries_reindex (box.typed_iff_boundaries.mp checked.typed) sub)⟩

/-- A transported full side can be selected directly or by re-normalizing
    the reindexed box. The two actual source results agree on the target chart. -/
theorem CheckedNatKan.normalize_reindex_full_side {box : NatKanBox v d} (checked : CheckedNatKan box)
    {row : NatKanRow v d} (member : row ∈ box.rows) {source : Profile d} (full : Covers source row.face)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SimpleEq target ((checked.normalized source).term.reindex sub) ((checked.reindex sub).normalized target).term := by
  obtain ⟨face, hit, covered⟩ := BoundSides.pullCube_restrict sub full forced
  have targetMember : row.image sub face ∈ (box.reindex sub).rows :=
    reindexRow_iff.mpr ⟨row, member, face, hit, rfl⟩
  have computed := (checked.reindex sub).normalize_full_side targetMember covered
  rw [NatKanRow.image_endpoint] at computed
  exact ((checked.normalize_full_side member full).reindex sub forced).trans computed.symm

/-- Local inputs in the actual exterior and dimension-weakened
    telescopes. The checker validates the resulting symbolic boundaries. -/
structure LocalNatKanRow (ctx : LocalContext Γ d) where
  face : Profile d
  line : LocalTerm Γ (d+1) (ctx.reindex CubeSub.weaken) (.base .nat)

structure LocalNatKanBox (ctx : LocalContext Γ d) where
  cap : LocalTerm Γ d ctx (.base .nat)
  rows : List (LocalNatKanRow ctx)

section EvaluatedLocalBox

variable {Γ : List SimpleFunctions.Ty} {d v : Nat} {ctx : LocalContext Γ d}

private def LocalNatKanRow.present (row : LocalNatKanRow ctx) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v (d+1) Γ)
    (locals : LocalValuation numbers ordinary (ctx.reindex CubeSub.weaken)) : NatKanRow v d :=
  ⟨row.face, (row.line.eval numbers ordinary locals).term⟩

/-- Present the actual evaluated local inputs as Nat source code. All
    symbolic code uses the same finite family of Nat variables. -/
def LocalNatKanBox.present (box : LocalNatKanBox ctx) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (lineOrdinary : SymbolicValuation v (d+1) Γ)
    (lineLocals : LocalValuation numbers lineOrdinary (ctx.reindex CubeSub.weaken)) : NatKanBox v d :=
  ⟨(box.cap.eval numbers ordinary locals).term, box.rows.map (fun row => row.present numbers lineOrdinary lineLocals)⟩

theorem LocalNatKanBox.full_value {box : LocalNatKanBox ctx} (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (lineOrdinary : SymbolicValuation v (d+1) Γ)
    (lineLocals : LocalValuation numbers lineOrdinary (ctx.reindex CubeSub.weaken))
    (checked : CheckedNatKan (box.present numbers ordinary locals lineOrdinary lineLocals))
    {row : LocalNatKanRow ctx} (member : row ∈ box.rows) {chart : Profile d} (full : Covers chart row.face) :
    Eqn chart (checked.normalized chart).code (closeAt true (row.line.eval numbers lineOrdinary lineLocals).code) := by
  let code := row.line.eval numbers lineOrdinary lineLocals
  let present := row.present numbers lineOrdinary lineLocals
  have belongs : present ∈ (box.present numbers ordinary locals lineOrdinary lineLocals).rows :=
    List.mem_map_of_mem member
  have computed := checked.normalize_full_side belongs full
  change SimpleEq chart (checked.normalized chart).term (code.reindex (CubeSub.close true)).term at computed
  have native := native_eq_of_source computed
  change Eqn chart (checked.normalized chart).code (BoundSides.substituteCube (CubeSub.close true) code.code) at native
  simpa only [closeAt, ← BoundSides.substituteCube_fromBasic, CubeSub.close_fromBasic] using native

end EvaluatedLocalBox

private theorem reify_reindex_eqn (term : NatCodeTerm v d) (sub : CubeSub d e) (chart : Profile e) :
    Eqn chart (BoundSides.substituteCube sub (reifyOpenNat term).code) (reifyOpenNat (term.reindex sub)).code := by
  have converted := (SimpleFunctions.reifyOpenNat_simpleEq [] term).reindex sub (forcesEmpty sub chart)
  change SimpleEq chart (term.reindex sub) ((reifyOpenNat term).reindex sub).term at converted
  have reified := converted.reifyOpenNat_eqn
  rw [reify_native_term] at reified
  exact reified.symm

private theorem pulled_native_row {rows : List (NatKanRow v d)} {sub : CubeSub d e}
    {branch : Profile e × Expr v (e+1)} :
    branch ∈ (BoundSides.substituteCubeSide sub (nativeRows rows)).entries ↔
      ∃ old ∈ rows, ∃ face ∈ pullCube sub old.face,
        (face, BoundSides.substituteCube sub.lift old.compiled.code) = branch := by
  rw [BoundSides.substituteCubeSide_entries, nativeRows_entries, List.flatMap_map]
  simp only [List.mem_flatMap, List.mem_map]

private theorem recompiled_native_row {box : NatKanBox v d} {sub : CubeSub d e}
    {branch : Profile e × Expr v (e+1)} :
    branch ∈ (nativeRows (box.reindex sub).rows).entries ↔
      ∃ old ∈ box.rows, ∃ face ∈ pullCube sub old.face,
        (face, (reifyOpenNat (old.line.reindex sub.lift)).code) = branch := by
  rw [nativeRows_entries, NatKanBox.reindex, List.map_flatMap]
  simp only [List.map_map, Function.comp_apply, List.mem_flatMap, List.mem_map, NatKanRow.image, NatKanRow.compiled]

/-- Reification of a pulled source box agrees on every chart with
    reindexing the already compiled native box, including dormant boxes. -/
theorem CheckedNatKan.native_reindex_eqn {box : NatKanBox v d} (checked : CheckedNatKan box)
    (sub : CubeSub d e) (chart : Profile e) :
    Eqn chart (BoundSides.substituteCube sub box.code) (box.reindex sub).code := by
  change Eqn chart
    (.box (BoundSides.substituteCube sub (reifyOpenNat box.cap).code)
      (BoundSides.substituteCubeSide sub (nativeRows box.rows)))
    (.box (reifyOpenNat (box.cap.reindex sub)).code (nativeRows (box.reindex sub).rows))
  refine Eqn.boxScopedRows_of_matches (checked.typed.substituteCube sub) (checked.reindex sub).typed
    (reify_reindex_eqn box.cap sub chart) ?_ ?_
  · intro branch member _
    obtain ⟨old, oldMember, face, hit, rfl⟩ := pulled_native_row.mp member
    refine ⟨⟨face, (reifyOpenNat (old.line.reindex sub.lift)).code,
      recompiled_native_row.mpr ⟨old, oldMember, face, hit, rfl⟩, BoundSides.covers_append_right chart face⟩, ?_⟩
    exact reify_reindex_eqn old.line sub.lift (liftProfile (chart ++ face))
  · intro branch member _
    obtain ⟨old, oldMember, face, hit, rfl⟩ := recompiled_native_row.mp member
    refine ⟨⟨face, BoundSides.substituteCube sub.lift old.compiled.code,
      pulled_native_row.mpr ⟨old, oldMember, face, hit, rfl⟩, BoundSides.covers_append_right chart face⟩, ?_⟩
    exact reify_reindex_eqn old.line sub.lift (liftProfile (chart ++ face))

theorem CheckedNatKan.normalize_reindex {box : NatKanBox v d} (checked : CheckedNatKan box)
    {source : Profile d} (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    SimpleEq target ((checked.normalized source).term.reindex sub) ((checked.reindex sub).normalized target).term := by
  have compiled : SimpleEq target (checked.term.reindex sub) (checked.reindex sub).term :=
    source_eq_of_native (left := checked.native.reindex sub) (right := (checked.reindex sub).native)
      (checked.native_reindex_eqn sub target)
  exact ((checked.normalize_sound source).reindex sub forced).symm.trans
    (compiled.trans ((checked.reindex sub).normalize_sound target))

namespace Examples

private def movingLine : Expr 1 2 := .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem movingLineTyped : Typed movingLine :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def emptyBoxCode (d : Nat) : Expr 1 d := .box (.var 0) .empty

private theorem emptyBoxTyped (d : Nat) : Typed (emptyBoxCode d) := by
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_ <;> intro _ absent <;> cases absent

private def lowerTerm (d : Nat) : NatCodeTerm 1 d :=
  .natOp (emptyBoxCode d) (emptyBoxTyped d) (fun _ => .var .here)

-- The actual source side uses ordinary β before its native open line.
private def movingRow : NatKanRow 1 1 :=
  ⟨[(0, true)], .app (.lam (.natOp movingLine movingLineTyped (fun _ => .var .here))) (.var .here)⟩

private def fixedRow : NatKanRow 1 1 := ⟨[(0, true)], lowerTerm 2⟩
private def validBox : NatKanBox 1 1 := ⟨lowerTerm 1, [movingRow]⟩

#guard (checkNatKan validBox).isSome
#guard !(checkNatKan (⟨.var .here, [movingRow]⟩ : NatKanBox 1 1)).isSome
#guard !(checkNatKan (⟨lowerTerm 1, [movingRow, fixedRow]⟩ : NatKanBox 1 1)).isSome

private def computesToUpperVariable : Bool :=
  match checkNatKan validBox with
  | none => false
  | some checked =>
    decide ((checked.normalized [(0, true)]).code = .var 0)

#guard computesToUpperVariable
#guard (validBox.chooseSide []).isNone

private def reverseExterior : CubeSub 1 1 := fun _ => .literal 0 false

private def reversedComputesToUpper : Bool :=
  match checkNatKan (validBox.reindex reverseExterior) with
  | none => false
  | some checked => decide ((checked.normalized [(0, false)]).code = .var 0)

#guard reversedComputesToUpper

private def hypothesisContext : LocalContext [] 1 := [.base .nat]

private def actualLocalBox : LocalNatKanBox hypothesisContext :=
  ⟨.var .here, [⟨[(0, true)], .var .here⟩]⟩

private def noOrdinary (d : Nat) : SymbolicValuation 1 d [] := fun {_} name => nomatch name

private def capLocals : LocalValuation (fun _ => 0) (noOrdinary 1) hypothesisContext := fun {_} name =>
  match name with
  | .here => ⟨emptyBoxCode 1, emptyBoxTyped 1⟩
  | .there old => nomatch old

private def lineLocals : LocalValuation (fun _ => 0) (noOrdinary 2)
    (hypothesisContext.reindex CubeSub.weaken) := fun {_} name =>
  match name with
  | .here => ⟨movingLine, movingLineTyped⟩
  | .there old => nomatch old

private def actualHypothesesCompose : Bool :=
  match checkNatKan (actualLocalBox.present (fun _ => 0) (noOrdinary 1) capLocals (noOrdinary 2) lineLocals) with
  | none => false
  | some checked => decide ((checked.normalized [(0, true)]).code = .var 0)

#guard actualHypothesesCompose

private def dormantReindexComparison : Bool :=
  match checkNatKan validBox with
  | none => false
  | some checked => SimpleFunctions.checkOpenNativeEqn []
      ((checked.normalized []).term.reindex reverseExterior)
      ((checked.reindex reverseExterior).normalized []).term

#guard ((validBox.reindex reverseExterior).chooseSide []).isNone
#guard dormantReindexComparison

end Examples

end NatCubical.DependentVectors
